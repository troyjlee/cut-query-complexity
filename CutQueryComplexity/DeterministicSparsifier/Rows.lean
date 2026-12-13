import CutQueryComplexity.DeterministicSparsifier.Interface
import CutQueryComplexity.Discovery.RowSearch
import CutQueryComplexity.Search.Subst
import Mathlib.Algebra.BigOperators.Field

/-! # Heavy entries and spread rows (det-sparsifier.tex, Section 4.2)

A *row* is a vector `x : V → ℝ` of nonnegative reals, indexed by a list `W` of distinct
entries, and a *subset sum* returns `∑ u ∈ S, x u` (`sums x`). The procedures below are
`Search.Comp` programs against a subset-sum oracle; their specifications are proved on the
honest oracle `sums x`. Programs never read `x`: they branch only on answers and public
parameters (the public order of `Finset.toList` is used as the label order).

* `forFun f d l` runs the subprogram `f i` for every `i` of the list `l` and tabulates the
  answers (`eval_forFun`, `cost_forFun`).
* `node W p` is the node of the balanced binary tree on `W` reached by the path `p`
  (`take`/`drop` halves); distinct nodes at one depth are disjoint (`node_disjoint`), and a node
  with two entries lies at depth below `⌈log₂ |W|⌉` (`depth_lt_of_two_le`).
* **Lemma 8** (`lem:peel`): `peel s W m` is the paper's procedure (while fewer than `s` leaves
  were removed and the heaviest node exceeds the current remaining total divided by `s`, split it
  if internal, remove it if a leaf). `peel_spec`: at most `s` entries are removed with their
  exact values; with `μ` the remaining mass, every removed entry exceeds `μ / s`, and if fewer
  than `s` entries were removed every remaining entry is at most `μ / s` (`PeelSpec`, and the
  paper's dichotomy `PeelSpec.dichotomy`); at most `2 s ⌈log₂ |W|⌉` subset sums, by the paper's
  count by depths on the trace of split nodes (`trace_length_le`). The total `m` is an input
  (one more subset sum for the caller). The loop runs with fuel `2|W| + 2`, which provably never
  runs out (`peelPot`).
* The fixed-threshold search of the depth tests (`heavy`, `heavy_spec`): a wrapper around
  `Discovery.explore` (split only nodes above the threshold) that returns the first entry above
  the threshold, if any; `thr · cost ≤ m ⌈log₂ |W|⌉`.
* The last round (`halve`, `select`, `select_spec`): pad the candidate set to a power of two
  (implicitly: the first half is the first `2^{k−1}` entries, the second half the rest), keep a
  heavier half until at most `r` candidates remain, read each candidate's weight, and assign `r`
  slots within the capacities `⌊2 r w_a / T⌋` in list order (`fill`, `slotProb`).
* **Lemma 9** (`lem:cover`), the program part: `table` queries a row on every set of a public
  list; `greedy` repeatedly chooses a set of the list qualifying for the most unassigned rows
  (`greedy_sound`, `greedy_complete`, `greedy_card`, `best_halves`). `cover_spec` (normalized
  rows) and `cover_rows` (rows accessed by subset sums) combine these with the public lists of
  `CoverProvider`, whose existence is proved elsewhere. The greedy runs exactly `L` rounds; a
  round that assigns no row (none occurs on the honest oracle once all rows are assigned) is
  harmless.
* Rows of a graph: `resRow G v F` is the row of `v` with the entries of `F` (and `v`) removed;
  `rowSum v F S` evaluates its subset sum over `S` as one rectangle `w_G({v}, S ∖ ({v} ∪ F))`
  (three cut queries, `rowSum_eval`), and `onRow v F c` runs a row program on it
  (`eval_onRow`, `cost_onRow_le`).
-/

set_option autoImplicit false

namespace CutQueryComplexity.DeterministicSparsifier.Rows

open Search Search.Comp WeightedGraph Finset

noncomputable section

/-! ## Tabulating subprograms -/

section ForFun

variable {Q A ι β : Type} [DecidableEq ι]

/-- Run `f i` for every entry `i` of the list and tabulate the answers; `d` is the value
outside the list. -/
def forFun (f : ι → Comp Q A β) (d : ι → β) : List ι → Comp Q A (ι → β)
  | [] => .pure d
  | a :: l => (f a).bind fun b => (forFun f d l).map fun g => Function.update g a b

/-- The output of `forFun`: the tabulated answers on the list, `d` elsewhere. -/
theorem eval_forFun (f : ι → Comp Q A β) (d : ι → β) (o : Q → A) :
    ∀ l : List ι, (forFun f d l).eval o = fun i => if i ∈ l then (f i).eval o else d i
  | [] => by simp [forFun]
  | a :: l => by
      funext i
      simp only [forFun, eval_bind, eval_map, eval_forFun f d o l, List.mem_cons]
      by_cases hi : i = a
      · subst hi; simp
      · simp [hi]

/-- The cost of `forFun`: the sum of the costs of the subprograms. -/
theorem cost_forFun (f : ι → Comp Q A β) (d : ι → β) (o : Q → A) :
    ∀ l : List ι, (forFun f d l).cost o = (l.map fun i => (f i).cost o).sum
  | [] => by simp [forFun]
  | a :: l => by simp [forFun, cost_forFun f d o l]

end ForFun

variable {V : Type} [DecidableEq V]

/-- The honest subset-sum oracle of the row `x`. -/
def sums (x : V → ℝ) (S : Finset V) : ℝ := ∑ u ∈ S, x u

/-! ## The balanced binary tree on a list of entries -/

/-- The node of the balanced binary tree on `W` reached by the path `p`, read from its last
step: `false` keeps the first half `take (ℓ / 2)`, `true` the second half `drop (ℓ / 2)`. -/
def node (W : List V) : List Bool → List V
  | [] => W
  | b :: p => if b then (node W p).drop ((node W p).length / 2)
      else (node W p).take ((node W p).length / 2)

omit [DecidableEq V] in
/-- Every node is a sublist of `W`. -/
theorem node_sublist (W : List V) : ∀ p, (node W p).Sublist W
  | [] => List.Sublist.refl _
  | b :: p => by
      cases b
      · exact (List.take_sublist _ _).trans (node_sublist W p)
      · exact (List.drop_sublist _ _).trans (node_sublist W p)

omit [DecidableEq V] in
/-- Nodes of a list of distinct entries have distinct entries. -/
theorem node_nodup {W : List V} (hW : W.Nodup) (p : List Bool) : (node W p).Nodup :=
  hW.sublist (node_sublist W p)

omit [DecidableEq V] in
/-- The two children of a node partition it. -/
theorem node_children (W : List V) (p : List Bool) :
    node W (false :: p) ++ node W (true :: p) = node W p := by
  simp [node]

omit [DecidableEq V] in
/-- The two children of a node are disjoint. -/
theorem node_children_disjoint {W : List V} (hW : W.Nodup) (p : List Bool) :
    (node W (false :: p)).Disjoint (node W (true :: p)) := by
  simp only [node, Bool.false_eq_true, ↓reduceIte]
  exact List.disjoint_take_drop (node_nodup hW p) le_rfl

omit [DecidableEq V] in
/-- Distinct nodes at the same depth are disjoint. -/
theorem node_disjoint {W : List V} (hW : W.Nodup) :
    ∀ p q : List Bool, p.length = q.length → p ≠ q → (node W p).Disjoint (node W q)
  | [], [], _, h => absurd rfl h
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | b :: p, c :: q, hl, hne => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      by_cases hpq : p = q
      · subst hpq
        have hbc : b ≠ c := fun h => hne (by rw [h])
        cases b <;> cases c
        · exact absurd rfl hbc
        · exact node_children_disjoint hW p
        · exact (node_children_disjoint hW p).symm
        · exact absurd rfl hbc
      · have h := node_disjoint hW p q hl hpq
        have h₁ : (node W (b :: p)).Sublist (node W p) := by
          cases b
          · exact List.take_sublist _ _
          · exact List.drop_sublist _ _
        have h₂ : (node W (c :: q)).Sublist (node W q) := by
          cases c
          · exact List.take_sublist _ _
          · exact List.drop_sublist _ _
        exact List.disjoint_of_subset_left h₁.subset (List.disjoint_of_subset_right h₂.subset h)

omit [DecidableEq V] in
/-- A child has at most half (rounded up) of the entries of its parent. -/
theorem node_length_child (W : List V) (b : Bool) (p : List Bool) :
    (node W (b :: p)).length ≤ ((node W p).length + 1) / 2 := by
  cases b <;> simp only [node, Bool.false_eq_true, ↓reduceIte, List.length_take,
    List.length_drop] <;> omega

omit [DecidableEq V] in
/-- A node with at least two entries lies at depth below `⌈log₂ |W|⌉`. -/
theorem node_depth (W : List V) :
    ∀ p : List Bool, 2 ≤ (node W p).length →
      p.length + Nat.clog 2 (node W p).length ≤ Nat.clog 2 W.length
  | [], _ => by simp [node]
  | b :: p, h => by
      have hc := node_length_child W b p
      have hpar : 2 ≤ (node W p).length := by omega
      have ih := node_depth W p hpar
      have := Discovery.clog_half_succ_le hpar hc
      simp only [List.length_cons]
      omega

omit [DecidableEq V] in
theorem depth_lt_of_two_le {W : List V} {p : List Bool} (h : 2 ≤ (node W p).length) :
    p.length < Nat.clog 2 W.length := by
  have h1 := node_depth W p h
  have h2 : 1 ≤ Nat.clog 2 (node W p).length := by
    rw [Nat.clog_of_two_le (by norm_num) h]; omega
  omega


/-! ## Lemma 8: peeling -/

/-- The state of the peeling loop of Lemma 8: disjoint tree nodes `front` covering the
remaining entries, with their known masses `mass`; the removed entries `out` with their learned
values `val`; the remaining total `rem`; and the list `trace` of split nodes (bookkeeping only,
used to count the subset sums). -/
structure PeelState (V : Type) where
  front : Finset (List Bool)
  mass : List Bool → ℝ
  out : Finset V
  val : V → ℝ
  rem : ℝ
  trace : List (List Bool)

/-- The output of peeling: the removed entries, their learned values and the remaining mass. -/
structure Peeled (V : Type) where
  out : Finset V
  val : V → ℝ
  rem : ℝ

/-- The initial state: the root, of known mass `m`. -/
def peelInit (m : ℝ) : PeelState V :=
  { front := {[]}, mass := fun _ => m, out := ∅, val := fun _ => 0, rem := m, trace := [] }

/-- The peeling loop of Lemma 8 (`lem:peel`), with fuel `f`. While fewer than `s` entries were
removed and the heaviest node exceeds the current remaining total divided by `s`: split it if
it is internal (one subset sum: the first child's mass; the second is the difference), and
remove it, learning its value, if it is a leaf. -/
def peelLoop (s : ℕ) (W : List V) : ℕ → PeelState V → Comp (Finset V) ℝ (PeelState V)
  | 0, st => .pure st
  | f + 1, st =>
    if s ≤ st.out.card then .pure st else
    match st.front.toList.argmax st.mass with
    | none => .pure st
    | some p =>
      if st.mass p ≤ st.rem / s then .pure st else
      match node W p with
      | [] => peelLoop s W f { st with front := st.front.erase p }
      | [u] => peelLoop s W f { st with
            front := st.front.erase p, out := insert u st.out,
            val := Function.update st.val u (st.mass p), rem := st.rem - st.mass p }
      | _ :: _ :: _ => (ask (node W (false :: p)).toFinset).bind fun a =>
          peelLoop s W f { st with
            front := insert (true :: p) (insert (false :: p) (st.front.erase p)),
            mass := Function.update (Function.update st.mass (false :: p) a) (true :: p)
              (st.mass p - a),
            trace := p :: st.trace }

/-- **Lemma 8** (`lem:peel`), the program: peel the row with entries `W` and known total mass
`m`, removing at most `s` entries. -/
def peel (s : ℕ) (W : List V) (m : ℝ) : Comp (Finset V) ℝ (Peeled V) :=
  (peelLoop s W (2 * W.length + 2) (peelInit m)).map fun st => ⟨st.out, st.val, st.rem⟩

/-- The potential bounding the number of loop iterations. -/
def peelPot (W : List V) (st : PeelState V) : ℕ :=
  ∑ p ∈ st.front, max 1 (2 * (node W p).length - 1)

/-- The stopping condition of the loop. -/
def PeelStop (s : ℕ) (st : PeelState V) : Prop :=
  s ≤ st.out.card ∨ ∀ p ∈ st.front, st.mass p ≤ st.rem / s

/-- The loop invariant on the honest oracle `sums x`. -/
structure PeelInv (x : V → ℝ) (s : ℕ) (W : List V) (st : PeelState V) : Prop where
  mass_eq : ∀ p ∈ st.front, st.mass p = ∑ u ∈ (node W p).toFinset, x u
  front_disj : ∀ p ∈ st.front, ∀ q ∈ st.front, p ≠ q → (node W p).Disjoint (node W q)
  out_disj : ∀ p ∈ st.front, ∀ u ∈ node W p, u ∉ st.out
  cover : ∀ u ∈ W, u ∉ st.out → ∃ p ∈ st.front, u ∈ node W p
  out_sub : st.out ⊆ W.toFinset
  out_card : st.out.card ≤ s
  rem_eq : st.rem = ∑ u ∈ W.toFinset \ st.out, x u
  val_eq : ∀ u, st.val u = if u ∈ st.out then x u else 0
  out_big : ∀ u ∈ st.out, st.rem / s < x u
  trace_big : ∀ p ∈ st.trace, st.rem / s < ∑ u ∈ (node W p).toFinset, x u
  trace_len : ∀ p ∈ st.trace, 2 ≤ (node W p).length
  trace_nodup : st.trace.Nodup
  fresh : ∀ p ∈ st.front, p ∉ st.trace
  parent : ∀ p, (p ∈ st.front ∨ p ∈ st.trace) → p ≠ [] → p.tail ∈ st.trace

section PeelProofs

variable (x : V → ℝ) (s : ℕ) (W : List V)

/-- The invariant holds at the root. -/
theorem peelInv_init (m : ℝ) (hm : m = ∑ u ∈ W.toFinset, x u) :
    PeelInv x s W (peelInit m) where
  mass_eq p hp := by simp only [peelInit, Finset.mem_singleton] at hp; subst hp; simpa [node]
  front_disj p hp q hq hpq := by
    simp only [peelInit, Finset.mem_singleton] at hp hq; exact absurd (hp.trans hq.symm) hpq
  out_disj p _ u _ := by simp [peelInit]
  cover u hu _ := ⟨[], by simp [peelInit], by simpa [node] using hu⟩
  out_sub := by simp [peelInit]
  out_card := by simp [peelInit]
  rem_eq := by simpa [peelInit] using hm
  val_eq u := by simp [peelInit]
  out_big u hu := by simp [peelInit] at hu
  trace_big p hp := by simp [peelInit] at hp
  trace_len p hp := by simp [peelInit] at hp
  trace_nodup := List.nodup_nil
  fresh p _ := by simp [peelInit]
  parent p hp hne := by
    simp only [peelInit, Finset.mem_singleton, List.not_mem_nil, or_false] at hp
    exact absurd hp hne

variable {x s W}

/-- Dropping an empty node keeps the invariant. -/
theorem PeelInv.drop_empty {st : PeelState V} (hI : PeelInv x s W st) {p : List Bool}
    (hN : node W p = []) : PeelInv x s W { st with front := st.front.erase p } where
  mass_eq q hq := hI.mass_eq q (Finset.mem_of_mem_erase hq)
  front_disj q hq q' hq' := hI.front_disj q (Finset.mem_of_mem_erase hq) q'
    (Finset.mem_of_mem_erase hq')
  out_disj q hq := hI.out_disj q (Finset.mem_of_mem_erase hq)
  cover u hu hout := by
    obtain ⟨q, hq, huq⟩ := hI.cover u hu hout
    refine ⟨q, Finset.mem_erase.mpr ⟨?_, hq⟩, huq⟩
    rintro rfl; simp [hN] at huq
  out_sub := hI.out_sub
  out_card := hI.out_card
  rem_eq := hI.rem_eq
  val_eq := hI.val_eq
  out_big := hI.out_big
  trace_big := hI.trace_big
  trace_len := hI.trace_len
  trace_nodup := hI.trace_nodup
  fresh q hq := hI.fresh q (Finset.mem_of_mem_erase hq)
  parent q hq := hI.parent q (hq.imp_left Finset.mem_of_mem_erase)

/-- Removing a leaf above the threshold keeps the invariant. -/
theorem PeelInv.remove_leaf (hx : ∀ u, 0 ≤ x u) {st : PeelState V} (hI : PeelInv x s W st)
    {p : List Bool} (hp : p ∈ st.front) {u : V} (hN : node W p = [u])
    (hbig : ¬ st.mass p ≤ st.rem / s) (hcard : ¬ s ≤ st.out.card) :
    PeelInv x s W { st with
      front := st.front.erase p, out := insert u st.out,
      val := Function.update st.val u (st.mass p), rem := st.rem - st.mass p } := by
  have hmp : st.mass p = x u := by rw [hI.mass_eq p hp, hN]; simp
  have huW : u ∈ W := (node_sublist W p).subset (by simp [hN])
  have huo : u ∉ st.out := hI.out_disj p hp u (by simp [hN])
  have hrem : st.rem - st.mass p ≤ st.rem := by rw [hmp]; linarith [hx u]
  have hdiv : (st.rem - st.mass p) / s ≤ st.rem / s :=
    div_le_div_of_nonneg_right hrem (Nat.cast_nonneg s)
  have hne : ∀ q ∈ st.front.erase p, ∀ u' ∈ node W q, u' ≠ u := by
    intro q hq u' hu' rfl
    have hqp := (Finset.mem_erase.mp hq)
    exact hI.front_disj q hqp.2 p hp hqp.1 hu' (by simp [hN])
  exact {
    mass_eq := fun q hq => hI.mass_eq q (Finset.mem_of_mem_erase hq)
    front_disj := fun q hq q' hq' => hI.front_disj q (Finset.mem_of_mem_erase hq) q'
      (Finset.mem_of_mem_erase hq')
    out_disj := fun q hq u' hu' => by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hne q hq u' hu', hI.out_disj q (Finset.mem_of_mem_erase hq) u' hu'⟩
    cover := fun u' hu' hout => by
      simp only [Finset.mem_insert, not_or] at hout
      obtain ⟨q, hq, huq⟩ := hI.cover u' hu' hout.2
      refine ⟨q, Finset.mem_erase.mpr ⟨?_, hq⟩, huq⟩
      rintro rfl; simp [hN] at huq; exact hout.1 huq
    out_sub := Finset.insert_subset (List.mem_toFinset.mpr huW) hI.out_sub
    out_card := by
      show (insert u st.out).card ≤ s
      have := Finset.card_insert_le u st.out
      push Not at hcard; omega
    rem_eq := by
      simp only
      rw [hI.rem_eq, Finset.sdiff_insert, Finset.sum_erase_eq_sub
        (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr huW, huo⟩), hmp]
    val_eq := fun u' => by
      by_cases h : u' = u
      · subst h; simp [hmp]
      · simp [hI.val_eq u', h]
    out_big := fun u' hu' => by
      simp only [Finset.mem_insert] at hu'
      rcases hu' with rfl | hu'
      · push Not at hbig; rw [← hmp]; linarith
      · linarith [hI.out_big u' hu']
    trace_big := fun q hq => by linarith [hI.trace_big q hq]
    trace_len := hI.trace_len
    trace_nodup := hI.trace_nodup
    fresh := fun q hq => hI.fresh q (Finset.mem_of_mem_erase hq)
    parent := fun q hq => hI.parent q (hq.imp_left Finset.mem_of_mem_erase) }

/-- Splitting an internal node above the threshold keeps the invariant. -/
theorem PeelInv.split (hW : W.Nodup) {st : PeelState V} (hI : PeelInv x s W st)
    {p : List Bool} (hp : p ∈ st.front) (hlen : 2 ≤ (node W p).length)
    (hbig : ¬ st.mass p ≤ st.rem / s) :
    PeelInv x s W { st with
      front := insert (true :: p) (insert (false :: p) (st.front.erase p)),
      mass := Function.update (Function.update st.mass (false :: p)
        (sums x (node W (false :: p)).toFinset)) (true :: p)
        (st.mass p - sums x (node W (false :: p)).toFinset),
      trace := p :: st.trace } := by
  set c₀ : List Bool := false :: p
  set c₁ : List Bool := true :: p
  have hfr : p ∉ st.trace := hI.fresh p hp
  have hc₀ : c₀ ∉ st.front ∧ c₀ ∉ st.trace := by
    constructor <;> intro h <;> exact hfr (hI.parent c₀ (by tauto) (by simp [c₀]))
  have hc₁ : c₁ ∉ st.front ∧ c₁ ∉ st.trace := by
    constructor <;> intro h <;> exact hfr (hI.parent c₁ (by tauto) (by simp [c₁]))
  have h01 : c₀ ≠ c₁ := by simp [c₀, c₁]
  have hc₀p : c₀ ≠ p := fun h => by have := congrArg List.length h; simp [c₀] at this
  have hc₁p : c₁ ≠ p := fun h => by have := congrArg List.length h; simp [c₁] at this
  have happ : node W c₀ ++ node W c₁ = node W p := node_children W p
  have hdisj01 : (node W c₀).Disjoint (node W c₁) := node_children_disjoint hW p
  have hsub₀ : ∀ u ∈ node W c₀, u ∈ node W p := fun u hu => happ ▸ List.mem_append_left _ hu
  have hsub₁ : ∀ u ∈ node W c₁, u ∈ node W p := fun u hu => happ ▸ List.mem_append_right _ hu
  have hmass_split : ∑ u ∈ (node W p).toFinset, x u =
      ∑ u ∈ (node W c₀).toFinset, x u + ∑ u ∈ (node W c₁).toFinset, x u := by
    rw [← happ, List.toFinset_append,
      Finset.sum_union (List.disjoint_toFinset_iff_disjoint.mpr hdisj01)]
  -- membership in the new front
  have hmem : ∀ q, q ∈ insert c₁ (insert c₀ (st.front.erase p)) ↔
      q = c₁ ∨ q = c₀ ∨ (q ≠ p ∧ q ∈ st.front) := by
    intro q; simp [Finset.mem_insert, Finset.mem_erase]
  -- disjointness of a child from the other front nodes
  have hchild_disj : ∀ c, (∀ u ∈ node W c, u ∈ node W p) → ∀ q ∈ st.front, q ≠ p →
      (node W c).Disjoint (node W q) := fun c hc q hq hqp u hu hu' =>
    hI.front_disj p hp q hq (Ne.symm hqp) (hc u hu) hu'
  refine {
    mass_eq := ?_, front_disj := ?_, out_disj := ?_, cover := ?_, out_sub := hI.out_sub,
    out_card := hI.out_card, rem_eq := hI.rem_eq, val_eq := hI.val_eq, out_big := hI.out_big,
    trace_big := ?_, trace_len := ?_, trace_nodup := ?_, fresh := ?_, parent := ?_ }
  · intro q hq
    rcases (hmem q).mp hq with rfl | rfl | ⟨hqp, hq⟩
    · simp only [Function.update_self]
      rw [hI.mass_eq p hp, hmass_split, sums]; ring
    · simp only [Function.update_of_ne h01, Function.update_self, sums]
    · have h1 : q ≠ c₁ := fun h => hc₁.1 (h ▸ hq)
      have h0 : q ≠ c₀ := fun h => hc₀.1 (h ▸ hq)
      simp only [Function.update_of_ne h1, Function.update_of_ne h0]
      exact hI.mass_eq q hq
  · intro q hq q' hq' hqq'
    rcases (hmem q).mp hq with rfl | rfl | ⟨hqp, hq⟩ <;>
      rcases (hmem q').mp hq' with rfl | rfl | ⟨hqp', hq'⟩
    · exact absurd rfl hqq'
    · exact hdisj01.symm
    · exact hchild_disj _ hsub₁ q' hq' hqp'
    · exact hdisj01
    · exact absurd rfl hqq'
    · exact hchild_disj _ hsub₀ q' hq' hqp'
    · exact (hchild_disj _ hsub₁ q hq hqp).symm
    · exact (hchild_disj _ hsub₀ q hq hqp).symm
    · exact hI.front_disj q hq q' hq' hqq'
  · intro q hq u hu
    rcases (hmem q).mp hq with rfl | rfl | ⟨_, hq⟩
    · exact hI.out_disj p hp u (hsub₁ u hu)
    · exact hI.out_disj p hp u (hsub₀ u hu)
    · exact hI.out_disj q hq u hu
  · intro u hu hout
    obtain ⟨q, hq, huq⟩ := hI.cover u hu hout
    by_cases hqp : q = p
    · subst hqp
      rw [← happ, List.mem_append] at huq
      rcases huq with h | h
      · exact ⟨c₀, (hmem c₀).mpr (Or.inr (Or.inl rfl)), h⟩
      · exact ⟨c₁, (hmem c₁).mpr (Or.inl rfl), h⟩
    · exact ⟨q, (hmem q).mpr (Or.inr (Or.inr ⟨hqp, hq⟩)), huq⟩
  · intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · push Not at hbig; rw [← hI.mass_eq q hp]; exact hbig
    · exact hI.trace_big q hq
  · intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact hlen
    · exact hI.trace_len q hq
  · exact List.nodup_cons.mpr ⟨hfr, hI.trace_nodup⟩
  · intro q hq
    simp only [List.mem_cons, not_or]
    rcases (hmem q).mp hq with rfl | rfl | ⟨hqp, hq⟩
    · exact ⟨hc₁p, hc₁.2⟩
    · exact ⟨hc₀p, hc₀.2⟩
    · exact ⟨hqp, hI.fresh q hq⟩
  · intro q hq hne
    simp only [List.mem_cons]
    rcases hq with hq | hq
    · rcases (hmem q).mp hq with rfl | rfl | ⟨_, hq⟩
      · left; rfl
      · left; rfl
      · right; exact hI.parent q (Or.inl hq) hne
    · simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · right; exact hI.parent q (Or.inl hp) hne
      · right; exact hI.parent q (Or.inr hq) hne

/-- Inserting into a finset adds at most the new term to a sum. -/
theorem sum_insert_le_nat {α : Type} [DecidableEq α] (t : Finset α) (a : α) (f : α → ℕ) :
    ∑ q ∈ insert a t, f q ≤ f a + ∑ q ∈ t, f q := by
  by_cases ha : a ∈ t
  · rw [Finset.insert_eq_of_mem ha]; omega
  · rw [Finset.sum_insert ha]

omit [DecidableEq V] in
/-- Removing a node from the frontier lowers the potential by its term. -/
theorem peelPot_erase {st : PeelState V} {p : List Bool} (hp : p ∈ st.front) :
    peelPot W { st with front := st.front.erase p } + max 1 (2 * (node W p).length - 1) =
      peelPot W st := by
  simp only [peelPot]
  exact Finset.sum_erase_add _ _ hp

omit [DecidableEq V] in
/-- Splitting a node with at least two entries lowers the potential by at least one. -/
theorem peelPot_split {st : PeelState V} {p : List Bool} (hp : p ∈ st.front)
    (hlen : 2 ≤ (node W p).length) (mass' : List Bool → ℝ) :
    peelPot W { st with
      front := insert (true :: p) (insert (false :: p) (st.front.erase p)),
      mass := mass', trace := p :: st.trace } + 1 ≤ peelPot W st := by
  simp only [peelPot]
  have h1 := sum_insert_le_nat (insert (false :: p) (st.front.erase p)) (true :: p)
    (fun q => max 1 (2 * (node W q).length - 1))
  have h2 := sum_insert_le_nat (st.front.erase p) (false :: p)
    (fun q => max 1 (2 * (node W q).length - 1))
  have h3 := Finset.sum_erase_add st.front (fun q => max 1 (2 * (node W q).length - 1)) hp
  have hl0 : (node W (false :: p)).length = (node W p).length / 2 := by
    simp only [node, Bool.false_eq_true, ↓reduceIte, List.length_take]; omega
  have hl1 : (node W (true :: p)).length = (node W p).length - (node W p).length / 2 := by
    simp only [node, ↓reduceIte, List.length_drop]
  rw [hl0] at h2
  rw [hl1] at h1
  have : max 1 (2 * ((node W p).length / 2) - 1) + max 1 (2 * ((node W p).length -
      (node W p).length / 2) - 1) + 1 = max 1 (2 * (node W p).length - 1) := by
    have e1 : max 1 (2 * ((node W p).length / 2) - 1) = 2 * ((node W p).length / 2) - 1 := by
      apply max_eq_right; omega
    have e2 : max 1 (2 * ((node W p).length - (node W p).length / 2) - 1) =
        2 * ((node W p).length - (node W p).length / 2) - 1 := by
      apply max_eq_right; omega
    have e3 : max 1 (2 * (node W p).length - 1) = 2 * (node W p).length - 1 := by
      apply max_eq_right; omega
    rw [e1, e2, e3]; omega
  omega

/-- Every query of the loop adds one split node to the trace. -/
theorem peelLoop_cost (o : Finset V → ℝ) :
    ∀ (f : ℕ) (st : PeelState V),
      (peelLoop s W f st).cost o + st.trace.length = ((peelLoop s W f st).eval o).trace.length
  | 0, st => by simp [peelLoop]
  | f + 1, st => by
      rw [peelLoop]
      split_ifs with hc
      · simp
      split
      · simp
      rename_i p _
      split_ifs with hm
      · simp
      split
      · exact peelLoop_cost o f _
      · exact peelLoop_cost o f _
      · simp only [cost_bind, cost_ask, eval_bind, eval_ask]
        have := peelLoop_cost o f { st with
          front := insert (true :: p) (insert (false :: p) (st.front.erase p)),
          mass := Function.update (Function.update st.mass (false :: p)
            (o (node W (false :: p)).toFinset)) (true :: p)
            (st.mass p - o (node W (false :: p)).toFinset),
          trace := p :: st.trace }
        simp only [List.length_cons] at this
        omega

/-- The loop invariant and the stopping condition hold at the end, when the fuel exceeds the
potential. -/
theorem peelLoop_spec (hx : ∀ u, 0 ≤ x u) (hW : W.Nodup) :
    ∀ (f : ℕ) (st : PeelState V), PeelInv x s W st → peelPot W st < f →
      PeelInv x s W ((peelLoop s W f st).eval (sums x)) ∧
        PeelStop s ((peelLoop s W f st).eval (sums x))
  | 0, st, _, hpot => absurd hpot (Nat.not_lt_zero _)
  | f + 1, st, hI, hpot => by
      rw [peelLoop]
      split_ifs with hc
      · exact ⟨hI, Or.inl hc⟩
      split
      · rename_i hnone
        have hemp : st.front = ∅ := Finset.toList_eq_nil.mp (List.argmax_eq_none.mp hnone)
        refine ⟨hI, Or.inr ?_⟩
        simp [hemp]
      rename_i p hsome
      have hp : p ∈ st.front := Finset.mem_toList.mp (List.argmax_mem hsome)
      have hmax : ∀ q ∈ st.front, st.mass q ≤ st.mass p := fun q hq =>
        List.le_of_mem_argmax (Finset.mem_toList.mpr hq) hsome
      have hφ : 1 ≤ max 1 (2 * (node W p).length - 1) := le_max_left _ _
      split_ifs with hm
      · exact ⟨hI, Or.inr fun q hq => (hmax q hq).trans hm⟩
      split
      · rename_i hN
        have := peelPot_erase (W := W) hp
        exact peelLoop_spec hx hW f _ (hI.drop_empty hN) (by omega)
      · rename_i u hN
        have := peelPot_erase (W := W) hp
        exact peelLoop_spec hx hW f _ (hI.remove_leaf hx hp hN hm hc) (by
          have e : peelPot W { st with
              front := st.front.erase p, out := insert u st.out,
              val := Function.update st.val u (st.mass p), rem := st.rem - st.mass p } =
            peelPot W { st with front := st.front.erase p } := rfl
          omega)
      · rename_i u u' t hN
        have hlen : 2 ≤ (node W p).length := by rw [hN]; simp
        simp only [eval_bind, eval_ask]
        have := peelPot_split (W := W) hp hlen (Function.update (Function.update st.mass
          (false :: p) (sums x (node W (false :: p)).toFinset)) (true :: p)
          (st.mass p - sums x (node W (false :: p)).toFinset))
        exact peelLoop_spec hx hW f _ (hI.split hW hp hlen hm) (by omega)

/-- The counting argument of Lemma 8: at each depth, at most `s` split nodes contain a removed
entry, and fewer than `s` others (each kept all its mass, which exceeds `μ / s`). -/
theorem trace_length_le (hx : ∀ u, 0 ≤ x u) (hs : 1 ≤ s) (hW : W.Nodup) {st : PeelState V}
    (hI : PeelInv x s W st) : st.trace.length ≤ 2 * s * Nat.clog 2 W.length := by
  set D := Nat.clog 2 W.length
  set T := st.trace.toFinset
  have hT : T.card = st.trace.length := List.toFinset_card_of_nodup hI.trace_nodup
  have hdepth : ∀ p ∈ T, p.length ∈ Finset.range D := fun p hp =>
    Finset.mem_range.mpr (depth_lt_of_two_le (hI.trace_len p (List.mem_toFinset.mp hp)))
  rw [← hT, Finset.card_eq_sum_card_fiberwise hdepth]
  have hrem0 : 0 ≤ st.rem := hI.rem_eq ▸ Finset.sum_nonneg fun u _ => hx u
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  -- the bound at one depth
  have hlevel : ∀ d ∈ Finset.range D, (T.filter fun p => p.length = d).card ≤ 2 * s := by
    intro d _
    set Td := T.filter fun p => p.length = d
    have hdisj : ∀ p ∈ Td, ∀ q ∈ Td, p ≠ q → Disjoint (node W p).toFinset (node W q).toFinset :=
      fun p hp q hq hpq => by
        rw [Finset.mem_filter] at hp hq
        exact List.disjoint_toFinset_iff_disjoint.mpr
          (node_disjoint hW p q (hp.2.trans hq.2.symm) hpq)
    set A := Td.filter fun p => ((node W p).toFinset ∩ st.out).Nonempty
    set B := Td.filter fun p => ¬ ((node W p).toFinset ∩ st.out).Nonempty
    have hAB : Td.card = A.card + B.card := (Finset.card_filter_add_card_filter_not _).symm
    -- nodes containing a removed entry
    have hA : A.card ≤ s := by
      have hpd : (↑A : Set (List Bool)).PairwiseDisjoint
          (fun p => (node W p).toFinset ∩ st.out) := by
        intro p hp q hq hpq
        exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
          (hdisj p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq)
      calc A.card = ∑ _p ∈ A, 1 := Finset.card_eq_sum_ones A
        _ ≤ ∑ p ∈ A, ((node W p).toFinset ∩ st.out).card :=
            Finset.sum_le_sum fun p hp => Finset.card_pos.mpr (Finset.mem_filter.mp hp).2
        _ = (A.biUnion fun p => (node W p).toFinset ∩ st.out).card := (Finset.card_biUnion hpd).symm
        _ ≤ st.out.card := Finset.card_le_card
            (Finset.biUnion_subset.mpr fun p _ => Finset.inter_subset_right)
        _ ≤ s := hI.out_card
    -- nodes that kept all their mass
    have hB : B.card ≤ s := by
      rcases B.eq_empty_or_nonempty with hBe | hBne
      · rw [hBe]; simp
      have hpd : (↑B : Set (List Bool)).PairwiseDisjoint fun p => (node W p).toFinset :=
        fun p hp q hq hpq => hdisj p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq
      have hsub : B.biUnion (fun p => (node W p).toFinset) ⊆ W.toFinset \ st.out := by
        intro u hu
        obtain ⟨p, hp, hu⟩ := Finset.mem_biUnion.mp hu
        refine Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr
          ((node_sublist W p).subset (List.mem_toFinset.mp hu)), fun hout => ?_⟩
        exact (Finset.mem_filter.mp hp).2 ⟨u, Finset.mem_inter.mpr ⟨hu, hout⟩⟩
      have hsum : ∑ p ∈ B, ∑ u ∈ (node W p).toFinset, x u ≤ st.rem := by
        rw [← Finset.sum_biUnion hpd, hI.rem_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => hx u
      have hlow : ∑ _p ∈ B, st.rem / s < ∑ p ∈ B, ∑ u ∈ (node W p).toFinset, x u :=
        Finset.sum_lt_sum_of_nonempty hBne fun p hp => hI.trace_big p
          (List.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
      rw [Finset.sum_const, nsmul_eq_mul] at hlow
      have h1 : (B.card : ℝ) * (st.rem / s) < st.rem := lt_of_lt_of_le hlow hsum
      have hrem : 0 < st.rem := by
        by_contra h
        have : st.rem = 0 := le_antisymm (not_lt.mp h) hrem0
        rw [this] at h1; simp at h1
      have h2 : (B.card : ℝ) < s := by
        rw [mul_div_assoc'] at h1
        rw [div_lt_iff₀ hsR] at h1
        nlinarith
      exact_mod_cast h2.le
    omega
  calc ∑ d ∈ Finset.range D, (T.filter fun p => p.length = d).card
      ≤ ∑ _d ∈ Finset.range D, 2 * s := Finset.sum_le_sum hlevel
    _ = 2 * s * D := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]

end PeelProofs

/-- The guarantee of Lemma 8 for the output `R` of peeling the row `x` on the entry set `W`. -/
structure PeelSpec (x : V → ℝ) (s : ℕ) (W : Finset V) (R : Peeled V) : Prop where
  out_sub : R.out ⊆ W
  out_card : R.out.card ≤ s
  val_eq : ∀ u, R.val u = if u ∈ R.out then x u else 0
  rem_eq : R.rem = ∑ u ∈ W \ R.out, x u
  out_big : ∀ u ∈ R.out, R.rem / s < x u
  rest_small : R.out.card < s → ∀ u ∈ W \ R.out, x u ≤ R.rem / s

/-- **Lemma 8** (`lem:peel`). Peeling a nonnegative row on the distinct entries `W`, of known
total mass `m`, removes at most `s` entries and learns their exact values; with `μ` the
remaining mass, every removed entry exceeds `μ / s`, and if fewer than `s` entries were removed,
every remaining entry is at most `μ / s`. It uses at most `2 s ⌈log₂ |W|⌉` subset sums (plus
the one subset sum that gives `m`, charged to the caller). -/
theorem peel_spec (x : V → ℝ) (hx : ∀ u, 0 ≤ x u) {s : ℕ} (hs : 1 ≤ s) {W : List V}
    (hW : W.Nodup) {m : ℝ} (hm : m = ∑ u ∈ W.toFinset, x u) :
    PeelSpec x s W.toFinset ((peel s W m).eval (sums x)) ∧
      (peel s W m).cost (sums x) ≤ 2 * s * Nat.clog 2 W.length := by
  have hpot : peelPot W (peelInit (V := V) m) < 2 * W.length + 2 := by
    simp only [peelPot, peelInit, Finset.sum_singleton, node]
    omega
  obtain ⟨hI, hstop⟩ := peelLoop_spec hx hW _ _ (peelInv_init x s W m hm) hpot
  set st := (peelLoop s W (2 * W.length + 2) (peelInit m)).eval (sums x) with hst
  have heval : (peel s W m).eval (sums x) = ⟨st.out, st.val, st.rem⟩ := by
    simp only [peel, eval_map, hst]
  rw [heval]
  refine ⟨⟨hI.out_sub, hI.out_card, hI.val_eq, hI.rem_eq, hI.out_big, ?_⟩, ?_⟩
  · intro hcard u hu
    rcases hstop with h | h
    · simp only at hcard; omega
    obtain ⟨huW, huo⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨p, hp, hup⟩ := hI.cover u (List.mem_toFinset.mp huW) huo
    calc x u ≤ ∑ u' ∈ (node W p).toFinset, x u' :=
          Finset.single_le_sum (fun u' _ => hx u') (List.mem_toFinset.mpr hup)
      _ = st.mass p := (hI.mass_eq p hp).symm
      _ ≤ st.rem / s := h p hp
  · have hc := peelLoop_cost (s := s) (W := W) (sums x) (2 * W.length + 2) (peelInit m)
    have h0 : (peelInit (V := V) m).trace.length = 0 := rfl
    rw [h0, add_zero] at hc
    simp only [peel, cost_map]
    rw [hc]
    exact trace_length_le hx hs hW hI

/-- **Lemma 8** (`lem:peel`) in the paper's form: either every remaining entry is at most
`μ / s`, or `s` entries were removed and each has value at least `μ / s`. -/
theorem PeelSpec.dichotomy {x : V → ℝ} {s : ℕ} {W : Finset V} {R : Peeled V}
    (h : PeelSpec x s W R) :
    (∀ u ∈ W \ R.out, x u ≤ R.rem / s) ∨ (R.out.card = s ∧ ∀ u ∈ R.out, R.rem / s ≤ x u) := by
  by_cases hc : R.out.card < s
  · exact Or.inl (h.rest_small hc)
  · exact Or.inr ⟨le_antisymm h.out_card (not_lt.mp hc), fun u hu => (h.out_big u hu).le⟩


/-! ## The fixed-threshold search of the depth tests -/

/-- The search of a depth test: look in the entries `W` (of known mass `m`) for an entry
heavier than `thr`, splitting only binary-tree nodes above `thr` (`Discovery.explore`), and
return the first heavy entry found, if any. -/
def heavy (thr : ℝ) (W : List V) (m : ℝ) : Comp (Finset V) ℝ (Option V) :=
  (Discovery.explore thr W m).map fun g => W.find? fun u => decide (thr < g u)

/-- The depth-test search: a returned entry is heavier than `thr`; if none is returned, every
entry is at most `thr`; and `thr · cost ≤ m ⌈log₂ |W|⌉` (so at most `s ⌈log₂ |W|⌉` subset sums
when `thr = m / s`: at most `s` nodes are split per depth). -/
theorem heavy_spec (x : V → ℝ) (hx : ∀ u, 0 ≤ x u) {thr : ℝ} (hthr : 0 ≤ thr) {W : List V}
    (hW : W.Nodup) {m : ℝ} (hm : m = ∑ u ∈ W.toFinset, x u) :
    (∀ a, (heavy thr W m).eval (sums x) = some a → a ∈ W ∧ thr < x a) ∧
      ((heavy thr W m).eval (sums x) = none → ∀ u ∈ W, x u ≤ thr) ∧
      thr * (heavy thr W m).cost (sums x) ≤ m * Nat.clog 2 W.length := by
  obtain ⟨he, hc⟩ := Discovery.explore_spec x hx thr W.length W m le_rfl hW hm
  have he' : (Discovery.explore thr W m).eval (sums x) =
      fun u => if u ∈ W ∧ thr < x u then x u else 0 := he
  have key : ∀ u ∈ W, (thr < (if u ∈ W ∧ thr < x u then x u else 0)) ↔ thr < x u := by
    intro u hu
    by_cases h : thr < x u
    · simp [hu, h]
    · simp only [hu, h, and_false, ↓reduceIte, iff_false, not_lt]; exact hthr
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    simp only [heavy, eval_map, he'] at ha
    have hmem := List.mem_of_find?_eq_some ha
    have hp := List.find?_some ha
    simp only [decide_eq_true_eq] at hp
    exact ⟨hmem, (key a hmem).mp hp⟩
  · intro hn u hu
    simp only [heavy, eval_map, he'] at hn
    have := List.find?_eq_none.mp hn u hu
    simp only [decide_eq_true_eq] at this
    exact not_lt.mp fun h => this ((key u hu).mpr h)
  · simp only [heavy, cost_map]
    exact hc

/-! ## The last round: halving and rounding -/

/-- Keep a heavier half of the candidates `W`, padded with zero entries to size `2^k`, until at
most `r` candidates remain. The first half is the first `2^(k-1)` entries; the second half is
the rest, padded implicitly. One subset sum per halving; the other half's mass is the
difference. Returns the candidates and their known total. -/
def halve (r : ℕ) : ℕ → List V → ℝ → Comp (Finset V) ℝ (List V × ℝ)
  | 0, W, m => .pure (W, m)
  | k + 1, W, m =>
    if 2 ^ (k + 1) ≤ r then .pure (W, m) else
    (ask (W.take (2 ^ k)).toFinset).bind fun a =>
      if m - a ≤ a then halve r k (W.take (2 ^ k)) a else halve r k (W.drop (2 ^ k)) (m - a)

/-- The guarantee of halving: the kept candidates form a sublist of at most `r` entries, their
mass is known, and `m · min{2^k, r} ≤ T · 2^k` for the kept total `T`. -/
def HalveGood (x : V → ℝ) (r k : ℕ) (W : List V) (m : ℝ) (H : List V × ℝ) : Prop :=
  H.1.Sublist W ∧ H.1.length ≤ r ∧ H.2 = ∑ u ∈ H.1.toFinset, x u ∧
    m * (min (2 ^ k) r : ℕ) ≤ H.2 * 2 ^ k

/-- Halving (det-sparsifier.tex, Section 4.3, "The last round"): the kept candidates form a sublist
of at most `r` entries with known mass `T`, and `m · min{2^k, r} ≤ T · 2^k` (each halving keeps
at least half); at most `k` subset sums. -/
theorem halve_spec (x : V → ℝ) {r j : ℕ} (hr : r = 2 ^ j) :
    ∀ (k : ℕ) (W : List V) (m : ℝ), W.Nodup → W.length ≤ 2 ^ k →
      m = ∑ u ∈ W.toFinset, x u →
      HalveGood x r k W m ((halve r k W m).eval (sums x)) ∧ (halve r k W m).cost (sums x) ≤ k
  | 0, W, m, _, hlen, hm => by
      have hr1 : 1 ≤ r := hr ▸ Nat.one_le_two_pow
      have e : halve r 0 W m = .pure (W, m) := rfl
      rw [e, eval_pure, cost_pure]
      refine ⟨⟨List.Sublist.refl _, ?_, hm, ?_⟩, le_rfl⟩
      · show W.length ≤ r
        simp only [pow_zero] at hlen; omega
      · rw [min_eq_left (by simpa using hr1)]; simp
  | k + 1, W, m, hW, hlen, hm => by
      by_cases hk : 2 ^ (k + 1) ≤ r
      · have e : halve r (k + 1) W m = .pure (W, m) := by rw [halve, ite_eq_left hk]
        rw [e, eval_pure, cost_pure]
        refine ⟨⟨List.Sublist.refl _, hlen.trans hk, hm, ?_⟩, Nat.zero_le _⟩
        rw [min_eq_left hk]; push_cast; exact le_rfl
      have hrk : r ≤ 2 ^ k := by
        push Not at hk
        rw [hr] at hk ⊢
        exact Nat.pow_le_pow_right (by norm_num)
          (Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right (by norm_num)).mp hk))
      have hmin : (min (2 ^ (k + 1)) r : ℕ) = r := min_eq_right (by push Not at hk; omega)
      have hmin' : (min (2 ^ k) r : ℕ) = r := min_eq_right hrk
      have hsplit : W = W.take (2 ^ k) ++ W.drop (2 ^ k) := (List.take_append_drop _ _).symm
      have hdisj : Disjoint (W.take (2 ^ k)).toFinset (W.drop (2 ^ k)).toFinset :=
        List.disjoint_toFinset_iff_disjoint.mpr (List.disjoint_take_drop hW le_rfl)
      set a := sums x (W.take (2 ^ k)).toFinset with ha
      have ha' : a = ∑ u ∈ (W.take (2 ^ k)).toFinset, x u := rfl
      have hmsum : m = a + ∑ u ∈ (W.drop (2 ^ k)).toFinset, x u := by
        rw [hm, ha']; conv_lhs => rw [hsplit]
        rw [List.toFinset_append, Finset.sum_union hdisj]
      have hlt : (W.take (2 ^ k)).length ≤ 2 ^ k := by simp
      have hld : (W.drop (2 ^ k)).length ≤ 2 ^ k := by
        simp only [List.length_drop]; rw [pow_succ] at hlen; omega
      have e : halve r (k + 1) W m = (ask (W.take (2 ^ k)).toFinset).bind fun a =>
          if m - a ≤ a then halve r k (W.take (2 ^ k)) a
          else halve r k (W.drop (2 ^ k)) (m - a) := by rw [halve, ite_eq_right hk]
      rw [e, eval_bind, cost_bind, eval_ask, cost_ask, ← ha]
      have hrR : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      by_cases hcmp : m - a ≤ a
      · rw [ite_eq_left hcmp]
        obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := halve_spec x hr k _ a
          (hW.sublist (List.take_sublist _ _)) hlt ha'
        refine ⟨⟨h1.trans (List.take_sublist _ _), h2, h3, ?_⟩, by omega⟩
        rw [hmin, pow_succ]
        rw [hmin'] at h4
        nlinarith
      · rw [ite_eq_right hcmp]
        obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := halve_spec x hr k _ (m - a)
          (hW.sublist (List.drop_sublist _ _)) hld (by rw [hmsum]; ring)
        refine ⟨⟨h1.trans (List.drop_sublist _ _), h2, h3, ?_⟩, by omega⟩
        rw [hmin, pow_succ]
        rw [hmin'] at h4
        push Not at hcmp
        nlinarith

/-- Assign `k` slots to the candidates in list order, each within its capacity `cap`. -/
def fill (cap : V → ℕ) : ℕ → List V → V → ℕ
  | _, [] => fun _ => 0
  | k, a :: l => Function.update (fill cap (k - min (cap a) k) l) a (min (cap a) k)

/-- Each candidate receives at most its capacity. -/
theorem fill_le_cap (cap : V → ℕ) : ∀ (k : ℕ) (l : List V) (a : V), fill cap k l a ≤ cap a
  | _, [], _ => by simp [fill]
  | k, b :: l, a => by
      by_cases h : a = b
      · subst h; simp [fill]
      · simp only [fill, Function.update_of_ne h]; exact fill_le_cap cap _ l a

/-- Entries outside the list receive no slot. -/
theorem fill_eq_zero (cap : V → ℕ) : ∀ (k : ℕ) (l : List V) (a : V), a ∉ l → fill cap k l a = 0
  | _, [], _, _ => by simp [fill]
  | k, b :: l, a, ha => by
      simp only [List.mem_cons, not_or] at ha
      simp only [fill, Function.update_of_ne ha.1]; exact fill_eq_zero cap _ l a ha.2

/-- All slots are assigned when the capacities suffice: the total is `min{k, Σ cap}`. -/
theorem fill_sum (cap : V → ℕ) : ∀ (k : ℕ) (l : List V), l.Nodup →
    ∑ a ∈ l.toFinset, fill cap k l a = min k (∑ a ∈ l.toFinset, cap a)
  | k, [], _ => by simp
  | k, b :: l, hnd => by
      have hb : b ∉ l := (List.nodup_cons.mp hnd).1
      have hb' : b ∉ l.toFinset := fun h => hb (List.mem_toFinset.mp h)
      rw [List.toFinset_cons, Finset.sum_insert hb', Finset.sum_insert hb']
      simp only [fill, Function.update_self]
      have : ∑ a ∈ l.toFinset, Function.update (fill cap (k - min (cap b) k) l) b
          (min (cap b) k) a = ∑ a ∈ l.toFinset, fill cap (k - min (cap b) k) l a :=
        Finset.sum_congr rfl fun a ha => Function.update_of_ne (by
          intro h; subst h; exact hb' ha) _ _
      rw [this, fill_sum cap _ l (List.nodup_cons.mp hnd).2]
      omega

/-- The probabilities of the last round: capacities `⌊2 r w_a / T⌋` with `T = ∑ w_a`, `r`
slots assigned in list order within the capacities, divided by `r`. -/
def slotProb (r : ℕ) (C : List V) (w : V → ℝ) (a : V) : ℝ :=
  (fill (fun b => ⌊2 * r * w b / ∑ c ∈ C.toFinset, w c⌋₊) r C a : ℝ) / r

/-- The last-round selection of a row with candidate set `Z` of known mass `T₀`: halve the
padded set down to at most `r` candidates, read their individual weights, and round. -/
def select (r : ℕ) (Z : Finset V) (T₀ : ℝ) : Comp (Finset V) ℝ (V → ℝ) :=
  (halve r (Nat.clog 2 Z.card) Z.toList T₀).bind fun H =>
    (forFun (fun a => ask {a}) (fun _ => 0) H.1).map fun w => slotProb r H.1 w

/-- The padded size `2^⌈log₂ n⌉` is below `2n`. -/
theorem two_pow_clog_lt (n : ℕ) (hn : 1 ≤ n) : 2 ^ Nat.clog 2 n < 2 * n := by
  rcases Nat.lt_or_ge 1 n with h | h
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
    obtain ⟨K, hK⟩ : ∃ K, Nat.clog 2 n = K + 1 := ⟨Nat.clog 2 ((n + 2 - 1) / 2),
      Nat.clog_of_two_le (by norm_num) h⟩
    rw [hK] at h1 ⊢
    simp only [Nat.pred_succ] at h1
    rw [pow_succ]; omega
  · have : n = 1 := by omega
    subst this; simp

/-- The last-round selection (det-sparsifier.tex, Section 4.3, "The last round"): on the honest
oracle of a nonnegative row with positive mass `T₀ = x(Z)` and `r = 2^j`, the output is a
probability vector supported on `Z` with denominator `r` and
`T₀ · p(a) ≤ 4 max{1, |Z|/r} · x(a)` (halving keeps `T ≥ ½ T₀ min{1, r/|Z|}`, and
`p(a) ≤ 2 x(a) / T`); it uses at most `⌈log₂ |Z|⌉ + r` subset sums. -/
theorem select_spec (x : V → ℝ) (hx : ∀ u, 0 ≤ x u) {r j : ℕ} (hr : r = 2 ^ j) {Z : Finset V}
    {T₀ : ℝ} (hT₀ : T₀ = ∑ u ∈ Z, x u) (hpos : 0 < T₀) :
    (∀ a, 0 ≤ (select r Z T₀).eval (sums x) a) ∧
      (∀ a, (select r Z T₀).eval (sums x) a ≠ 0 → a ∈ Z) ∧
      ∑ a ∈ Z, (select r Z T₀).eval (sums x) a = 1 ∧
      (∀ a, ∃ k : ℕ, (select r Z T₀).eval (sums x) a = k / r) ∧
      (∀ a, T₀ * (select r Z T₀).eval (sums x) a ≤ 4 * max 1 (Z.card / r : ℝ) * x a) ∧
      (select r Z T₀).cost (sums x) ≤ Nat.clog 2 Z.card + r := by
  have hr1 : 1 ≤ r := hr ▸ Nat.one_le_two_pow
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr1
  have hZne : Z.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [hT₀, h] at hpos; simp at hpos
  have hZ1 : 1 ≤ Z.card := Finset.card_pos.mpr hZne
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := halve_spec x hr (Nat.clog 2 Z.card) Z.toList T₀
    (Finset.nodup_toList Z) (by rw [Finset.length_toList]; exact Nat.le_pow_clog (by norm_num) _)
    (by rw [Finset.toList_toFinset]; exact hT₀)
  set H := (halve r (Nat.clog 2 Z.card) Z.toList T₀).eval (sums x)
  set C := H.1
  set K := Nat.clog 2 Z.card
  have hCnd : C.Nodup := (Finset.nodup_toList Z).sublist h1
  have hCZ : ∀ a ∈ C, a ∈ Z := fun a ha => Finset.mem_toList.mp (h1.subset ha)
  have hread : (forFun (fun a => ask {a}) (fun _ => 0) C).eval (sums x) =
      fun a => if a ∈ C then x a else 0 := by
    rw [eval_forFun]; funext a; simp [sums]
  have heval :
      (select r Z T₀).eval (sums x) = slotProb r C (fun a => if a ∈ C then x a else 0) := by
    simp only [select, eval_bind, eval_map]
    change slotProb r C ((forFun (fun a => ask {a}) (fun _ => 0) C).eval (sums x)) = _
    rw [hread]
  set w : V → ℝ := fun a => if a ∈ C then x a else 0
  have hT : ∑ c ∈ C.toFinset, w c = H.2 := by
    rw [h3]; exact Finset.sum_congr rfl fun c hc => by simp [w, List.mem_toFinset.mp hc]
  -- the kept total is positive and large
  have h2K : (0 : ℝ) < 2 ^ K := by positivity
  have hminpos : (0 : ℝ) < min (2 ^ K : ℕ) r := by
    have : 0 < min (2 ^ K) r := lt_min (Nat.two_pow_pos K) hr1
    exact_mod_cast this
  have hH2 : T₀ * (min (2 ^ K) r : ℕ) ≤ H.2 * 2 ^ K := by exact_mod_cast h4
  have hTpos : 0 < H.2 := by
    by_contra hneg
    push Not at hneg
    have : H.2 * 2 ^ K ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg h2K.le
    have : 0 < T₀ * (min (2 ^ K) r : ℕ) := mul_pos hpos hminpos
    linarith
  -- capacities
  set cap : V → ℕ := fun b => ⌊2 * r * w b / ∑ c ∈ C.toFinset, w c⌋₊
  have hw0 : ∀ a, 0 ≤ w a := fun a => by simp only [w]; split_ifs <;> simp [hx a]
  have hcapsum : r ≤ ∑ a ∈ C.toFinset, cap a := by
    have hlt : ∀ a ∈ C.toFinset, 2 * r * w a / H.2 - 1 < (cap a : ℝ) := fun a _ => by
      simp only [cap, hT]; linarith [Nat.lt_floor_add_one (2 * r * w a / H.2)]
    have hCne : C.toFinset.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [← hT, h] at hTpos; simp at hTpos
    have := Finset.sum_lt_sum_of_nonempty hCne hlt
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, hT] at this
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    rw [mul_div_assoc, div_self hTpos.ne', mul_one] at this
    have hCr : (C.toFinset.card : ℝ) ≤ r := by
      rw [List.toFinset_card_of_nodup hCnd]; exact_mod_cast h2
    have : (r : ℝ) < ∑ a ∈ C.toFinset, (cap a : ℝ) := by linarith
    rw [← Nat.cast_sum] at this
    exact_mod_cast this.le
  have hfill := fill_sum cap r C hCnd
  rw [min_eq_left hcapsum] at hfill
  have hp : ∀ a, (select r Z T₀).eval (sums x) a = (fill cap r C a : ℝ) / r := fun a => by
    rw [heval]; rfl
  refine ⟨fun a => by rw [hp]; positivity, ?_, ?_, fun a => ⟨fill cap r C a, hp a⟩, ?_, ?_⟩
  · intro a ha
    rw [hp] at ha
    by_contra haZ
    have : a ∉ C := fun h => haZ (hCZ a h)
    rw [fill_eq_zero cap r C a this] at ha
    simp at ha
  · have hsub : C.toFinset ⊆ Z := fun a ha => hCZ a (List.mem_toFinset.mp ha)
    rw [← Finset.sum_subset hsub (fun a _ ha => by
      rw [hp, fill_eq_zero cap r C a (fun h => ha (List.mem_toFinset.mpr h))]; simp)]
    simp only [hp, ← Finset.sum_div]
    rw [← Nat.cast_sum, hfill, div_self hrR.ne']
  · intro a
    rw [hp]
    by_cases haC : a ∈ C
    · -- p(a) ≤ 2 x(a) / T and T₀ ≤ 2 T max{1, |Z|/r}
      have hcap : (fill cap r C a : ℝ) ≤ 2 * r * x a / H.2 := by
        have := fill_le_cap cap r C a
        calc (fill cap r C a : ℝ) ≤ cap a := by exact_mod_cast this
          _ ≤ 2 * r * w a / ∑ c ∈ C.toFinset, w c := Nat.floor_le (by
              rw [hT]; exact div_nonneg (by positivity [hw0 a]) hTpos.le)
          _ = 2 * r * x a / H.2 := by simp [w, haC, hT]
      have hpa : (fill cap r C a : ℝ) / r ≤ 2 * x a / H.2 := by
        rw [div_le_iff₀ hrR]
        calc (fill cap r C a : ℝ) ≤ 2 * r * x a / H.2 := hcap
          _ = 2 * x a / H.2 * r := by ring
      have hZK : (2 ^ K : ℝ) < 2 * Z.card := by
        have := two_pow_clog_lt Z.card hZ1
        exact_mod_cast this
      have hT0b : T₀ ≤ 2 * H.2 * max 1 (Z.card / r : ℝ) := by
        rcases le_total (2 ^ K) r with hle | hle
        · rw [min_eq_left hle] at hH2
          push_cast at hH2
          have : T₀ ≤ H.2 := le_of_mul_le_mul_right hH2 h2K
          have : 1 ≤ max 1 (Z.card / r : ℝ) := le_max_left _ _
          nlinarith
        · rw [min_eq_right hle] at hH2
          have hmax : (Z.card / r : ℝ) ≤ max 1 (Z.card / r : ℝ) := le_max_right _ _
          have : T₀ * r ≤ H.2 * 2 ^ K := hH2
          have h' : T₀ * r ≤ H.2 * (2 * Z.card) := this.trans
            (mul_le_mul_of_nonneg_left hZK.le hTpos.le)
          have h'' : (Z.card : ℝ) = Z.card / r * r := by field_simp
          rw [h''] at h'
          have : T₀ ≤ 2 * H.2 * (Z.card / r) := by
            have h3' : T₀ * r ≤ (2 * H.2 * (Z.card / r : ℝ)) * r := by
              rw [show (2 * H.2 * (Z.card / r : ℝ)) * r = H.2 * (2 * (Z.card / r * r)) by ring]
              exact h'
            exact le_of_mul_le_mul_right h3' hrR
          nlinarith
      calc T₀ * ((fill cap r C a : ℝ) / r) ≤ T₀ * (2 * x a / H.2) :=
            mul_le_mul_of_nonneg_left hpa (hT₀ ▸ Finset.sum_nonneg fun u _ => hx u)
        _ = 2 * x a * (T₀ / H.2) := by ring
        _ ≤ 2 * x a * (2 * max 1 (Z.card / r : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by linarith [hx a])
            rw [div_le_iff₀ hTpos]; linarith [hT0b]
        _ = 4 * max 1 (Z.card / r : ℝ) * x a := by ring
    · rw [fill_eq_zero cap r C a haC]
      simp only [Nat.cast_zero, zero_div, mul_zero]
      exact mul_nonneg (by positivity) (hx a)
  · have h5' : (halve r (Nat.clog 2 Z.card) Z.toList T₀).cost (sums x) ≤ Nat.clog 2 Z.card := h5
    have h2' : ((halve r (Nat.clog 2 Z.card) Z.toList T₀).eval (sums x)).1.length ≤ r := h2
    simp only [select, cost_bind, cost_map]
    rw [cost_forFun]
    simp only [cost_ask, List.map_const', List.sum_replicate, smul_eq_mul, mul_one]
    omega

/-! ## Lemma 9: covering spread rows (program part) -/

/-- Query the row on every set of the public list `Ls`. -/
def table (Ls : List (Finset V)) : Comp (Finset V) ℝ (Finset V → ℝ) :=
  forFun (fun Z => ask Z) (fun _ => 0) Ls

/-- The table of a row: its subset sums on the sets of the list, one subset sum each. -/
theorem table_spec (x : V → ℝ) (Ls : List (Finset V)) :
    (table Ls).eval (sums x) = (fun Z => if Z ∈ Ls then sums x Z else 0) ∧
      (table Ls).cost (sums x) = Ls.length := by
  refine ⟨by rw [table, eval_forFun]; rfl, ?_⟩
  rw [table, cost_forFun]
  simp

/-- The greedy choice of Lemma 9: a set of the list qualifying for the most unassigned rows. -/
def best (Ls : List (Finset V)) (q : V → Finset V → Bool) (U : Finset V) : Option (Finset V) :=
  Ls.argmax fun Z => (U.filter fun v => q v Z).card

/-- The greedy assignment of Lemma 9, with at most `k` choices: choose a set qualifying for the
most unassigned rows `U` (`q v Z`: row `v` qualifies for `Z`), assign these rows to it, and
continue with the others. -/
def greedy (Ls : List (Finset V)) (q : V → Finset V → Bool) :
    ℕ → Finset V → V → Option (Finset V)
  | 0, _, _ => none
  | k + 1, U, v =>
    match best Ls q U with
    | none => none
    | some Z => if v ∈ U ∧ q v Z then some Z
        else greedy Ls q k (U.filter fun v => ¬ q v Z) v

/-- An assigned row qualifies for its chosen set, which belongs to the list. -/
theorem greedy_sound (Ls : List (Finset V)) (q : V → Finset V → Bool) :
    ∀ (k : ℕ) (U : Finset V) (v : V) (Z : Finset V), greedy Ls q k U v = some Z →
      v ∈ U ∧ Z ∈ Ls ∧ q v Z = true
  | 0, _, _, _, h => by simp [greedy] at h
  | k + 1, U, v, Z, h => by
      rcases hb : best Ls q U with _ | Z'
      · simp [greedy, hb] at h
      simp only [greedy, hb] at h
      split_ifs at h with hv
      · simp only [Option.some.injEq] at h
        subst h
        exact ⟨hv.1, List.argmax_mem (show Ls.argmax _ = some Z' from hb), hv.2⟩
      · have := greedy_sound Ls q k _ v Z h
        exact ⟨(Finset.mem_filter.mp this.1).1, this.2⟩

/-- At most `k` sets are chosen in `k` rounds. -/
theorem greedy_card (Ls : List (Finset V)) (q : V → Finset V → Bool) :
    ∀ (k : ℕ) (U : Finset V), ∃ S : Finset (Finset V), S.card ≤ k ∧
      ∀ v Z, greedy Ls q k U v = some Z → Z ∈ S
  | 0, U => ⟨∅, by simp, fun v Z h => by simp [greedy] at h⟩
  | k + 1, U => by
      rcases hb : best Ls q U with _ | Z'
      · exact ⟨∅, by simp, fun v Z h => by simp [greedy, hb] at h⟩
      obtain ⟨S, hS, hSZ⟩ := greedy_card Ls q k (U.filter fun v => ¬ q v Z')
      refine ⟨insert Z' S, (Finset.card_insert_le _ _).trans (by omega), fun v Z h => ?_⟩
      simp only [greedy, hb] at h
      split_ifs at h
      · simp only [Option.some.injEq] at h; subst h; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hSZ v Z h)

omit [DecidableEq V] in
/-- Double counting of qualifying pairs. -/
theorem sum_card_filter_eq (Ls : List (Finset V)) (q : V → Finset V → Bool) (U : Finset V) :
    (Ls.map fun Z => (U.filter fun v => q v Z).card).sum =
      ∑ v ∈ U, (Ls.filter (q v)).length := by
  induction Ls with
  | nil => simp
  | cons Z Ls ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.filter_cons]
      rw [Finset.card_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases h : q v Z <;> simp [h]; omega

omit [DecidableEq V] in
/-- Each greedy choice assigns at least half of the unassigned rows. -/
theorem best_halves (Ls : List (Finset V)) (q : V → Finset V → Bool) (U : Finset V)
    (hhalf : ∀ v ∈ U, Ls.length ≤ 2 * (Ls.filter (q v)).length) {Z : Finset V}
    (hZ : best Ls q U = some Z) : 2 * (U.filter fun v => ¬ q v Z).card ≤ U.card := by
  have hne : Ls ≠ [] := fun h => by simp [best, h] at hZ
  have hlen : 0 < Ls.length := List.length_pos_iff.mpr hne
  have hmax : ∀ Z' ∈ Ls, (U.filter fun v => q v Z').card ≤ (U.filter fun v => q v Z).card :=
    fun Z' hZ' => List.le_of_mem_argmax (f := fun Z => (U.filter fun v => q v Z).card) hZ'
      (show Ls.argmax _ = some Z from hZ)
  have hsum := sum_card_filter_eq Ls q U
  have hle : (Ls.map fun Z' => (U.filter fun v => q v Z').card).sum ≤
      Ls.length * (U.filter fun v => q v Z).card := by
    have := List.sum_le_length_nsmul (Ls.map fun Z' => (U.filter fun v => q v Z').card)
      (U.filter fun v => q v Z).card (by
        intro a ha
        obtain ⟨Z', hZ', rfl⟩ := List.mem_map.mp ha
        exact hmax Z' hZ')
    simpa using this
  have hlow : U.card * Ls.length ≤ 2 * ∑ v ∈ U, (Ls.filter (q v)).length := by
    rw [Finset.mul_sum, Finset.card_eq_sum_ones, Finset.sum_mul]
    exact Finset.sum_le_sum fun v hv => by simpa using hhalf v hv
  have hsplit := Finset.card_filter_add_card_filter_not (s := U) (fun v => q v Z = true)
  have h2 : U.card ≤ 2 * (U.filter fun v => q v Z).card := by
    by_contra hcon
    push Not at hcon
    have : U.card * Ls.length ≤ 2 * (Ls.length * (U.filter fun v => q v Z).card) := by
      rw [← hsum] at hlow; omega
    have : Ls.length * U.card < Ls.length * U.card := by nlinarith
    omega
  simp only [Bool.not_eq_true] at hsplit ⊢
  omega

/-- Lemma 9 (`lem:cover`), the greedy count: if every row qualifies for at least half of the list
(with multiplicity), each choice assigns at least half of the unassigned rows, so fewer than
`2^k` rows are all assigned within `k` rounds. -/
theorem greedy_complete (Ls : List (Finset V)) (q : V → Finset V → Bool) (hne : Ls ≠ []) :
    ∀ (k : ℕ) (U : Finset V), (∀ v ∈ U, Ls.length ≤ 2 * (Ls.filter (q v)).length) →
      U.card < 2 ^ k → ∀ v ∈ U, ∃ Z, greedy Ls q k U v = some Z
  | 0, U, _, hU, v, hv => by
      simp only [pow_zero, Nat.lt_one_iff, Finset.card_eq_zero] at hU
      simp [hU] at hv
  | k + 1, U, hhalf, hU, v, hv => by
      rcases hb : best Ls q U with _ | Z
      · exact absurd (List.argmax_eq_none.mp (show Ls.argmax _ = none from hb)) hne
      by_cases hq : q v Z = true
      · exact ⟨Z, by simp [greedy, hb, hv, hq]⟩
      · have hh := best_halves Ls q U hhalf hb
        obtain ⟨Z', hZ'⟩ := greedy_complete Ls q hne k (U.filter fun v => ¬ q v Z)
          (fun v' hv' => hhalf v' (Finset.mem_filter.mp hv').1)
          (by rw [pow_succ] at hU; omega) v (Finset.mem_filter.mpr ⟨hv, hq⟩)
        refine ⟨Z', ?_⟩
        simp only [greedy, hb]
        rw [ite_eq_right (fun h => hq h.2)]
        exact hZ'

/-- **Lemma 9** (`lem:cover`), the selection: given public covering lists (`CoverProvider`),
`2 ≤ s ≤ |U| ≤ n`, at most `n` rows `y v` (`v ∈ R`) that are probability rows on `U` with
entries at most `1/s`, and a qualification test `q` agreeing on the list with
`y v (Z) ≥ 1/(2s)`, the greedy choice with `L = ⌈log₂(2n)⌉` rounds assigns to every row a
chosen subset of `U` of size at most `5|U|/s` carrying at least `1/(2s)` of its mass, and
chooses at most `L` subsets. The list has length at most `Ccov · s · L` (the subset sums
per row). -/
theorem cover_spec {Ccov n : ℕ} {lists : ℕ → Finset V → List (Finset V)}
    (hprov : CoverProvider Ccov n lists) {s : ℕ} {U : Finset V} (hs : 2 ≤ s) (hsU : s ≤ U.card)
    (hUn : U.card ≤ n) (R : Finset V) (hRn : R.card ≤ n) (y : V → V → ℝ)
    (hy0 : ∀ v ∈ R, ∀ u ∈ U, 0 ≤ y v u) (hy1 : ∀ v ∈ R, ∑ u ∈ U, y v u = 1)
    (hycap : ∀ v ∈ R, ∀ u ∈ U, y v u ≤ 1 / s) (q : V → Finset V → Bool)
    (hq : ∀ v ∈ R, ∀ Z ∈ lists s U, q v Z = decide (1 / (2 * s : ℝ) ≤ ∑ u ∈ Z, y v u)) :
    (∀ v ∈ R, ∃ Z, greedy (lists s U) q (logLen n) R v = some Z) ∧
      (∀ v Z, greedy (lists s U) q (logLen n) R v = some Z →
        v ∈ R ∧ Z ∈ lists s U ∧ Z ⊆ U ∧ (Z.card : ℝ) ≤ 5 * U.card / s ∧
          1 / (2 * s : ℝ) ≤ ∑ u ∈ Z, y v u) ∧
      (∃ S : Finset (Finset V), S.card ≤ logLen n ∧
        ∀ v Z, greedy (lists s U) q (logLen n) R v = some Z → Z ∈ S) ∧
      (lists s U).length ≤ Ccov * s * logLen n := by
  obtain ⟨⟨hne, hsets, hcov⟩, hlen⟩ := hprov s U hs hsU hUn
  refine ⟨?_, ?_, greedy_card _ _ _ _, hlen⟩
  · apply greedy_complete _ _ hne
    · intro v hv
      rw [List.filter_congr (fun Z hZ => hq v hv Z hZ)]
      have hyU : ∀ u ∈ U, y v u ≤ 1 / (s : ℝ) := hycap v hv
      exact hcov (y v) (hy0 v hv) (hy1 v hv) hyU
    · have hn1 : 1 ≤ n := by omega
      have : 2 * n ≤ 2 ^ logLen n := Nat.le_pow_clog (by norm_num) _
      omega
  · intro v Z h
    obtain ⟨hv, hZ, hqZ⟩ := greedy_sound _ _ _ _ v Z h
    obtain ⟨hZU, hZcard⟩ := hsets Z hZ
    rw [hq v hv Z hZ, decide_eq_true_eq] at hqZ
    exact ⟨hv, hZ, hZU, hZcard, hqZ⟩

/-- **Lemma 9** (`lem:cover`) for rows accessed by subset sums: query every row `x v`
(`v ∈ R`, at most `n` rows) on every set of the public list `lists s U` (`table`, at most
`Ccov · s · L` subset sums per row), and run the greedy choice on the answers, a row qualifying
for `Z` when its normalized restriction to `U` puts mass at least `1/(2s)` on `Z`. If every row
is nonnegative with positive mass `m v` on `U` and entries at most `m v / s` on `U`, every row is
assigned a chosen subset `Z ⊆ U` with `|Z| ≤ 5|U|/s` and `x v (Z) ≥ m v / (2s)`, and at most
`L` subsets are chosen. -/
theorem cover_rows {Ccov n : ℕ} {lists : ℕ → Finset V → List (Finset V)}
    (hprov : CoverProvider Ccov n lists) {s : ℕ} {U : Finset V} (hs : 2 ≤ s) (hsU : s ≤ U.card)
    (hUn : U.card ≤ n) (R : Finset V) (hRn : R.card ≤ n) (x : V → V → ℝ)
    (hx : ∀ v ∈ R, ∀ u, 0 ≤ x v u) (m : V → ℝ) (hm : ∀ v ∈ R, m v = ∑ u ∈ U, x v u)
    (hmpos : ∀ v ∈ R, 0 < m v) (hcap : ∀ v ∈ R, ∀ u ∈ U, x v u ≤ m v / s) :
    (∀ v ∈ R, ∃ Z, greedy (lists s U) (fun v Z => decide (1 / (2 * s : ℝ) ≤
        (table (lists s U)).eval (sums (x v)) Z / m v)) (logLen n) R v = some Z) ∧
      (∀ v Z, greedy (lists s U) (fun v Z => decide (1 / (2 * s : ℝ) ≤
          (table (lists s U)).eval (sums (x v)) Z / m v)) (logLen n) R v = some Z →
        v ∈ R ∧ Z ⊆ U ∧ (Z.card : ℝ) ≤ 5 * U.card / s ∧ m v / (2 * s) ≤ ∑ u ∈ Z, x v u) ∧
      (∃ S : Finset (Finset V), S.card ≤ logLen n ∧
        ∀ v Z, greedy (lists s U) (fun v Z => decide (1 / (2 * s : ℝ) ≤
          (table (lists s U)).eval (sums (x v)) Z / m v)) (logLen n) R v = some Z → Z ∈ S) ∧
      (∀ v, (table (lists s U)).cost (sums (x v)) ≤ Ccov * s * logLen n) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  obtain ⟨hall, hprop, hS, hlen⟩ := cover_spec hprov hs hsU hUn R hRn (fun v u => x v u / m v)
    (fun v hv u _ => div_nonneg (hx v hv u) (hmpos v hv).le)
    (fun v hv => by rw [← Finset.sum_div, ← hm v hv, div_self (hmpos v hv).ne'])
    (fun v hv u hu => by
      rw [div_le_iff₀ (hmpos v hv)]
      calc x v u ≤ m v / s := hcap v hv u hu
        _ = 1 / s * m v := by ring)
    (fun v Z => decide (1 / (2 * s : ℝ) ≤ (table (lists s U)).eval (sums (x v)) Z / m v))
    (fun v hv Z hZ => by
      show decide _ = decide _
      rw [(table_spec (x v) (lists s U)).1]
      simp only [hZ, ↓reduceIte, sums, Finset.sum_div])
  refine ⟨hall, fun v Z h => ?_, hS, fun v => by rw [(table_spec _ _).2]; exact hlen⟩
  obtain ⟨hv, _, hZU, hZc, hq⟩ := hprop v Z h
  refine ⟨hv, hZU, hZc, ?_⟩
  rw [← Finset.sum_div, le_div_iff₀ (hmpos v hv)] at hq
  rw [div_le_iff₀ (by positivity)]
  calc m v = 1 / (2 * s) * m v * (2 * s) := by field_simp
    _ ≤ (∑ u ∈ Z, x v u) * (2 * s) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith

/-! ## Rows of a graph -/

section Graph

variable [Fintype V]

/-- The row of `v` in `G` with the entries of `F` removed: `ω_v` of the paper for the set `F`
of entries removed in the row of `v` (the diagonal entry is zero). -/
def resRow (G : WeightedGraph V) (v : V) (F : Finset V) (u : V) : ℝ :=
  if u ∈ insert v F then 0 else G.w v u

omit [Fintype V] in
/-- Residual rows are nonnegative. -/
theorem resRow_nonneg (G : WeightedGraph V) (v : V) (F : Finset V) (u : V) :
    0 ≤ resRow G v F u := by
  unfold resRow; split_ifs <;> simp [G.nonneg]

omit [Fintype V] in
/-- Residual rows are entrywise at most the rows of `G`. -/
theorem resRow_le (G : WeightedGraph V) (v : V) (F : Finset V) (u : V) :
    resRow G v F u ≤ G.w v u := by
  unfold resRow; split_ifs <;> simp [G.nonneg]

/-- A rectangle `w_G(X, Y)` of disjoint sets from three cut queries (`eq:rect`). -/
def rect (X Y : Finset V) : Comp (Finset V) ℝ ℝ :=
  (ask X).bind fun a => (ask Y).bind fun b => (ask (X ∪ Y)).bind fun c => .pure ((a + b - c) / 2)

/-- `eq:rect`: three cut queries give a rectangle. -/
theorem rect_eval (G : WeightedGraph V) {X Y : Finset V} (h : Disjoint X Y) :
    (rect X Y).eval G.cut = G.cross X Y := by
  simp only [rect, eval_bind, eval_ask, eval_pure]
  rw [G.cross_eq_three_cuts h]

omit [Fintype V] in
/-- A rectangle costs three cut queries. -/
theorem rect_cost (o : Finset V → ℝ) (X Y : Finset V) : (rect X Y).cost o = 3 := by
  simp [rect]

/-- A subset sum of `resRow G v F` over `S`: the rectangle `w_G({v}, S ∖ ({v} ∪ F))`. -/
def rowSum (v : V) (F S : Finset V) : Comp (Finset V) ℝ ℝ := rect {v} (S \ insert v F)

/-- A subset sum of `resRow G v F` is one rectangle of `G` (Lemma 3(a)). -/
theorem rowSum_eval (G : WeightedGraph V) (v : V) (F S : Finset V) :
    (rowSum v F S).eval G.cut = sums (resRow G v F) S := by
  rw [rowSum, rect_eval G (by simp)]
  simp only [cross, Finset.sum_singleton, sums, resRow]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sdiff_eq_filter]

omit [Fintype V] in
/-- A subset sum of a residual row costs three cut queries. -/
theorem rowSum_cost (o : Finset V → ℝ) (v : V) (F S : Finset V) : (rowSum v F S).cost o = 3 :=
  rect_cost o _ _

/-- Run a row program on the row `resRow G v F`, answering each subset sum with a rectangle. -/
def onRow {β : Type} (v : V) (F : Finset V) (c : Comp (Finset V) ℝ β) : Comp (Finset V) ℝ β :=
  Comp.subst (rowSum v F) c

/-- A row program run on rectangles returns what it returns on the honest subset-sum oracle of the
residual row. -/
theorem eval_onRow {β : Type} (G : WeightedGraph V) (v : V) (F : Finset V)
    (c : Comp (Finset V) ℝ β) : (onRow v F c).eval G.cut = c.eval (sums (resRow G v F)) :=
  eval_subst _ _ _ (fun S => rowSum_eval G v F S) c

/-- A row program run on rectangles costs at most three cut queries per subset sum. -/
theorem cost_onRow_le {β : Type} (G : WeightedGraph V) (v : V) (F : Finset V)
    (c : Comp (Finset V) ℝ β) :
    (onRow v F c).cost G.cut ≤ 3 * c.cost (sums (resRow G v F)) :=
  cost_subst_le _ _ _ (fun S => rowSum_eval G v F S) (fun S => (rowSum_cost _ v F S).le) c

end Graph

end

end CutQueryComplexity.DeterministicSparsifier.Rows
