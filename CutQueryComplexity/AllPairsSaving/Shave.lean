import CutQueryComplexity.AllPairsSaving.PathCount
import CutQueryComplexity.AllPairs.Shaving
import CutQueryComplexity.Primitive.Learn

/-! # Shaving the blocks ([LS] p. 4)

Milestone M4, steps 3–5 of `docs/RANDOMIZED_GOMORY_HU_PLAN.md`. The old blocks are the classes of a
block map `p : V → B` (in the program, the membership vectors `key sel` of the selected near-minimum
shores).

* `stats p`: the degree `d(v)` and the degree `e(v)` out of the old block of `v`, in `3n` cut
  queries (`stats_eval`). `checkedStats p` checks each vertex's two counts separately (natural
  numbers within the vertex's capacity bounds) and falls back to the public default `d = e = 0`
  if one check fails (`guardStats_valid`); on simple graphs it returns the true statistics
  (`checkedStats_eval`).
* `Keep t₀ d e v`: `4 t₀ < d(v)` and `4 e(v) ≤ d(v)`. `refineMap p d e t₀` keeps the kept vertices of
  each old block together and makes every other vertex a singleton; it is computed from public data
  and the measured statistics.
* `thin`: on a simple graph, if every old block has a side of at most `t₀` vertices on a minimum
  `s`–`t` shore `S`, then every refined block has a side of at most one vertex on `S`. A kept
  nonterminal has more than `t₀` neighbours on its own side inside its old block, since moving it
  cannot lower the cut; so all kept nonterminals of an old block lie on one side, and the other side
  holds at most one terminal.
* `residual_mem_graphFamily`: the refined interblock graph lies in the M3 family
  `graphFamily (key sel) q M` whenever `9 ∑_{S ∈ sel} (c_G(S) − k) + 4 t₀ n ≤ M`, for a unit flow of
  value `k ≤ n`. Its edges are the flow edges (family 1), up to `8n` edges in each old block among
  those exposed by shaving (family 2), and the remaining `R`: the idle edges between old blocks
  (`card_idle_cross_le`) and the exposed edges beyond `8n` per old block. An old block `W` exposes at
  most `4 t₀ |W| + 4 c_G(W)` edges, and `∑_W max(c_G(W) − 2k, 0) ≤ 2 ∑ (c_G(S) − k)`
  (`block_excess`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CutQueryComplexity.AllPairsSaving

open Finset WeightedGraph AllPairsAudit InterblockDecode
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {B : Type} [Fintype B] [DecidableEq B]

/-! ## Measured statistics -/

/-- Degrees and degrees out of the old block, from `3n` cut queries. -/
def stats (p : V → B) : DTree (Finset V) ℝ ((V → ℝ) × (V → ℝ)) (3 * Fintype.card V) :=
  ((DTree.queryAll (fun v : V => ({v} : Finset V)) (fun _ => (0 : ℝ))).bind fun degree =>
    (DTree.queryAll (fun v => fiber p (p v)) (fun _ => (0 : ℝ))).bind fun blockCut =>
      (DTree.queryAll (fun v => (fiber p (p v)).erase v) (fun _ => (0 : ℝ))).map
        (fun deleted => (degree, fun v => (degree v + blockCut v - deleted v) / 2))).cast
        (by omega)

theorem stats_eval (G : WeightedGraph V) (p : V → B) :
    (stats p).eval G.cut = (G.degree, fun v => incident G v (fiber p (p v))ᶜ) := by
  have hdeg : (DTree.queryAll (fun v : V => ({v} : Finset V)) (fun _ => (0 : ℝ))).eval G.cut =
      G.degree := by simp [DTree.eval, DTree.queryAll_run]
  have hblock : (DTree.queryAll (fun v => fiber p (p v)) (fun _ => (0 : ℝ))).eval G.cut =
      fun v => G.cut (fiber p (p v)) := by
    rw [DTree.eval, DTree.queryAll_run]
  have hdeleted : (DTree.queryAll (fun v => (fiber p (p v)).erase v) (fun _ => (0 : ℝ))).eval
      G.cut = fun v => G.cut ((fiber p (p v)).erase v) := by
    rw [DTree.eval, DTree.queryAll_run]
  simp only [stats, DTree.eval_cast, DTree.eval_bind, hdeg, hblock, DTree.eval_map, hdeleted]
  apply congrArg (fun b : V → ℝ => (G.degree, b))
  funext v
  have hv : v ∈ fiber p (p v) := by simp
  have he := cut_erase G hv
  simp only [crossing, hv, ↓reduceIte] at he
  linarith

/-! ## The refined blocks -/

/-- **The shaving rule**: keep `v` if `4 t₀ < d(v)` and `4 e(v) ≤ d(v)`. -/
def Keep (t₀ : ℕ) (d e : V → ℝ) (v : V) : Prop := 4 * (t₀ : ℝ) < d v ∧ 4 * e v ≤ d v

/-- The kept vertices of the old block `b`. -/
def keptIn (p : V → B) (d e : V → ℝ) (t₀ : ℕ) (b : B) : Finset V :=
  (fiber p b).filter (Keep t₀ d e)

/-- The representative of the kept vertices of `b` (any kept vertex, by choice). -/
def keptRep (p : V → B) (d e : V → ℝ) (t₀ : ℕ) (b : B) (v : V) : V :=
  if h : (keptIn p d e t₀ b).Nonempty then Classical.choose h else v

/-- **The refined block map**: kept vertices go to their old block's representative, the others
to themselves. -/
def refineMap (p : V → B) (d e : V → ℝ) (t₀ : ℕ) (v : V) : V :=
  if Keep t₀ d e v then keptRep p d e t₀ (p v) v else v

theorem keptRep_spec (p : V → B) (d e : V → ℝ) (t₀ : ℕ) {v : V} (hv : Keep t₀ d e v) :
    p (keptRep p d e t₀ (p v) v) = p v ∧ Keep t₀ d e (keptRep p d e t₀ (p v) v) := by
  have hm : v ∈ keptIn p d e t₀ (p v) := by simp [keptIn, hv]
  have hn : (keptIn p d e t₀ (p v)).Nonempty := ⟨v, hm⟩
  have hc := Classical.choose_spec hn
  rw [keptRep, dite_eq_left hn]
  simpa only [keptIn, mem_filter, mem_fiber] using hc

theorem keptRep_congr (p : V → B) (d e : V → ℝ) (t₀ : ℕ) {u v : V} (hu : Keep t₀ d e u)
    (hv : Keep t₀ d e v) (h : p u = p v) :
    keptRep p d e t₀ (p u) u = keptRep p d e t₀ (p v) v := by
  have hnu : (keptIn p d e t₀ (p u)).Nonempty := ⟨u, by simp [keptIn, hu]⟩
  have hnv : (keptIn p d e t₀ (p v)).Nonempty := ⟨v, by simp [keptIn, hv]⟩
  rw [keptRep, dite_eq_left hnu, keptRep, dite_eq_left hnv]
  congr 2
  rw [h]

/-- Two distinct vertices share a refined block only if both are kept in one old block. -/
theorem refineMap_eq_cases (p : V → B) (d e : V → ℝ) (t₀ : ℕ) {u v : V} (hne : u ≠ v)
    (he : refineMap p d e t₀ u = refineMap p d e t₀ v) :
    Keep t₀ d e u ∧ Keep t₀ d e v ∧ p u = p v := by
  by_cases hu : Keep t₀ d e u
  · have hru := keptRep_spec p d e t₀ hu
    by_cases hv : Keep t₀ d e v
    · have hrv := keptRep_spec p d e t₀ hv
      simp only [refineMap, hu, hv, ↓reduceIte] at he
      exact ⟨hu, hv, hru.1.symm.trans ((congrArg p he).trans hrv.1)⟩
    · simp only [refineMap, hu, hv, ↓reduceIte] at he
      exact absurd (he ▸ hru.2) hv
  · by_cases hv : Keep t₀ d e v
    · have hrv := keptRep_spec p d e t₀ hv
      simp only [refineMap, hu, hv, ↓reduceIte] at he
      exact absurd (he.symm ▸ hrv.2) hu
    · simp only [refineMap, hu, hv, ↓reduceIte] at he
      exact absurd he hne

theorem refineMap_same (p : V → B) (d e : V → ℝ) (t₀ : ℕ) {u v : V} (hu : Keep t₀ d e u)
    (hv : Keep t₀ d e v) (h : p u = p v) : refineMap p d e t₀ u = refineMap p d e t₀ v := by
  simp only [refineMap, hu, hv, ↓reduceIte]
  exact keptRep_congr p d e t₀ hu hv h

/-- **The shaved block map** of a graph: `refineMap` on the true statistics. -/
def shaveMap (G : WeightedGraph V) (p : V → B) (t₀ : ℕ) : V → V :=
  refineMap p G.degree (fun v => incident G v (fiber p (p v))ᶜ) t₀

/-! ## Minimum cuts are thin on the refined blocks -/

/-- On a minimum shore, a nonterminal has at most half its degree across. -/
theorem two_mul_across_le {G : WeightedGraph V} {s t : V} {S : Finset V}
    (hS : IsSTMinCut G s t S) {x : V} (hxs : x ≠ s) (hxt : x ≠ t) :
    2 * crossing G S x ≤ G.degree x := by
  by_cases hx : x ∈ S
  · have h := cut_erase G hx
    have hmin := hS.2.2 (S.erase x) (mem_erase.mpr ⟨Ne.symm hxs, hS.1⟩)
      (fun h' => hS.2.1 (mem_of_mem_erase h'))
    linarith
  · have h := cut_insert G hx
    have hmin := hS.2.2 (insert x S) (mem_insert_of_mem hS.1)
      (by simp [Ne.symm hxt, hS.2.1])
    simp only [crossing, hx, ↓reduceIte]
    linarith

/-- A kept nonterminal has more than `t₀` vertices of its own side in its old block. -/
theorem own_side_card {G : WeightedGraph V} (hG : Unweighted G) {s t : V} {S : Finset V}
    (hS : IsSTMinCut G s t S) (p : V → B) (t₀ : ℕ) {x : V} (hxs : x ≠ s) (hxt : x ≠ t)
    (hk : Keep t₀ G.degree (fun v => incident G v (fiber p (p v))ᶜ) x) (X : Finset V)
    (hX : X = S ∨ X = Sᶜ) (hxX : x ∈ X) : (t₀ : ℝ) < ((fiber p (p x) ∩ X).card : ℝ) := by
  have hcross := two_mul_across_le hS hxs hxt
  have hown : G.degree x ≤ 2 * incident G x X := by
    have htot := incident_add_compl G x X
    rcases hX with rfl | rfl
    · simp only [crossing, hxX, ↓reduceIte] at hcross
      linarith
    · have hxS : x ∉ S := mem_compl.mp hxX
      simp only [crossing, hxS, ↓reduceIte] at hcross
      rw [compl_compl] at htot
      linarith
  have hsplit := AllPairs.incident_inter_bound G x X (fiber p (p x))
  have hcard := AllPairs.incident_le_card hG x (X ∩ fiber p (p x))
  obtain ⟨hd, he⟩ := hk
  rw [inter_comm]
  linarith

/-- **Thinness** ([LS] p. 4): every refined block has a side of at most one vertex on a minimum
shore that is fine for the old blocks. -/
theorem thin {G : WeightedGraph V} (hG : Unweighted G) {s t : V} {S : Finset V}
    (hS : IsSTMinCut G s t S) (p : V → B) (t₀ : ℕ)
    (hfine : ∀ b : B, (fiber p b ∩ S).card ≤ t₀ ∨ (fiber p b \ S).card ≤ t₀) (b : V) :
    (fiber (shaveMap G p t₀) b ∩ S).card ≤ 1 ∨ (fiber (shaveMap G p t₀) b \ S).card ≤ 1 := by
  set q := shaveMap G p t₀
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  obtain ⟨u, hu, hus⟩ := exists_mem_ne h1 s
  obtain ⟨v, hv, hvt⟩ := exists_mem_ne h2 t
  obtain ⟨huq, huS⟩ := mem_inter.mp hu
  obtain ⟨hvq, hvS⟩ := mem_sdiff.mp hv
  have hne : u ≠ v := fun h => hvS (h ▸ huS)
  have he : q u = q v := by rw [mem_fiber] at huq hvq; rw [huq, hvq]
  obtain ⟨hku, hkv, hp⟩ := refineMap_eq_cases _ _ _ _ hne he
  have hut : u ≠ t := fun h => hS.2.1 (h ▸ huS)
  have hvs : v ≠ s := fun h => hvS (h ▸ hS.1)
  have hcu := own_side_card hG hS p t₀ hus hut hku S (Or.inl rfl) huS
  have hcv := own_side_card hG hS p t₀ hvs hvt hkv Sᶜ (Or.inr rfl) (mem_compl.mpr hvS)
  rw [← hp] at hcv
  have hsd : fiber p (p u) ∩ Sᶜ = fiber p (p u) \ S := by ext; simp
  rw [hsd] at hcv
  rcases hfine (p u) with h | h
  · have : ((fiber p (p u) ∩ S).card : ℝ) ≤ t₀ := by exact_mod_cast h
    linarith
  · have : ((fiber p (p u) \ S).card : ℝ) ≤ t₀ := by exact_mod_cast h
    linarith


/-! ## The refined interblock graph lies in the M3 family -/

/-- In a simple graph the incident weight counts neighbours. -/
theorem incident_eq_card {G : WeightedGraph V} (hG : Unweighted G) (v : V) (W : Finset V) :
    incident G v W = ((W.filter fun x => G.w v x = 1).card : ℝ) := by
  rw [incident, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun x _ => ?_
  rcases hG v x with h | h <;> simp [h]

theorem cut_eq_sum_incident (G : WeightedGraph V) (W : Finset V) :
    G.cut W = ∑ w ∈ W, incident G w Wᶜ := rfl

/-- A removed vertex has at most `4 t₀ + 4 e(v)` neighbours anywhere. -/
theorem incident_le_of_not_keep (G : WeightedGraph V) (p : V → B) (t₀ : ℕ) {w : V}
    (hw : ¬Keep t₀ G.degree (fun v => incident G v (fiber p (p v))ᶜ) w) (W : Finset V) :
    incident G w W ≤ 4 * t₀ + 4 * incident G w (fiber p (p w))ᶜ := by
  have h1 := incident_le_degree G w W
  have h2 := incident_nonneg G w (fiber p (p w))ᶜ
  have h3 : (0 : ℝ) ≤ t₀ := Nat.cast_nonneg _
  simp only [Keep, not_and_or, not_lt, not_le] at hw
  rcases hw with h | h <;> linarith

/-- **Exposed edges** ([LS] p. 4): the edges of an old block `W` with a removed endpoint number
at most `4 t₀ |W| + 4 c_G(W)`. -/
theorem card_exposed_le {G : WeightedGraph V} (hG : Unweighted G) (p : V → B) (t₀ : ℕ) (β : B)
    (X : Finset (Sym2 V))
    (hX : ∀ u v, s(u, v) ∈ X → G.w u v = 1 ∧ p u = β ∧ p v = β ∧
      (¬Keep t₀ G.degree (fun v => incident G v (fiber p (p v))ᶜ) u ∨
        ¬Keep t₀ G.degree (fun v => incident G v (fiber p (p v))ᶜ) v)) :
    (X.card : ℝ) ≤ 4 * t₀ * (fiber p β).card + 4 * G.cut (fiber p β) := by
  have hsub : X ⊆ ((fiber p β).filter fun w =>
      ¬Keep t₀ G.degree (fun v => incident G v (fiber p (p v))ᶜ) w).biUnion fun w =>
        ((fiber p β).filter fun x => G.w w x = 1).image fun x => s(w, x) := by
    intro z hz
    induction z using Sym2.ind with
    | h u v =>
      obtain ⟨hw, hu, hv, hk⟩ := hX u v hz
      rw [mem_biUnion]
      rcases hk with hk | hk
      · exact ⟨u, by simp [hu, hk], mem_image.mpr ⟨v, by simp [hv, hw], rfl⟩⟩
      · have hw' : G.w v u = 1 := by rw [G.symm]; exact hw
        exact ⟨v, by simp [hv, hk], mem_image.mpr ⟨u, by simp [hu, hw'], Sym2.eq_swap⟩⟩
  have hbound : ∀ w ∈ (fiber p β).filter fun w =>
      ¬Keep t₀ G.degree (fun v => incident G v (fiber p (p v))ᶜ) w,
      ((((fiber p β).filter fun x => G.w w x = 1).image fun x => s(w, x)).card : ℝ) ≤
        4 * t₀ + 4 * incident G w (fiber p β)ᶜ := by
    intro w hw
    obtain ⟨hwW, hk⟩ := mem_filter.mp hw
    have hpw : p w = β := (mem_fiber p β w).mp hwW
    calc _ ≤ (((fiber p β).filter fun x => G.w w x = 1).card : ℝ) := by
          exact_mod_cast card_image_le
      _ = incident G w (fiber p β) := (incident_eq_card hG w _).symm
      _ ≤ 4 * t₀ + 4 * incident G w (fiber p (p w))ᶜ := incident_le_of_not_keep G p t₀ hk _
      _ = _ := by rw [hpw]
  have hnn : ∀ w ∈ fiber p β, 0 ≤ 4 * (t₀ : ℝ) + 4 * incident G w (fiber p β)ᶜ := fun w _ => by
    have := incident_nonneg G w (fiber p β)ᶜ
    positivity
  calc (X.card : ℝ) ≤ ((((fiber p β).filter fun w =>
        ¬Keep t₀ G.degree (fun v => incident G v (fiber p (p v))ᶜ) w).biUnion fun w =>
          ((fiber p β).filter fun x => G.w w x = 1).image fun x => s(w, x)).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ w ∈ (fiber p β).filter (fun w =>
          ¬Keep t₀ G.degree (fun v => incident G v (fiber p (p v))ᶜ) w),
          ((((fiber p β).filter fun x => G.w w x = 1).image fun x => s(w, x)).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ w ∈ (fiber p β).filter (fun w =>
          ¬Keep t₀ G.degree (fun v => incident G v (fiber p (p v))ᶜ) w),
          (4 * (t₀ : ℝ) + 4 * incident G w (fiber p β)ᶜ) := sum_le_sum hbound
    _ ≤ ∑ w ∈ fiber p β, (4 * (t₀ : ℝ) + 4 * incident G w (fiber p β)ᶜ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w hw _ => hnn w hw
    _ = 4 * t₀ * (fiber p β).card + 4 * G.cut (fiber p β) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, cut_eq_sum_incident]
        ring

theorem blockOf_eq_fiber (sel : Finset (Finset V)) (c : Finset (Finset V)) :
    blockOf sel c = fiber (key sel) c := by
  ext v
  simp [mem_blockOf]

theorem sum_card_fiber (p : V → B) : ∑ β : B, ((fiber p β).card : ℝ) = Fintype.card V := by
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset V)) (t := (univ : Finset B))
    (f := p) (fun _ _ => mem_coe.mpr (mem_univ _))
  rw [card_univ] at h
  rw [h, Nat.cast_sum]
  refine sum_congr rfl fun β _ => ?_
  congr 2
  ext v
  simp

/-- **The refined interblock graph is in the M3 family** ([LS] Lemma 4). For a unit flow of value
`k ≤ n` and source shores `sel`, the interblock graph of the shaved map of the blocks of `sel` lies in
`graphFamily (key sel) q M` whenever `9 ∑_{S ∈ sel} (c_G(S) − k) + 4 t₀ n ≤ M`. -/
theorem residual_mem_graphFamily {G : WeightedGraph V} (hG : Unweighted G) {s t : V} {k : ℕ}
    {f : V → V → ℝ} (hf : UnitFlow G s t k f) (hst : s ≠ t) (hk : k ≤ Fintype.card V)
    (sel : Finset (Finset V)) (hsel : ∀ S ∈ sel, s ∈ S ∧ t ∉ S) (t₀ M : ℕ)
    (hM : 9 * ∑ S ∈ sel, (G.cut S - k) + 4 * t₀ * Fintype.card V ≤ M) :
    G.residual (shaveMap G (key sel) t₀) ∈
      graphFamily (key sel) (shaveMap G (key sel) t₀) M := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
  set p := key sel with hp
  set q := shaveMap G p t₀ with hq
  set X := (edgesOf G ∩ crossPairs q) \ flowEdges f with hX
  set Xc := X ∩ crossPairs p with hXc
  set Xβ : Finset (Finset V) → Finset (Sym2 V) := fun β => X.filter fun e => e.map p = s(β, β)
    with hXβ
  have hchoose : ∀ β, ∃ D ⊆ Xβ β, D.card = min (Xβ β).card (8 * Fintype.card V) := fun β =>
    exists_subset_card_eq (min_le_left _ _)
  choose Dβ hDsub hDcard using hchoose
  set D := univ.biUnion Dβ with hD
  set Rest := univ.biUnion fun β => Xβ β \ Dβ β with hRest
  set R := Xc ∪ Rest with hR
  -- the uncovered edges
  have hXE : X ⊆ edgesOf G := fun z hz => (mem_inter.mp (mem_sdiff.mp hz).1).1
  have hXidle : X ⊆ idleEdges G f := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := mem_sdiff.mp hz
    rcases mem_union.mp (edgesOf_subset_flow_idle (mem_inter.mp hz1).1) with h | h
    · exact absurd h hz2
    · exact h
  have hXmk : ∀ u v, s(u, v) ∈ X → u ≠ v ∧ G.w u v = 1 ∧ q u ≠ q v := by
    intro u v h
    obtain ⟨h1, -⟩ := mem_sdiff.mp h
    obtain ⟨hE, hC⟩ := mem_inter.mp h1
    obtain ⟨huv, hw⟩ := mk_mem_edgesOf.mp hE
    exact ⟨huv, hw, (mk_mem_crossPairs.mp hC).2⟩
  have hXβmk : ∀ β u v, s(u, v) ∈ Xβ β → G.w u v = 1 ∧ p u = β ∧ p v = β ∧
      (¬Keep t₀ G.degree (fun v => incident G v (fiber p (p v))ᶜ) u ∨
        ¬Keep t₀ G.degree (fun v => incident G v (fiber p (p v))ᶜ) v) := by
    intro β u v h
    obtain ⟨hx, hm⟩ := mem_filter.mp h
    obtain ⟨-, hw, hqne⟩ := hXmk u v hx
    obtain ⟨hu, hv⟩ := mk_map_eq_iff.mp hm
    refine ⟨hw, hu, hv, ?_⟩
    by_contra hc
    push Not at hc
    exact hqne (refineMap_same p _ _ t₀ hc.1 hc.2 (hu.trans hv.symm))
  -- the three families
  have hA := hf.flowEdges_mem_orderFamily hk
  have hDfam : D ∈ blockFamily p (8 * Fintype.card V) := by
    refine mem_blockFamily.mpr ⟨?_, fun β => ?_⟩
    · intro z hz
      obtain ⟨β, -, hzβ⟩ := mem_biUnion.mp hz
      have hz' := hDsub β hzβ
      induction z using Sym2.ind with
      | h u v =>
        obtain ⟨hx, hm⟩ := mem_filter.mp hz'
        obtain ⟨hu, hv⟩ := mk_map_eq_iff.mp hm
        exact mk_mem_inPairs.mpr ⟨(hXmk u v hx).1, hu.trans hv.symm⟩
    · have hsub : D.filter (fun e => e.map p = s(β, β)) ⊆ Dβ β := by
        intro z hz
        obtain ⟨hzD, hm⟩ := mem_filter.mp hz
        obtain ⟨β', -, hzβ'⟩ := mem_biUnion.mp hzD
        have hm' := (mem_filter.mp (hDsub β' hzβ')).2
        rw [hm] at hm'
        have : β = β' := by
          rcases Sym2.eq_iff.mp hm' with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h
        rw [this]
        exact hzβ'
      calc _ ≤ (Dβ β).card := card_le_card hsub
        _ = min (Xβ β).card (8 * Fintype.card V) := hDcard β
        _ ≤ 8 * Fintype.card V := min_le_right _ _
  -- the remaining edges are few
  have hXc_card : (Xc.card : ℝ) ≤ ∑ S ∈ sel, (G.cut S - k) := by
    have hsub : Xc ⊆ idleEdges G f ∩ crossPairs p := inter_subset_inter_right hXidle
    calc (Xc.card : ℝ) ≤ ((idleEdges G f ∩ crossPairs p).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ ≤ ∑ S ∈ sel, idleOut G f S := hf.card_idle_cross_le hG sel
      _ ≤ ∑ S ∈ sel, (G.cut S - k) := by
          refine sum_le_sum fun S hS => ?_
          rw [hf.cut_shore (hsel S hS).1 (hsel S hS).2]
          have := posIn_nonneg f S
          linarith
  have hpart : ∀ β, ((Xβ β \ Dβ β).card : ℝ) ≤
      4 * t₀ * (fiber p β).card + 4 * max (G.cut (fiber p β) - 2 * k) 0 := by
    intro β
    have h1 := card_sdiff_add_card_eq_card (hDsub β)
    have h2 := hDcard β
    have hX := card_exposed_le hG p t₀ β (Xβ β) (hXβmk β)
    have hkn : (k : ℝ) ≤ Fintype.card V := by exact_mod_cast hk
    have hfib : (0 : ℝ) ≤ 4 * t₀ * (fiber p β).card := by positivity
    have hmax := le_max_left (G.cut (fiber p β) - 2 * k) 0
    have hmax0 := le_max_right (G.cut (fiber p β) - 2 * k) 0
    rcases le_total (Xβ β).card (8 * Fintype.card V) with h | h
    · rw [min_eq_left h] at h2
      have : (Xβ β \ Dβ β).card = 0 := by omega
      rw [this, Nat.cast_zero]
      positivity
    · rw [min_eq_right h] at h2
      have : ((Xβ β \ Dβ β).card : ℝ) = (Xβ β).card - 8 * Fintype.card V := by
        have : (Xβ β \ Dβ β).card + 8 * Fintype.card V = (Xβ β).card := by omega
        rw [← this]
        push_cast
        ring
      rw [this]
      linarith
  have hRest_card : (Rest.card : ℝ) ≤ 4 * t₀ * Fintype.card V + 8 * ∑ S ∈ sel, (G.cut S - k) := by
    have hex := hf.block_excess hst sel hsel
    simp only [blockOf_eq_fiber] at hex
    calc (Rest.card : ℝ) ≤ ∑ β : Finset (Finset V), ((Xβ β \ Dβ β).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ β : Finset (Finset V),
            (4 * t₀ * (fiber p β).card + 4 * max (G.cut (fiber p β) - 2 * k) 0) :=
          sum_le_sum fun β _ => hpart β
      _ = 4 * t₀ * ∑ β : Finset (Finset V), ((fiber p β).card : ℝ) +
            4 * ∑ β : Finset (Finset V), max (G.cut (fiber p β) - 2 * k) 0 := by
          rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ 4 * t₀ * Fintype.card V + 8 * ∑ S ∈ sel, (G.cut S - k) := by
          rw [sum_card_fiber]
          linarith
  have hRfam : R ∈ smallFamily V M := by
    refine mem_smallFamily.mpr ⟨?_, ?_⟩
    · intro z hz
      have hzX : z ∈ X := by
        rcases mem_union.mp hz with h | h
        · exact (mem_inter.mp h).1
        · obtain ⟨β, -, hzβ⟩ := mem_biUnion.mp h
          exact (mem_filter.mp (mem_sdiff.mp hzβ).1).1
      exact filter_subset _ _ (hXE hzX)
    · have hcard : (R.card : ℝ) ≤ M := by
        calc (R.card : ℝ) ≤ (Xc.card : ℝ) + Rest.card := by exact_mod_cast card_union_le _ _
          _ ≤ 9 * ∑ S ∈ sel, (G.cut S - k) + 4 * t₀ * Fintype.card V := by linarith
          _ ≤ M := hM
      exact_mod_cast hcard
  -- coverage
  have hsubE : flowEdges f ∪ D ∪ R ⊆ edgesOf G := by
    intro z hz
    rcases mem_union.mp hz with h | h
    · rcases mem_union.mp h with h | h
      · exact hf.flowEdges_subset h
      · obtain ⟨β, -, hzβ⟩ := mem_biUnion.mp h
        exact hXE (mem_filter.mp (hDsub β hzβ)).1
    · rcases mem_union.mp h with h | h
      · exact hXE (mem_inter.mp h).1
      · obtain ⟨β, -, hzβ⟩ := mem_biUnion.mp h
        exact hXE (mem_filter.mp (mem_sdiff.mp hzβ).1).1
  have hcover : edgesOf G ∩ crossPairs q ⊆ flowEdges f ∪ D ∪ R := by
    intro z hz
    by_cases hA' : z ∈ flowEdges f
    · exact mem_union_left _ (mem_union_left _ hA')
    have hzX : z ∈ X := mem_sdiff.mpr ⟨hz, hA'⟩
    induction z using Sym2.ind with
    | h u v =>
      by_cases hpuv : p u = p v
      · have hzβ : s(u, v) ∈ Xβ (p u) := mem_filter.mpr ⟨hzX, mk_map_eq_iff.mpr ⟨rfl, hpuv.symm⟩⟩
        by_cases hzD : s(u, v) ∈ Dβ (p u)
        · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨p u, mem_univ _, hzD⟩))
        · exact mem_union_right _ (mem_union_right _
            (mem_biUnion.mpr ⟨p u, mem_univ _, mem_sdiff.mpr ⟨hzβ, hzD⟩⟩))
      · exact mem_union_right _ (mem_union_left _
          (mem_inter.mpr ⟨hzX, mk_mem_crossPairs.mpr ⟨(hXmk u v hzX).1, hpuv⟩⟩))
  exact (graphFamily_spec p q M hn).2.2 G hG _ hA D hDfam R hRfam hsubE hcover


/-! ## Validating the measured statistics

The program must not assume that answers are honest. Before shaving it checks that every reported
degree is a natural number `d ≤ n − 1` and every reported degree out of the old block a natural
number `e ≤ d` that fits the block: `e ≤ |W_vᶜ|` and `d − e ≤ |W_v \ v|`. If one check fails it uses
the public default `d = e = 0`, which keeps no vertex. On a simple graph the checks always pass
(`guardStats_honest`), so the guard changes no honest run and makes no query. The checks are local:
each vertex's counts are checked on their own, so statistics that pass need not be realized jointly
by any simple graph (three vertices may all report degree one). The proofs need only the local
checks. -/

/-- Per-vertex checks of the reported statistics: for every vertex the degree `d` and the degree
`e` out of its old block are natural numbers with `d ≤ n − 1`, `e ≤ d`, `e ≤ |W_vᶜ|` and
`d − e ≤ |W_v \ v|`. The vertices are checked separately, so this does not say that one simple graph
realizes all the counts. -/
def ValidStats (p : V → B) (de : (V → ℝ) × (V → ℝ)) : Prop :=
  ∀ v, ∃ d e : ℕ, de.1 v = (d : ℝ) ∧ de.2 v = (e : ℝ) ∧
    d ≤ Fintype.card V - 1 ∧ e ≤ d ∧ e ≤ (fiber p (p v))ᶜ.card ∧
    d - e ≤ ((fiber p (p v)).erase v).card

/-- The reported statistics if they are valid, the public default `0, 0` otherwise. -/
def guardStats (p : V → B) (de : (V → ℝ) × (V → ℝ)) : (V → ℝ) × (V → ℝ) :=
  if ValidStats p de then de else ((fun _ => 0), (fun _ => 0))

/-- Every reply passes the guard as valid statistics. -/
theorem guardStats_valid (p : V → B) (de : (V → ℝ) × (V → ℝ)) :
    ValidStats p (guardStats p de) ∧
      (¬ValidStats p de → guardStats p de = ((fun _ => 0), (fun _ => 0))) := by
  unfold guardStats
  split_ifs with h
  · exact ⟨h, fun hn => (hn h).elim⟩
  · exact ⟨fun _ => ⟨0, 0, by simp⟩, fun _ => rfl⟩

/-- On a simple graph the guard returns the true statistics. -/
theorem guardStats_honest (p : V → B) {G : WeightedGraph V} (hG : Unweighted G) :
    guardStats p ((stats p).eval G.cut) = (stats p).eval G.cut := by
  rw [guardStats, stats_eval]
  apply ite_eq_left
  intro v
  set W := fiber p (p v)
  set e := (Wᶜ.filter fun x => G.w v x = 1).card
  have he : incident G v Wᶜ = (e : ℝ) := incident_eq_card hG _ _
  have hd := BoundedFlowMinCut.degree_eq_natDegree hG v
  refine ⟨BoundedFlowMinCut.natDegree G v, e, hd, he, BoundedFlowMinCut.natDegree_le G v, ?_,
    card_filter_le _ _, ?_⟩
  · have h := incident_le_degree G v Wᶜ
    rw [he, hd] at h
    exact_mod_cast h
  · have h := AllPairs.incident_le_card hG v (W.erase v)
    rw [incident_erase_self] at h
    have hs := incident_add_compl G v W
    rw [he, hd] at hs
    apply Nat.sub_le_iff_le_add.mpr
    exact_mod_cast (show (BoundedFlowMinCut.natDegree G v : ℝ) ≤ ((W.erase v).card : ℝ) + e by
      linarith)

/-- The validated statistics: `stats` with the guard, still `3n` queries. -/
def checkedStats (p : V → B) : DTree (Finset V) ℝ ((V → ℝ) × (V → ℝ)) (3 * Fintype.card V) :=
  (stats p).map (guardStats p)

theorem checkedStats_eval_read (p : V → B) (read : Finset V → ℝ) :
    (checkedStats p).eval read = guardStats p ((stats p).eval read) := by
  rw [checkedStats, DTree.eval_map]

theorem checkedStats_eval (p : V → B) {G : WeightedGraph V} (hG : Unweighted G) :
    (checkedStats p).eval G.cut = (G.degree, fun v => incident G v (fiber p (p v))ᶜ) := by
  rw [checkedStats_eval_read, guardStats_honest p hG, stats_eval]

end

end CutQueryComplexity.AllPairsSaving
