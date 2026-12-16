import CutQueryComplexity.AllPairsSaving.Walk
import CutQueryComplexity.AllPairsSaving.NearMin
import CutQueryComplexity.BoundedFlowMinCut.Flow.Basic
import CutQueryComplexity.CanonicalST.Augmentation.MaxFlow
import CutQueryComplexity.InterblockDecode.Encode

/-! # A maximum flow explains the interblock edges ([LS] Lemma 4)

Milestone M4, step 2 of `docs/RANDOMIZED_GOMORY_HU_PLAN.md`. The flow is used only in proofs; the
algorithm never computes it.

`UnitFlow G s t k f`: `f` is an antisymmetric `s`–`t` flow of value `k` on the edges of the simple
graph `G`, with values in `{−1, 0, 1}` and a numbering `π` of the vertices that increases along
every arc of positive flow. `exists_unitFlow`: one exists with `k = λ_G(s, t)`, from the library's
acyclic integral maximum flow (`CanonicalST.Augmentation.exists_acyclic_integral_of_cut_lower`) and
its topological numbering.

Write `pos f u v = [f u v > 0]` and `idle G f u v = [f u v = 0] w(u, v)`. Then
`w = idle + pos + pos†` and `f = pos − pos†` on every pair (`w_eq`, `f_eq`), so for every source
shore `S` (`cut_shore`)
```text
c_G(S) = idleOut S + k + 2 · posIn S,
```
where `idleOut S` counts the edges leaving `S` without flow and `posIn S` the arcs of positive flow
entering `S`. This is [LS]'s `u_i + 2 b_i = c_G(S_i) − g`, from conservation alone.

**Paths.** For `k ≥ 1` the positive arcs contain a simple `s`–`t` path (`exists_path`); removing its
unit flow leaves a `UnitFlow` of value `k − 1` (`unitFlow_sub_path`). By induction on `k`, for every
labelling `κ` of the vertices by finsets (`visit_excess`)
```text
∑_c max(inflow_c + k [κ s = c] − k, 0) ≤ 2 · upflow,
```
where `inflow_c` counts the positive arcs entering label `c` and `upflow` the coordinates switched on
along positive arcs: each path contributes its own excess visits, bounded by `Walk.visits_excess_le`.

`block_excess` ([LS] Lemma 4, `c_G(W) ≤ 2g + a_W` with `∑ a_W ≤ 2mD`): for a selection `sel` of
source shores with blocks `W`,
`∑_W max(c_G(W) − 2k, 0) ≤ 2 ∑_{S ∈ sel} (c_G(S) − k)`.

**Edge sets** (as `Finset (Sym2 V)`, for M3). Every edge of `G` carries flow (`flowEdges f`) or not
(`idleEdges G f`; `edgesOf_subset_flow_idle`), and the flow edges are edges of `G`
(`flowEdges_subset`). In the topological numbering every prefix is left by at most `k` positive
arcs, so for `k ≤ n` the flow edges lie in M3's order family `orderFamily V (n²)`
(`flowEdges_mem_orderFamily`, [LS] p. 4). The idle edges between different blocks number at most
`∑_{S ∈ sel} idleOut S` (`card_idle_cross_le`, the first claim of [LS] Lemma 4).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CutQueryComplexity.AllPairsSaving

open Finset WeightedGraph Certificate BoundedFlowMinCut CanonicalST.Augmentation
open DirectedUnitST.Repair InterblockDecode
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Unit flows -/

/-- An acyclic `s`–`t` flow of value `k` with values in `{−1, 0, 1}` on the edges of `G`. -/
structure UnitFlow (G : WeightedGraph V) (s t : V) (k : ℕ) (f : V → V → ℝ) : Prop where
  anti : IsFlow f
  vals : ∀ u v, f u v = -1 ∨ f u v = 0 ∨ f u v = 1
  supp : ∀ u v, f u v ≠ 0 → G.w u v = 1
  div : ∀ x, netOut f x = (if x = s then (k : ℝ) else 0) - (if x = t then (k : ℝ) else 0)
  order : ∃ π : V ≃ Fin (Fintype.card V), ∀ u v, 0 < f u v → π u < π v

theorem unitCapacity_le_one (G : WeightedGraph V) (u v : V) : unitCapacity G u v ≤ 1 := by
  unfold unitCapacity
  split_ifs <;> omega

/-- **A maximum flow exists**: a `UnitFlow` whose value is the minimum `s`–`t` cut of `G`. -/
theorem exists_unitFlow {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G) {s t : V}
    (hst : s ≠ t) : ∃ k : ℕ, ∃ f, UnitFlow G s t k f ∧ (k : ℝ) = terminalValue G s t := by
  have hr0 := terminalValue_nonneg G s t
  have hrint := terminalValue_integer hG s t
  obtain ⟨f, hf, hcap, hdiv, hint, hcyc⟩ := exists_acyclic_integral_of_cut_lower
    (unitCapacity G) (unitCapacity_diag G) hst hr0 hrint
    (fun S hs ht => by rw [unitCapacity_cut hG]; exact terminalValue_le_cut G hst hs ht)
  obtain ⟨k, hk⟩ := hrint.exists_nat hr0
  have hle : ∀ u v, f u v ≤ 1 := fun u v =>
    (hcap u v).trans (by exact_mod_cast unitCapacity_le_one G u v)
  have hge : ∀ u v, -1 ≤ f u v := fun u v => by
    have := hle v u
    rw [hf u v] at this
    linarith
  have hvals : ∀ u v, f u v = -1 ∨ f u v = 0 ∨ f u v = 1 := by
    intro u v
    obtain ⟨z, hz⟩ := hint u v
    have h1 : (z : ℝ) ≤ 1 := hz ▸ hle u v
    have h2 : (-1 : ℝ) ≤ z := hz ▸ hge u v
    have h1' : z ≤ 1 := by exact_mod_cast h1
    have h2' : -1 ≤ z := by exact_mod_cast h2
    rw [hz]
    have : z = -1 ∨ z = 0 ∨ z = 1 := by omega
    rcases this with rfl | rfl | rfl <;> simp
  have hone : ∀ u v, f u v = 1 → G.w u v = 1 := by
    intro u v h
    have hc := hcap u v
    rw [h, unitCapacity_cast hG] at hc
    rcases hG u v with h0 | h0
    · rw [h0] at hc; linarith
    · exact h0
  obtain ⟨p, hpinj, hp⟩ := topological_numbering hcyc
  have hbij : Function.Bijective p := (Fintype.bijective_iff_injective_and_card p).mpr
    ⟨hpinj, by simp⟩
  refine ⟨k, f, ⟨hf, hvals, ?_, ?_, ⟨Equiv.ofBijective p hbij, fun u v h => hp u v h⟩⟩, hk.symm⟩
  · intro u v h
    rcases hvals u v with h1 | h1 | h1
    · have : f v u = 1 := by rw [hf u v, h1]; norm_num
      rw [G.symm]
      exact hone v u this
    · exact absurd h1 h
    · exact hone u v h1
  · intro x
    rw [hdiv x, hk]

/-! ## Splitting the edges by their flow -/

/-- An arc of positive flow. -/
def pos (f : V → V → ℝ) (u v : V) : ℝ := if 0 < f u v then 1 else 0

/-- An edge without flow. -/
def idle (G : WeightedGraph V) (f : V → V → ℝ) (u v : V) : ℝ := if f u v = 0 then G.w u v else 0

theorem pos_nonneg (f : V → V → ℝ) (u v : V) : 0 ≤ pos f u v := by
  unfold pos; split_ifs <;> norm_num

theorem idle_nonneg (G : WeightedGraph V) (f : V → V → ℝ) (u v : V) : 0 ≤ idle G f u v := by
  unfold idle; split_ifs <;> simp [G.nonneg]

variable {G : WeightedGraph V} {s t : V} {k : ℕ} {f : V → V → ℝ}

theorem UnitFlow.w_eq (hf : UnitFlow G s t k f) (u v : V) :
    G.w u v = idle G f u v + pos f u v + pos f v u := by
  have ha := hf.anti u v
  rcases hf.vals u v with h | h | h
  · have hw := hf.supp u v (by rw [h]; norm_num)
    simp [idle, pos, h, ha, hw]
  · simp [idle, pos, h, ha]
  · have hw := hf.supp u v (by rw [h]; norm_num)
    simp [idle, pos, h, ha, hw]

theorem UnitFlow.f_eq (hf : UnitFlow G s t k f) (u v : V) :
    f u v = pos f u v - pos f v u := by
  have ha := hf.anti u v
  rcases hf.vals u v with h | h | h <;> norm_num [pos, h, ha]

theorem UnitFlow.idle_symm (hf : UnitFlow G s t k f) (u v : V) : idle G f u v = idle G f v u := by
  have ha := hf.anti u v
  unfold idle
  by_cases h : f u v = 0 <;> simp [h, ha, G.symm u v]

/-- Edges leaving `S` without flow. -/
def idleOut (G : WeightedGraph V) (f : V → V → ℝ) (S : Finset V) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ Sᶜ, idle G f u v

/-- Arcs of positive flow leaving `S`. -/
def posOut (f : V → V → ℝ) (S : Finset V) : ℝ := ∑ u ∈ S, ∑ v ∈ Sᶜ, pos f u v

/-- Arcs of positive flow entering `S`. -/
def posIn (f : V → V → ℝ) (S : Finset V) : ℝ := ∑ u ∈ S, ∑ v ∈ Sᶜ, pos f v u

theorem idleOut_nonneg (G : WeightedGraph V) (f : V → V → ℝ) (S : Finset V) :
    0 ≤ idleOut G f S :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => idle_nonneg G f _ _

theorem posIn_nonneg (f : V → V → ℝ) (S : Finset V) : 0 ≤ posIn f S :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => pos_nonneg f _ _

theorem UnitFlow.cut_split (hf : UnitFlow G s t k f) (S : Finset V) :
    G.cut S = idleOut G f S + posOut f S + posIn f S := by
  simp only [cut, idleOut, posOut, posIn, ← sum_add_distrib, hf.w_eq]

theorem UnitFlow.net_split (hf : UnitFlow G s t k f) (S : Finset V) :
    ∑ x ∈ S, netOut f x = posOut f S - posIn f S := by
  rw [sum_netOut_eq hf.anti]
  simp only [posOut, posIn, ← sum_sub_distrib, hf.f_eq]

/-- The net flow out of a set is `k` times its terminal balance. -/
theorem UnitFlow.net_eq (hf : UnitFlow G s t k f) (S : Finset V) :
    ∑ x ∈ S, netOut f x = (if s ∈ S then (k : ℝ) else 0) - (if t ∈ S then (k : ℝ) else 0) := by
  simp only [hf.div, sum_sub_distrib, sum_ite_eq']

/-- **[LS] `u_i + 2 b_i = c_G(S_i) − g`**: the idle edges leaving a source shore and twice the arcs
entering it account for its excess over the flow value. -/
theorem UnitFlow.cut_shore (hf : UnitFlow G s t k f) {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    G.cut S = idleOut G f S + k + 2 * posIn f S := by
  have h1 := hf.cut_split S
  have h2 := hf.net_split S
  rw [hf.net_eq S, ite_eq_left hs, ite_eq_right ht, sub_zero] at h2
  linarith

/-! ## Extracting a path -/

/-- A vertex with nonnegative balance and an entering arc has a leaving arc. -/
theorem UnitFlow.exists_out (hf : UnitFlow G s t k f) {v : V} (hv : 0 ≤ netOut f v)
    (hin : 0 < netOut f v ∨ ∃ u, 0 < f u v) : ∃ w, 0 < f v w := by
  by_contra hno
  push Not at hno
  have hle : netOut f v ≤ 0 := sum_nonpos fun w _ => hno w
  rcases hin with h | ⟨u, hu⟩
  · linarith
  · have hneg : f v u < 0 := by rw [hf.anti u v]; linarith
    have hlt : netOut f v < ∑ _w : V, (0 : ℝ) :=
      sum_lt_sum (fun w _ => hno w) ⟨u, mem_univ _, hneg⟩
    simp at hlt
    linarith

/-- With flow value `0` no arc carries positive flow. -/
theorem UnitFlow.no_pos (hf : UnitFlow G s t 0 f) (u v : V) : ¬0 < f u v := by
  obtain ⟨π, hπ⟩ := hf.order
  intro huv
  set P := univ.filter fun x : V × V => 0 < f x.1 x.2
  have hP : P.Nonempty := ⟨(u, v), by simp [P, huv]⟩
  obtain ⟨⟨a, b⟩, hab, hmax⟩ := exists_max_image P (fun x => π x.2) hP
  have hab' : 0 < f a b := (mem_filter.mp hab).2
  have hdiv : netOut f b = 0 := by rw [hf.div]; simp
  obtain ⟨w, hw⟩ := hf.exists_out (le_of_eq hdiv.symm) (Or.inr ⟨a, hab'⟩)
  have h1 := hmax (b, w) (by simp [P, hw])
  have h2 := hπ b w hw
  exact absurd h1 (not_le.mpr h2)

/-- **A path of positive arcs** from `s` to `t` exists when the value is positive. -/
theorem UnitFlow.exists_path (hf : UnitFlow G s t (k + 1) f) (hst : s ≠ t) :
    ∃ P : List V, ∃ hP : P ≠ [], P.head hP = s ∧ P.getLast hP = t ∧ P.Nodup ∧
      P.IsChain (fun a b => 0 < f a b) := by
  obtain ⟨π, hπ⟩ := hf.order
  have key : ∀ m : ℕ, ∀ v : V, Fintype.card V - (π v : ℕ) = m → (v = s ∨ ∃ u, 0 < f u v) →
      ∃ P : List V, P.head? = some v ∧ P.getLast? = some t ∧
        P.IsChain (fun a b => 0 < f a b) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro v hm hv
      by_cases hvt : v = t
      · exact ⟨[t], by simp [hvt], rfl, List.isChain_singleton _⟩
      · have hnet : 0 ≤ netOut f v ∧ (0 < netOut f v ∨ ∃ u, 0 < f u v) := by
          rw [hf.div]
          rcases hv with rfl | ⟨u, hu⟩
          · simp only [ite_true, ite_eq_right hvt, sub_zero]
            exact ⟨by positivity, Or.inl (by positivity)⟩
          · by_cases hvs : v = s
            · subst hvs
              simp only [ite_true, ite_eq_right hvt, sub_zero]
              exact ⟨by positivity, Or.inl (by positivity)⟩
            · simp only [ite_eq_right hvs, ite_eq_right hvt, sub_self, le_refl, lt_self_iff_false, false_or,
                true_and]
              exact ⟨u, hu⟩
        obtain ⟨w, hw⟩ := hf.exists_out hnet.1 hnet.2
        have hlt := hπ v w hw
        have hwn : (π w : ℕ) < Fintype.card V := (π w).isLt
        have hlt' : (π v : ℕ) < π w := hlt
        obtain ⟨P, hh, hl, hc⟩ := ih (Fintype.card V - π w) (by rw [← hm]; omega) w rfl (Or.inr ⟨v, hw⟩)
        obtain ⟨P', rfl⟩ : ∃ P', P = w :: P' := by
          cases P with
          | nil => simp at hh
          | cons x P' => simp at hh; exact ⟨P', by rw [hh]⟩
        refine ⟨v :: w :: P', rfl, ?_, List.isChain_cons_cons.mpr ⟨hw, hc⟩⟩
        rw [List.getLast?_cons_cons]
        exact hl
  obtain ⟨P, hh, hl, hc⟩ := key _ s rfl (Or.inl rfl)
  have hne : P ≠ [] := by rintro rfl; simp at hh
  refine ⟨P, hne, ?_, ?_, ?_, hc⟩
  · rw [List.head?_eq_some_head hne] at hh
    exact Option.some.inj hh
  · rw [List.getLast?_eq_some_getLast hne] at hl
    exact Option.some.inj hl
  · have hc' : P.IsChain (fun a b => π a < π b) := hc.imp fun a b h => hπ a b h
    have hpw : P.Pairwise (fun a b => π a < π b) :=
      List.isChain_iff_pairwise.mp hc'
    exact hpw.imp fun h heq => by rw [heq] at h; exact lt_irrefl _ h

/-! ## Removing a path -/

/-- On a chain of positive arcs, an arc and its reverse are never both consecutive. -/
theorem UnitFlow.consec_not_both (hf : UnitFlow G s t k f) {P : List V}
    (hc : P.IsChain (fun a b => 0 < f a b)) {u v : V} (h : Consec P u v) : ¬Consec P v u := by
  intro h'
  have h1 := consec_rel hc h
  have h2 := consec_rel hc h'
  rw [hf.anti u v] at h2
  linarith

/-- The flow minus the unit flow along a path. -/
def subPath (f : V → V → ℝ) (P : List V) (u v : V) : ℝ := f u v - pathFlow P u v

theorem UnitFlow.subPath_eq (hf : UnitFlow G s t k f) {P : List V} (hnd : P.Nodup)
    (hc : P.IsChain (fun a b => 0 < f a b)) (u v : V) :
    subPath f P u v = if Consec P u v ∨ Consec P v u then 0 else f u v := by
  unfold subPath
  rw [pathFlow_eq hnd]
  by_cases h1 : Consec P u v
  · have h2 := hf.consec_not_both hc h1
    have hp := consec_rel hc h1
    have h1v : f u v = 1 := by
      rcases hf.vals u v with h | h | h <;> [linarith; linarith; exact h]
    simp [h1, h2, h1v]
  · by_cases h2 : Consec P v u
    · have hp := consec_rel hc h2
      have h2v : f v u = 1 := by
        rcases hf.vals v u with h | h | h <;> [linarith; linarith; exact h]
      have : f u v = -1 := by rw [hf.anti v u, h2v]
      simp [h1, h2, this]
    · simp [h1, h2]

/-- **Removing a path** leaves a unit flow of value `k`. -/
theorem UnitFlow.unitFlow_sub_path (hf : UnitFlow G s t (k + 1) f) {P : List V} (hP : P ≠ [])
    (hs : P.head hP = s) (ht : P.getLast hP = t) (hnd : P.Nodup)
    (hc : P.IsChain (fun a b => 0 < f a b)) : UnitFlow G s t k (subPath f P) := by
  have heq := hf.subPath_eq hnd hc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    simp only [subPath]
    rw [hf.anti u v, pathFlow_isFlow P u v]
    ring
  · intro u v
    rw [heq]
    split_ifs
    · exact Or.inr (Or.inl rfl)
    · exact hf.vals u v
  · intro u v h
    rw [heq] at h
    split_ifs at h with hc'
    · exact absurd rfl h
    · exact hf.supp u v h
  · intro x
    have hsub : netOut (subPath f P) x = netOut f x - netOut (pathFlow P) x := by
      simp only [netOut, subPath, sum_sub_distrib]
    rw [hsub, hf.div, netOut_pathFlow P hP, hs, ht]
    simp only [unitAt]
    push_cast
    split_ifs <;> ring
  · obtain ⟨π, hπ⟩ := hf.order
    refine ⟨π, fun u v h => hπ u v ?_⟩
    rw [heq] at h
    split_ifs at h
    · exact absurd h (lt_irrefl 0)
    · exact h

/-- On a simple path, summing over consecutive pairs is a pair sum. -/
theorem sum_consec : ∀ (P : List V), P.Nodup → ∀ F : V → V → ℝ,
    ∑ u, ∑ v, (if Consec P u v then F u v else 0) = pairSum F P
  | [], _, F => by simp [Consec]
  | [_], _, F => by simp [Consec]
  | x :: y :: rest, hnd, F => by
      have hnd' : (y :: rest).Nodup := (List.nodup_cons.mp hnd).2
      have hx : x ∉ y :: rest := (List.nodup_cons.mp hnd).1
      have hsplit : ∀ u v, (if Consec (x :: y :: rest) u v then F u v else 0) =
          (if u = x ∧ v = y then F u v else 0) + (if Consec (y :: rest) u v then F u v else 0) := by
        intro u v
        have hdef : Consec (x :: y :: rest) u v ↔ (u = x ∧ v = y) ∨ Consec (y :: rest) u v :=
          Iff.rfl
        by_cases h1 : u = x ∧ v = y
        · have h2 : ¬Consec (y :: rest) u v := fun h => hx (by rw [← h1.1]; exact (consec_mem h).1)
          rw [ite_eq_left (hdef.mpr (Or.inl h1)), ite_eq_left h1, ite_eq_right h2, add_zero]
        · by_cases h2 : Consec (y :: rest) u v
          · rw [ite_eq_left (hdef.mpr (Or.inr h2)), ite_eq_right h1, ite_eq_left h2, zero_add]
          · rw [ite_eq_right (fun h => (hdef.mp h).elim h1 h2), ite_eq_right h1, ite_eq_right h2,
              add_zero]
      simp only [hsplit, sum_add_distrib, sum_consec (y :: rest) hnd' F, pairSum_cons_cons]
      congr 1
      rw [Finset.sum_eq_single x (fun u _ hu => by simp [hu]) (by simp)]
      rw [Finset.sum_eq_single y (fun v _ hv => by simp [hv]) (by simp)]
      simp

theorem UnitFlow.pos_split (hf : UnitFlow G s t k f) {P : List V} (hnd : P.Nodup)
    (hc : P.IsChain (fun a b => 0 < f a b)) (u v : V) :
    pos f u v = pos (subPath f P) u v + (if Consec P u v then 1 else 0) := by
  have heq := hf.subPath_eq hnd hc u v
  unfold pos
  rw [heq]
  by_cases h1 : Consec P u v
  · have hp := consec_rel hc h1
    simp [h1, hp]
  · by_cases h2 : Consec P v u
    · have hp := consec_rel hc h2
      have : ¬0 < f u v := by rw [hf.anti v u]; linarith
      simp [h1, h2, this]
    · simp [h1, h2]

/-! ## Excess visits of the flow -/

variable {ι : Type} [DecidableEq ι]

/-- Positive arcs entering label `c`. -/
def inflow (f : V → V → ℝ) (κ : V → Finset ι) (c : Finset ι) : ℝ :=
  ∑ u, ∑ v, if κ u ≠ c ∧ κ v = c then pos f u v else 0

/-- Coordinates switched on along positive arcs. -/
def upflow (f : V → V → ℝ) (κ : V → Finset ι) : ℝ :=
  ∑ u, ∑ v, pos f u v * ((κ v \ κ u).card : ℝ)

theorem upflow_nonneg (f : V → V → ℝ) (κ : V → Finset ι) : 0 ≤ upflow f κ :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (pos_nonneg f _ _) (Nat.cast_nonneg _)

/-- **Excess visits** ([LS] Lemma 4, loop erasure): by induction on the value, one path at a
time. -/
theorem UnitFlow.visit_excess (hst : s ≠ t) (κ : V → Finset ι) (T : Finset (Finset ι)) :
    ∀ {k : ℕ} {f : V → V → ℝ}, UnitFlow G s t k f →
      ∑ c ∈ T, max (inflow f κ c + (if κ s = c then (k : ℝ) else 0) - k) 0 ≤ 2 * upflow f κ := by
  intro k
  induction k with
  | zero =>
    intro f hf
    have hp : ∀ u v, pos f u v = 0 := fun u v => by simp [pos, hf.no_pos u v]
    have hin : ∀ c, inflow f κ c = 0 := fun c => by simp [inflow, hp]
    simp only [hin, Nat.cast_zero, ite_self, add_zero, sub_zero, max_self, sum_const_zero]
    exact mul_nonneg (by norm_num) (upflow_nonneg f κ)
  | succ k ih =>
    intro f hf
    obtain ⟨P, hP, hs, ht, hnd, hc⟩ := hf.exists_path hst
    have hf' := hf.unitFlow_sub_path hP hs ht hnd hc
    set f' := subPath f P
    have hsplit := hf.pos_split hnd hc
    -- The path's contribution, as a walk of labels.
    have hmapne : P.map κ ≠ [] := by simpa using hP
    have hhead : (P.map κ).head hmapne = κ s := by
      rw [List.head_map, hs]
    have hin : ∀ c, inflow f κ c = inflow f' κ c + (entries c (P.map κ) : ℝ) := by
      intro c
      have h1 : inflow f κ c = inflow f' κ c +
          ∑ u, ∑ v, (if Consec P u v then (if κ u ≠ c ∧ κ v = c then (1 : ℝ) else 0) else 0) := by
        simp only [inflow, ← sum_add_distrib]
        refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
        rw [hsplit u v]
        split_ifs <;> ring
      rw [h1, sum_consec P hnd, entries, pairSum_natCast, pairSum_map]
      congr 1
      apply pairSum_congr
      intro a _ b _
      split_ifs <;> simp
    have hup : upflow f κ = upflow f' κ + (up (P.map κ) : ℝ) := by
      have h1 : upflow f κ = upflow f' κ +
          ∑ u, ∑ v, (if Consec P u v then ((κ v \ κ u).card : ℝ) else 0) := by
        simp only [upflow, ← sum_add_distrib]
        refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
        rw [hsplit u v]
        split_ifs <;> ring
      rw [h1, sum_consec P hnd, up, pairSum_natCast, pairSum_map]
    have hwalk := visits_excess_le (P.map κ) hmapne T
    rw [hhead] at hwalk
    have hterm : ∀ c ∈ T,
        max (inflow f κ c + (if κ s = c then ((k + 1 : ℕ) : ℝ) else 0) - ((k + 1 : ℕ) : ℝ)) 0 ≤
          max (inflow f' κ c + (if κ s = c then (k : ℝ) else 0) - k) 0 +
            max ((entries c (P.map κ) : ℝ) + (if κ s = c then 1 else 0) - 1) 0 := by
      intro c _
      have e : inflow f κ c + (if κ s = c then ((k + 1 : ℕ) : ℝ) else 0) - ((k + 1 : ℕ) : ℝ) =
          (inflow f' κ c + (if κ s = c then (k : ℝ) else 0) - k) +
            ((entries c (P.map κ) : ℝ) + (if κ s = c then 1 else 0) - 1) := by
        rw [hin c]
        push_cast
        split_ifs <;> ring
      rw [e]
      calc _ = max (_ + _) ((0 : ℝ) + 0) := by rw [add_zero]
        _ ≤ _ := max_add_add_le_max_add_max
    calc _ ≤ ∑ c ∈ T, (max (inflow f' κ c + (if κ s = c then (k : ℝ) else 0) - k) 0 +
            max ((entries c (P.map κ) : ℝ) + (if κ s = c then 1 else 0) - 1) 0) :=
          sum_le_sum hterm
      _ = ∑ c ∈ T, max (inflow f' κ c + (if κ s = c then (k : ℝ) else 0) - k) 0 +
            ∑ c ∈ T, max ((entries c (P.map κ) : ℝ) + (if κ s = c then 1 else 0) - 1) 0 :=
          sum_add_distrib
      _ ≤ 2 * upflow f' κ + 2 * (up (P.map κ) : ℝ) := add_le_add (ih hf') hwalk
      _ = 2 * upflow f κ := by rw [hup]; ring


/-! ## Blocks of a selection -/

/-- A double sum over the pairs leaving `S`, as a sum over all pairs. -/
theorem sum_shore (S : Finset V) (g : V → V → ℝ) :
    ∑ u ∈ S, ∑ v ∈ Sᶜ, g u v = ∑ u, ∑ v, if u ∈ S ∧ v ∉ S then g u v else 0 := by
  have h1 : ∀ u, ∑ v, (if u ∈ S ∧ v ∉ S then g u v else 0) =
      if u ∈ S then ∑ v ∈ Sᶜ, g u v else 0 := by
    intro u
    by_cases hu : u ∈ S
    · simp only [hu, true_and, ite_true]
      rw [← sum_filter]
      congr 1
      ext v
      simp
    · simp [hu]
  rw [sum_congr rfl fun u _ => h1 u, ← sum_filter]
  congr 1
  ext u
  simp

theorem posIn_blockOf (f : V → V → ℝ) (sel : Finset (Finset V)) (c : Finset (Finset V)) :
    posIn f (blockOf sel c) = inflow f (key sel) c := by
  rw [posIn, sum_shore, inflow, sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp only [mem_blockOf]
  by_cases h1 : key sel u = c <;> by_cases h2 : key sel v = c <;> simp [h1, h2]

/-- One block: `max(c_G(W) − 2k, 0) ≤ idleOut W + 2 max(visits_W − k, 0)`. -/
theorem UnitFlow.block_bound (hf : UnitFlow G s t k f) (sel : Finset (Finset V))
    (c : Finset (Finset V)) :
    max (G.cut (blockOf sel c) - 2 * k) 0 ≤ idleOut G f (blockOf sel c) +
      2 * max (inflow f (key sel) c + (if key sel s = c then (k : ℝ) else 0) - k) 0 := by
  set B := blockOf sel c
  have h1 := hf.cut_split B
  have h2 := hf.net_split B
  rw [hf.net_eq B] at h2
  have hin := posIn_blockOf f sel c
  have hs : s ∈ B ↔ key sel s = c := mem_blockOf
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hi := idleOut_nonneg G f B
  set X := inflow f (key sel) c + (if key sel s = c then (k : ℝ) else 0) - k
  have hite : (if key sel s = c then (k : ℝ) else 0) = if s ∈ B then (k : ℝ) else 0 := by
    by_cases h : key sel s = c
    · rw [ite_eq_left h, ite_eq_left (hs.mpr h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hs.mp h'))]
  have hX : G.cut B - 2 * k ≤ idleOut G f B + 2 * X := by
    simp only [X, hite, ← hin]
    by_cases hsB : s ∈ B <;> by_cases htB : t ∈ B <;>
      simp only [hsB, htB, ite_true, ite_false] at h2 ⊢ <;> linarith
  apply max_le
  · calc G.cut B - 2 * k ≤ idleOut G f B + 2 * X := hX
      _ ≤ idleOut G f B + 2 * max X 0 := by gcongr; exact le_max_left _ _
  · have := le_max_right X 0
    linarith

/-- Separated pairs are counted by the shores that separate them. -/
theorem idle_key_le (sel : Finset (Finset V)) (u v : V) :
    (if key sel u ≠ key sel v then idle G f u v else 0) ≤
      ∑ S ∈ sel, ((if u ∈ S ∧ v ∉ S then idle G f u v else 0) +
        (if v ∈ S ∧ u ∉ S then idle G f u v else 0)) := by
  have hnn : ∀ S ∈ sel, 0 ≤ (if u ∈ S ∧ v ∉ S then idle G f u v else 0) +
      (if v ∈ S ∧ u ∉ S then idle G f u v else 0) := fun S _ => by
    have := idle_nonneg G f u v
    split_ifs <;> linarith
  by_cases h : key sel u = key sel v
  · rw [ite_eq_right (not_not.mpr h)]
    exact sum_nonneg hnn
  · rw [ite_eq_left h]
    obtain ⟨S, hS⟩ : ∃ S, ¬(S ∈ key sel u ↔ S ∈ key sel v) := by
      by_contra hc
      push Not at hc
      exact h (Finset.ext hc)
    simp only [mem_key] at hS
    have hSsel : S ∈ sel := by tauto
    refine le_trans ?_ (single_le_sum hnn hSsel)
    have := idle_nonneg G f u v
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp_all

/-- The idle edges leaving the blocks: at most twice those leaving the selected shores. -/
theorem UnitFlow.sum_idleOut_blocks_le (hf : UnitFlow G s t k f) (sel : Finset (Finset V)) :
    ∑ c : Finset (Finset V), idleOut G f (blockOf sel c) ≤ 2 * ∑ S ∈ sel, idleOut G f S := by
  have hblocks : ∑ c : Finset (Finset V), idleOut G f (blockOf sel c) =
      ∑ u, ∑ v, if key sel u ≠ key sel v then idle G f u v else 0 := by
    simp only [idleOut, sum_shore, mem_blockOf]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    have : ∀ c, (if key sel u = c ∧ ¬key sel v = c then idle G f u v else 0) =
        if key sel u = c then (if key sel u ≠ key sel v then idle G f u v else 0) else 0 := by
      intro c
      by_cases h : key sel u = c
      · subst h
        by_cases h' : key sel v = key sel u
        · simp [h']
        · simp [h', Ne.symm h']
      · simp [h]
    rw [sum_congr rfl fun c _ => this c, sum_ite_eq]
    by_cases h : key sel u = key sel v
    · simp [h]
    · simp [h]
  have hshores : ∀ S ∈ sel, ∑ u, ∑ v, ((if u ∈ S ∧ v ∉ S then idle G f u v else 0) +
      (if v ∈ S ∧ u ∉ S then idle G f u v else 0)) = 2 * idleOut G f S := by
    intro S _
    simp only [sum_add_distrib, idleOut, sum_shore]
    have hsw : ∑ u, ∑ v, (if v ∈ S ∧ u ∉ S then idle G f u v else 0) =
        ∑ u, ∑ v, (if u ∈ S ∧ v ∉ S then idle G f u v else 0) := by
      rw [sum_comm]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      rw [hf.idle_symm]
    rw [hsw]
    ring
  rw [hblocks, mul_sum, ← sum_congr rfl hshores]
  calc ∑ u, ∑ v, (if key sel u ≠ key sel v then idle G f u v else 0)
      ≤ ∑ u, ∑ v, ∑ S ∈ sel, ((if u ∈ S ∧ v ∉ S then idle G f u v else 0) +
          (if v ∈ S ∧ u ∉ S then idle G f u v else 0)) :=
        sum_le_sum fun u _ => sum_le_sum fun v _ => idle_key_le (G := G) (f := f) sel u v
    _ = _ := by
        symm
        rw [sum_comm]
        exact sum_congr rfl fun u _ => sum_comm

/-- The coordinates switched on along positive arcs are the arcs entering the selected shores. -/
theorem upflow_key (f : V → V → ℝ) (sel : Finset (Finset V)) :
    upflow f (key sel) = ∑ S ∈ sel, posIn f S := by
  have hcard : ∀ u v, ((key sel v \ key sel u).card : ℝ) =
      ∑ S ∈ sel, if v ∈ S ∧ u ∉ S then (1 : ℝ) else 0 := by
    intro u v
    have : key sel v \ key sel u = sel.filter fun S => v ∈ S ∧ u ∉ S := by
      ext S
      simp only [mem_sdiff, mem_key, mem_filter]
      tauto
    rw [this, card_filter, Nat.cast_sum]
    exact sum_congr rfl fun S _ => by split_ifs <;> simp
  simp only [upflow, hcard, mul_sum]
  rw [sum_comm]
  rw [sum_congr rfl fun u _ => sum_comm]
  rw [← sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [posIn, sum_shore]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  split_ifs <;> simp_all

/-- **[LS] Lemma 4, the block bound**: `∑_W max(c_G(W) − 2k, 0) ≤ 2 ∑_{S ∈ sel} (c_G(S) − k)` for
every selection of source shores. -/
theorem UnitFlow.block_excess (hf : UnitFlow G s t k f) (hst : s ≠ t) (sel : Finset (Finset V))
    (hsel : ∀ S ∈ sel, s ∈ S ∧ t ∉ S) :
    ∑ c : Finset (Finset V), max (G.cut (blockOf sel c) - 2 * k) 0 ≤
      2 * ∑ S ∈ sel, (G.cut S - k) := by
  have hvis := UnitFlow.visit_excess hst (key sel) univ hf
  have hidle := hf.sum_idleOut_blocks_le sel
  have hcut : ∀ S ∈ sel, G.cut S - k = idleOut G f S + 2 * posIn f S := fun S hS => by
    rw [hf.cut_shore (hsel S hS).1 (hsel S hS).2]
    ring
  calc ∑ c : Finset (Finset V), max (G.cut (blockOf sel c) - 2 * k) 0
      ≤ ∑ c : Finset (Finset V), (idleOut G f (blockOf sel c) +
          2 * max (inflow f (key sel) c + (if key sel s = c then (k : ℝ) else 0) - k) 0) :=
        sum_le_sum fun c _ => hf.block_bound sel c
    _ = ∑ c : Finset (Finset V), idleOut G f (blockOf sel c) +
          2 * ∑ c : Finset (Finset V),
            max (inflow f (key sel) c + (if key sel s = c then (k : ℝ) else 0) - k) 0 := by
        rw [sum_add_distrib, mul_sum]
    _ ≤ 2 * ∑ S ∈ sel, idleOut G f S + 2 * (2 * upflow f (key sel)) := by gcongr
    _ = 2 * ∑ S ∈ sel, (G.cut S - k) := by
        rw [upflow_key, sum_congr rfl hcut, sum_add_distrib, ← mul_sum]
        ring

/-! ## The edges with and without flow -/

/-- The edges carrying flow. -/
def flowEdges (f : V → V → ℝ) : Finset (Sym2 V) :=
  (pairs V).filter (Sym2.lift ⟨fun u v => f u v ≠ 0 ∨ f v u ≠ 0, fun _ _ => propext or_comm⟩)

/-- The edges of `G` without flow. -/
def idleEdges (G : WeightedGraph V) (f : V → V → ℝ) : Finset (Sym2 V) :=
  (edgesOf G).filter (Sym2.lift ⟨fun u v => f u v = 0 ∧ f v u = 0, fun _ _ => propext and_comm⟩)

theorem mk_mem_flowEdges {u v : V} :
    s(u, v) ∈ flowEdges f ↔ u ≠ v ∧ (f u v ≠ 0 ∨ f v u ≠ 0) := by
  simp [flowEdges, mk_mem_pairs]

theorem mk_mem_idleEdges {u v : V} :
    s(u, v) ∈ idleEdges G f ↔ (u ≠ v ∧ G.w u v = 1) ∧ (f u v = 0 ∧ f v u = 0) := by
  simp only [idleEdges, mem_filter, mk_mem_edgesOf, Sym2.lift_mk]

theorem edgesOf_subset_flow_idle : edgesOf G ⊆ flowEdges f ∪ idleEdges G f := by
  intro e he
  induction e using Sym2.ind with
  | h u v =>
    rw [mem_union, mk_mem_flowEdges, mk_mem_idleEdges]
    have h := mk_mem_edgesOf.mp he
    by_cases h1 : f u v = 0 <;> by_cases h2 : f v u = 0 <;> simp_all

theorem UnitFlow.flowEdges_subset (hf : UnitFlow G s t k f) : flowEdges f ⊆ edgesOf G := by
  intro e he
  induction e using Sym2.ind with
  | h u v =>
    obtain ⟨huv, h⟩ := mk_mem_flowEdges.mp he
    refine mk_mem_edgesOf.mpr ⟨huv, ?_⟩
    rcases h with h | h
    · exact hf.supp u v h
    · rw [G.symm]; exact hf.supp v u h

/-- A sum over the flow edges is a sum over the arcs of positive flow. -/
theorem UnitFlow.sum_flowEdges (hf : UnitFlow G s t k f) (F : Sym2 V → ℝ) :
    ∑ e ∈ flowEdges f, F e = ∑ u, ∑ v, pos f u v * F s(u, v) := by
  set P := univ.filter fun x : V × V => 0 < f x.1 x.2
  have himg : flowEdges f = P.image fun x => s(x.1, x.2) := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      rw [mk_mem_flowEdges, mem_image]
      constructor
      · rintro ⟨hab, h⟩
        have ha := hf.anti a b
        rcases hf.vals a b with h1 | h1 | h1
        · refine ⟨(b, a), by simp [P, ha, h1], Sym2.eq_swap⟩
        · simp [h1, ha] at h
        · exact ⟨(a, b), by simp [P, h1], rfl⟩
      · rintro ⟨⟨x, y⟩, hxy, he⟩
        have hpos : 0 < f x y := (mem_filter.mp hxy).2
        have hne : x ≠ y := fun h => by rw [h, hf.anti.self] at hpos; exact lt_irrefl _ hpos
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hne, Or.inl hpos.ne'⟩
        · exact ⟨hne.symm, Or.inr hpos.ne'⟩
  have hinj : Set.InjOn (fun x : V × V => s(x.1, x.2)) P := by
    rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd he
    have h1 : 0 < f a b := (mem_filter.mp hab).2
    have h2 : 0 < f c d := (mem_filter.mp hcd).2
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rw [hf.anti] at h2; linarith
  rw [himg, sum_image hinj, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp only [pos]
  split_ifs <;> simp

/-- The length of a forward arc counts the prefixes it leaves. -/
theorem gap_eq_sum {n : ℕ} (i j : Fin n) (h : i < j) :
    (gap i j : ℝ) = ∑ l : Fin n, if i ≤ l ∧ l < j then (1 : ℝ) else 0 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hf : (univ.filter fun l : Fin n => i ≤ l ∧ l < j) = Ico i j := by
    ext l
    simp
  rw [hf, Fin.card_Ico]
  unfold gap
  have : (i : ℕ) < j := h
  rw [Nat.sub_eq_zero_of_le this.le, zero_add]

/-- **The order family** ([LS] p. 4): in a topological order of the flow every prefix is left by
at most `k` arcs, so the flow edges have total length at most `n k ≤ n²`. -/
theorem UnitFlow.flowEdges_mem_orderFamily (hf : UnitFlow G s t k f)
    (hk : k ≤ Fintype.card V) : flowEdges f ∈ orderFamily V (Fintype.card V ^ 2) := by
  refine mem_orderFamily.mpr ⟨filter_subset _ _, ?_⟩
  obtain ⟨π, hπ⟩ := hf.order
  refine ⟨π, ?_⟩
  have hlen : ((∑ e ∈ flowEdges f, len π e : ℕ) : ℝ) =
      ∑ l : Fin (Fintype.card V), posOut f (univ.filter fun x => π x ≤ l) := by
    rw [Nat.cast_sum, hf.sum_flowEdges]
    have hterm : ∀ u v, pos f u v * ((len π s(u, v) : ℕ) : ℝ) =
        ∑ l : Fin (Fintype.card V), if π u ≤ l ∧ ¬π v ≤ l then pos f u v else 0 := by
      intro u v
      by_cases hp : 0 < f u v
      · have hlt := hπ u v hp
        simp only [pos, hp, ite_true, one_mul, len_mk]
        rw [gap_eq_sum _ _ hlt]
        refine sum_congr rfl fun l _ => ?_
        simp only [not_le]
      · simp [pos, hp]
    have hR : ∀ l : Fin (Fintype.card V), posOut f (univ.filter fun x => π x ≤ l) =
        ∑ u, ∑ v, if π u ≤ l ∧ ¬π v ≤ l then pos f u v else 0 := by
      intro l
      rw [posOut, sum_shore]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      simp
    simp only [hterm, hR]
    symm
    rw [Finset.sum_comm]
    exact sum_congr rfl fun u _ => Finset.sum_comm
  have hprefix : ∀ l : Fin (Fintype.card V), posOut f (univ.filter fun x => π x ≤ l) ≤ k := by
    intro l
    set Pre := univ.filter fun x => π x ≤ l
    have hin : posIn f Pre = 0 := by
      apply sum_eq_zero
      intro u hu
      apply sum_eq_zero
      intro v hv
      simp only [Pre, mem_filter, mem_univ, true_and, mem_compl] at hu hv
      simp only [pos]
      split_ifs with hp
      · have := hπ v u hp
        exact absurd (lt_of_lt_of_le this hu) (not_lt.mpr (not_le.mp hv).le)
      · rfl
    have h2 := hf.net_split Pre
    rw [hf.net_eq Pre, hin, sub_zero] at h2
    rw [← h2]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    split_ifs <;> linarith
  have hsum : ((∑ e ∈ flowEdges f, len π e : ℕ) : ℝ) ≤ ((Fintype.card V ^ 2 : ℕ) : ℝ) := by
    rw [hlen]
    calc ∑ l : Fin (Fintype.card V), posOut f (univ.filter fun x => π x ≤ l)
        ≤ ∑ _l : Fin (Fintype.card V), (k : ℝ) := sum_le_sum fun l _ => hprefix l
      _ = Fintype.card V * k := by simp
      _ ≤ ((Fintype.card V ^ 2 : ℕ) : ℝ) := by
          push_cast
          have : (k : ℝ) ≤ Fintype.card V := by exact_mod_cast hk
          nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  exact_mod_cast hsum

/-- **Idle interblock edges** ([LS] Lemma 4, first claim): the edges without flow between different
blocks number at most the idle edges leaving the selected shores. -/
theorem UnitFlow.card_idle_cross_le (hf : UnitFlow G s t k f) (hG : AllPairsAudit.Unweighted G)
    (sel : Finset (Finset V)) :
    ((idleEdges G f ∩ crossPairs (key sel)).card : ℝ) ≤ ∑ S ∈ sel, idleOut G f S := by
  set T : Finset V → Finset (V × V) := fun S =>
    (S ×ˢ Sᶜ).filter fun x => G.w x.1 x.2 = 1 ∧ f x.1 x.2 = 0
  have hsub : idleEdges G f ∩ crossPairs (key sel) ⊆
      sel.biUnion fun S => (T S).image fun x => s(x.1, x.2) := by
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      obtain ⟨hidle, hcross⟩ := mem_inter.mp he
      obtain ⟨⟨hab, hw⟩, hf0, -⟩ := mk_mem_idleEdges.mp hidle
      obtain ⟨-, hk⟩ := mk_mem_crossPairs.mp hcross
      obtain ⟨S, hS⟩ : ∃ S, ¬(S ∈ key sel a ↔ S ∈ key sel b) := by
        by_contra hc
        push Not at hc
        exact hk (Finset.ext hc)
      simp only [mem_key] at hS
      have hSsel : S ∈ sel := by tauto
      refine mem_biUnion.mpr ⟨S, hSsel, mem_image.mpr ?_⟩
      by_cases ha : a ∈ S
      · have hb : b ∉ S := by tauto
        exact ⟨(a, b), by simp [T, ha, hb, hw, hf0], rfl⟩
      · have hb : b ∈ S := by tauto
        have hw' : G.w b a = 1 := by rw [G.symm]; exact hw
        have hf0' : f b a = 0 := by rw [hf.anti, hf0, neg_zero]
        exact ⟨(b, a), by simp [T, ha, hb, hw', hf0'], Sym2.eq_swap⟩
  have hT : ∀ S ∈ sel, ((T S).card : ℝ) = idleOut G f S := by
    intro S _
    rw [card_filter, Nat.cast_sum, sum_product, idleOut]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    simp only [idle]
    rcases hG u v with h | h <;>
      by_cases hz : f u v = 0 <;> simp [h, hz]
  calc ((idleEdges G f ∩ crossPairs (key sel)).card : ℝ)
      ≤ ((sel.biUnion fun S => (T S).image fun x => s(x.1, x.2)).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ S ∈ sel, (((T S).image fun x => s(x.1, x.2)).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ S ∈ sel, ((T S).card : ℝ) := by
        gcongr with S _
        exact_mod_cast card_image_le
    _ = ∑ S ∈ sel, idleOut G f S := sum_congr rfl hT

end

end CutQueryComplexity.AllPairsSaving
