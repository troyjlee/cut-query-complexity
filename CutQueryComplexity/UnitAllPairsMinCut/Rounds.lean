import CutQueryComplexity.UnitAllPairsMinCut.RoundData
import CutQueryComplexity.UnitAllPairsMinCut.Params

/-! # Routing rounds and the level schedule (plan milestones 3–5)

`roundProg p j`: the queries of `routeDataProg` on the layout of `p` at level `j` (public
enumeration `ordIdx`, singleton vertices of `p`, group size `b`, rank step `s`), the explicit
routed graph, and the friendly pass of quality `1 + 2s`.

The round invariant `RInv G p j` (proof only): `PreservesFriendly G p`, at most `B` nonsingleton
labels, and ordered boundary at most `2 K 2^j` (at most `K 2^j` interblock edges).
`round_spec`: for `80 < j ≤ j₀`, one round keeps the invariant at level `⌊3j/4⌋` and costs at
most `roundCap N j = 2²² K h_j + 3 N h L (L + 1)` queries on the honest run, `h = quartRoot N`,
`L = ⌈log₂ 2N⌉`. `roundsProg` runs the public schedule; `rounds_spec` sums the caps
(`schedCost`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CutQueryComplexity.UnitAllPairsMinCut

open WeightedGraph Finset AllPairsAudit AllPairs UnitGlobalMinCut Search
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The public enumeration index. -/
def ordIdx (V : Type) [Fintype V] (v : V) : ℕ := (Fintype.equivFin V v : ℕ)

theorem ordIdx_injective : Function.Injective (ordIdx V) := by
  intro u v h
  exact (Fintype.equivFin V).injective (Fin.ext h)

theorem ordIdx_lt (v : V) : ordIdx V v < Fintype.card V := (Fintype.equivFin V v).isLt

/-- The layout of a round. -/
def layout (p : V → V) (j : ℕ) : Layout V :=
  ⟨ordIdx V, (pinned p)ᶜ, groupSize (Fintype.card V) j⟩

/-- **One round**: queries, routed graph, friendly pass. -/
def roundProg (p : V → V) (j : ℕ) : Prog (Finset V) ℝ (V → V) :=
  (routeDataProg p (layout p j) (rankStep j)).toProg.bind fun D =>
    (friendlyPass p (routedH p (layout p j) (rankStep j) D) (1 + 2 * rankStep j)).toProg

/-- The round invariant. -/
def RInv (G : WeightedGraph V) (p : V → V) (j : ℕ) : Prop :=
  PreservesFriendly G p ∧ (pinnedLabels p).card ≤ sqB (Fintype.card V) ∧
    (∑ b, G.cut (fiber p b)) ≤ 2 * (KK (Fintype.card V) : ℝ) * 2 ^ j

/-- The per-round cap. -/
def roundCap (N j : ℕ) : ℕ :=
  2 ^ 22 * KK N * hj j + 3 * N * quartRoot N * Nat.clog 2 (2 * N) * (Nat.clog 2 (2 * N) + 1)

/-- Oriented cross-group single edges are at most half the boundary. -/
theorem two_mul_cross_le {G : WeightedGraph V} (hG : Unweighted G) {p : V → V} {Λ : Layout V}
    (hsingle : Λ.single = (pinned p)ᶜ) (hb : 0 < Λ.b) :
    2 * ((∑ v ∈ Λ.single, ∑ g ∈ range (Λ.grp v), pref G Λ v g Λ.b : ℕ) : ℝ) ≤
      ∑ b, G.cut (fiber p b) := by
  have hrow : ∀ v ∈ Λ.single, ((∑ g ∈ range (Λ.grp v), pref G Λ v g Λ.b : ℕ) : ℝ) =
      ∑ u, crossD G Λ v u := by
    intro v hv
    have hU : ∑ g ∈ range (Λ.grp v), pref G Λ v g Λ.b =
        ((range (Λ.grp v)).biUnion fun g => Λ.cell g 0 Λ.b ∩ adj G v).card := by
      rw [card_biUnion]
      · rfl
      · intro g _ g' _ hne
        apply disjoint_left.mpr
        intro x hx hx'
        simp only [mem_inter, Layout.mem_cell] at hx hx'
        exact hne (hx.1.2.1.symm.trans hx'.1.2.1)
    rw [hU, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    rw [← sum_subset (subset_univ _)]
    · apply sum_congr rfl; intro u hu
      obtain ⟨g, hg, hug⟩ := mem_biUnion.mp hu
      simp only [mem_inter, Layout.mem_cell, mem_adj] at hug
      have hw1 : G.w v u = 1 := (hG v u).resolve_left hug.2.ne'
      have hc : v ∈ Λ.single ∧ u ∈ Λ.single ∧ Λ.grp u < Λ.grp v :=
        ⟨hv, hug.1.1, by rw [hug.1.2.1]; exact mem_range.mp hg⟩
      simp only [crossD, ite_true_of hc, hw1]
    · intro u _ hu
      unfold crossD
      by_cases hc : v ∈ Λ.single ∧ u ∈ Λ.single ∧ Λ.grp u < Λ.grp v
      · rw [ite_true_of hc]
        rcases hG v u with h0 | h1
        · exact h0
        · exfalso; apply hu
          refine mem_biUnion.mpr ⟨Λ.grp u, mem_range.mpr hc.2.2, ?_⟩
          exact mem_inter.mpr ⟨Layout.mem_cell.mpr ⟨hc.2.1, rfl, Nat.zero_le _, Λ.pos_lt hb u⟩,
            mem_adj.mpr (by rw [h1]; exact one_pos)⟩
      · rw [ite_false_of hc]
  rw [Nat.cast_sum, sum_congr rfl hrow]
  have hzero : ∑ v ∈ Λ.singleᶜ, ∑ u, crossD G Λ v u = 0 :=
    sum_eq_zero fun v hv => sum_eq_zero fun u _ => by simp [crossD, mem_compl.mp hv]
  have hall : ∑ v ∈ Λ.single, ∑ u, crossD G Λ v u = ∑ v, ∑ u, crossD G Λ v u := by
    rw [← sum_add_sum_compl Λ.single, hzero, _root_.add_zero]
  rw [hall, ← boundary_degree_sum]
  unfold incident
  have hsym : ∑ v, ∑ u, crossD G Λ v u = ∑ v, ∑ u, crossD G Λ u v := Finset.sum_comm
  have : 2 * ∑ v, ∑ u, crossD G Λ v u = ∑ v, ∑ u, (crossD G Λ v u + crossD G Λ u v) := by
    rw [two_mul]; nth_rewrite 2 [hsym]; simp only [sum_add_distrib]
  rw [this]
  apply sum_le_sum; intro v _
  rw [← sum_add_sum_compl (fiber p (p v)) (fun u => crossD G Λ v u + crossD G Λ u v)]
  have h1 : ∑ u ∈ fiber p (p v), (crossD G Λ v u + crossD G Λ u v) = 0 := by
    apply sum_eq_zero; intro u hu
    have hpu := (mem_fiber p (p v) u).mp hu
    by_cases huv : u = v
    · subst huv; simp [crossD]
    · have : ¬ (v ∈ Λ.single ∧ u ∈ Λ.single) := by
        rintro ⟨hv, -⟩
        rw [hsingle, mem_compl] at hv
        exact hv (by simp only [pinned, mem_filter, mem_univ, true_and]; exact ⟨u, huv, hpu⟩)
      simp only [crossD]
      rw [ite_false_of (by tauto), ite_false_of (by tauto), _root_.add_zero]
  rw [h1, _root_.zero_add]
  apply sum_le_sum; intro u _
  unfold crossD
  by_cases hx : v ∈ Λ.single ∧ u ∈ Λ.single
  · rcases lt_trichotomy (Λ.grp u) (Λ.grp v) with h | h | h
    · rw [ite_true_of ⟨hx.1, hx.2, h⟩, ite_false_of (by omega), _root_.add_zero]
    · rw [ite_false_of (by omega), ite_false_of (by omega), _root_.add_zero]; exact G.nonneg _ _
    · rw [ite_false_of (by omega), ite_true_of ⟨hx.2, hx.1, h⟩, _root_.zero_add, G.symm]
  · rw [ite_false_of (by tauto), ite_false_of (by tauto), _root_.add_zero]; exact G.nonneg _ _

/-- The count-dependent search work is at most `10 K h_j`. -/
theorem searchWork_le {G : WeightedGraph V} (hG : Unweighted G) {p : V → V} {j : ℕ}
    (hN : 1 ≤ Fintype.card V) (hj0 : j ≤ level0 (Fintype.card V))
    (hbd : (∑ b, G.cut (fiber p b)) ≤ 2 * (KK (Fintype.card V) : ℝ) * 2 ^ j) :
    searchWork (layout p j) (rankStep j) (fun v g => pref G (layout p j) v g (layout p j).b) ≤
      10 * KK (Fintype.card V) * hj j := by
  set N := Fintype.card V
  set Λ := layout p j
  set s := rankStep j
  set cnt := fun v g => pref G Λ v g Λ.b
  obtain ⟨hb1, hbN, _, hNb⟩ := groupSize_facts hN hj0
  have hb : 0 < Λ.b := hb1
  set Mo := ∑ v ∈ Λ.single, ∑ g ∈ range (Λ.grp v), cnt v g
  have hMo : Mo ≤ KK N * 2 ^ j := by
    have h := two_mul_cross_le hG (p := p) (Λ := Λ) rfl hb
    have : (2 * Mo : ℝ) ≤ 2 * (KK N * 2 ^ j : ℕ) := by push_cast; linarith
    exact_mod_cast (by linarith : (Mo : ℝ) ≤ (KK N * 2 ^ j : ℕ))
  have hs := one_le_rankStep j
  have hh := one_le_hj j
  -- requests
  have hreq : ∀ v ∈ Λ.single, (rowReqs Λ s cnt v).card ≤
      (∑ g ∈ range (Λ.grp v), cnt v g) / s + Λ.grp v := by
    intro v _
    calc (rowReqs Λ s cnt v).card ≤ ∑ g ∈ range (Λ.grp v), ((rankSet s (cnt v g)).image
          (Prod.mk g)).card := card_biUnion_le
      _ ≤ ∑ g ∈ range (Λ.grp v), (cnt v g / s + 1) :=
          sum_le_sum fun g _ => card_image_le.trans (card_rankSet_le _ _ hs)
      _ = ∑ g ∈ range (Λ.grp v), cnt v g / s + Λ.grp v := by
          rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one]
      _ ≤ (∑ g ∈ range (Λ.grp v), cnt v g) / s + Λ.grp v := by
          apply Nat.add_le_add_right
          apply (Nat.le_div_iff_mul_le (by omega)).mpr
          rw [sum_mul]
          exact sum_le_sum fun g _ => Nat.div_mul_le_self _ _
  have hdivsum : ∀ f : V → ℕ, ∑ v ∈ Λ.single, f v / s ≤ (∑ v ∈ Λ.single, f v) / s := by
    intro f
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [sum_mul]
    exact sum_le_sum fun v _ => Nat.div_mul_le_self _ _
  have hgrp : ∑ v ∈ Λ.single, Λ.grp v ≤ N * (N / Λ.b) := by
    calc ∑ v ∈ Λ.single, Λ.grp v ≤ ∑ v ∈ Λ.single, N / Λ.b :=
          sum_le_sum fun v _ => Nat.div_le_div_right (ordIdx_lt v).le
      _ = Λ.single.card * (N / Λ.b) := by rw [sum_const, smul_eq_mul]
      _ ≤ N * (N / Λ.b) := Nat.mul_le_mul_right _ (card_le_univ _)
  have hR : ∑ v ∈ Λ.single, (rowReqs Λ s cnt v).card ≤ Mo / s + N * (N / Λ.b) := by
    calc _ ≤ ∑ v ∈ Λ.single, ((∑ g ∈ range (Λ.grp v), cnt v g) / s + Λ.grp v) :=
          sum_le_sum hreq
      _ = ∑ v ∈ Λ.single, (∑ g ∈ range (Λ.grp v), cnt v g) / s + ∑ v ∈ Λ.single, Λ.grp v :=
          sum_add_distrib
      _ ≤ Mo / s + N * (N / Λ.b) := Nat.add_le_add (hdivsum _) hgrp
  have hW : searchWork Λ s cnt ≤ (Mo / s + N * (N / Λ.b)) * (Nat.log 2 s + 3) + Mo / s := by
    unfold searchWork
    rw [sum_add_distrib, ← sum_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hR) (hdivsum _)
  -- parameter arithmetic
  have hA : Mo / s ≤ KK N / hj j := by
    calc Mo / s ≤ (KK N * 2 ^ j) / s := Nat.div_le_div_right hMo
      _ = KK N / hj j := by
          unfold s rankStep
          rw [mul_comm (KK N) (2 ^ j)]
          exact Nat.mul_div_mul_left _ _ (by positivity)
  have hAh : KK N / hj j * hj j ≤ KK N := Nat.div_mul_le_self _ _
  have hlog : Nat.log 2 s ≤ j + hj j := log_rankStep_le j
  have hsq := succ_le_hj_sq j
  have hBb : N * (N / Λ.b) * hj j ≤ KK N := hNb
  set A := KK N / hj j
  set Bn := N * (N / Λ.b)
  have hfinal : (A + Bn) * (j + hj j + 3) + A ≤ 10 * KK N * hj j := by
    have e1 : (A + Bn) * (j + 1) ≤ (A + Bn) * hj j ^ 2 := Nat.mul_le_mul_left _ hsq
    have e2 : (A + Bn) * hj j ≤ 2 * KK N := by nlinarith
    have e3 : A ≤ KK N := by nlinarith
    have e4 : Bn ≤ KK N := by nlinarith
    nlinarith
  calc searchWork Λ s cnt ≤ (Mo / s + Bn) * (Nat.log 2 s + 3) + Mo / s := hW
    _ ≤ (A + Bn) * (j + hj j + 3) + A := by
        apply Nat.add_le_add _ hA
        exact Nat.mul_le_mul (Nat.add_le_add_right hA _) (by omega)
    _ ≤ _ := hfinal

/-- **One round.** -/
theorem round_spec {G : WeightedGraph V} (hG : Unweighted G) {p : V → V} {j : ℕ}
    (hN : 2 ≤ Fintype.card V) (hI : RInv G p j) (hj80 : 80 < j)
    (hj0 : j ≤ level0 (Fintype.card V)) :
    RInv G ((roundProg p j).eval G.cut) (nextLevel j) ∧
      (roundProg p j).cost G.cut ≤ roundCap (Fintype.card V) j := by
  set N := Fintype.card V
  set Λ := layout p j
  set s := rankStep j
  set D := (routeDataProg p Λ s).eval G.cut
  set H := routedH p Λ s D
  obtain ⟨hb1, hbN, hbB, hNb⟩ := groupSize_facts (by omega : 1 ≤ N) hj0
  have hb : 0 < Λ.b := hb1
  have hs := one_le_rankStep j
  obtain ⟨hpin, hgrp, hcnt, hR, hmid⟩ := routeData_honest hG (p := p) (Λ := Λ) (s := s) hb
  have hq : Quality G p H ((1 + 2 * s : ℕ) : ℝ) :=
    routedH_quality hG hs hb ordIdx_injective rfl hpin hgrp hR hmid
  have ha : 1 ≤ 1 + 2 * s := by omega
  obtain ⟨hp', hbd', hk'⟩ := friendlyPass_spec hG ha hI.1 hq
  have heval : (roundProg p j).eval G.cut = (friendlyPass p H (1 + 2 * s)).eval G.cut := by
    simp only [roundProg, Prog.eval_bind, Comp.eval_toProg]; rfl
  refine ⟨?_, ?_⟩
  · rw [heval]
    refine ⟨hp', card_pinnedLabels_le_B ha hk', ?_⟩
    have hstep := boundary_step (N := N) (by omega) hj80
    have hstepR : (218 * N * passT N (1 + 2 * s) : ℝ) ≤ 2 * (KK N : ℝ) * 2 ^ nextLevel j := by
      exact_mod_cast hstep
    exact hbd'.trans hstepR
  · simp only [roundProg, Prog.cost_bind, Comp.cost_toProg]
    have hD : searchDepthB Λ ≤ Nat.clog 2 (2 * Fintype.card V) :=
      (Nat.clog_mono_right 2 hbN).trans (Nat.clog_mono_right 2 (by omega))
    have hdata := routeData_cost hG (p := p) hs hb ordIdx_injective ordIdx_lt (by omega) hD
    have hW := searchWork_le hG (p := p) (by omega) hj0 hI.2.2
    have hk : (pinnedLabels p).card ≤ sqB (Fintype.card V) := hI.2.1
    have hLmax : bandMax V + 1 ≤ Nat.clog 2 (2 * Fintype.card V) + 1 := by
      have h1 := Nat.log_le_clog 2 (2 * Fintype.card V)
      have h2 := Nat.log_mono_right (b := 2) (show Fintype.card V ≤ 2 * Fintype.card V by omega)
      unfold bandMax
      omega
    have hKpos : 1 ≤ KK (Fintype.card V) := by
      unfold KK; have := one_le_sqB (Fintype.card V); nlinarith
    have hhj := one_le_hj j
    have e1 : (pinnedLabels p).card * Fintype.card V ≤ KK (Fintype.card V) := by
      unfold KK; rw [mul_comm]; exact Nat.mul_le_mul_left _ hk
    have e2 : Fintype.card V * Λ.b ≤ KK (Fintype.card V) * hj j := by
      unfold KK
      calc Fintype.card V * Λ.b ≤ Fintype.card V * (sqB (Fintype.card V) * hj j) :=
            Nat.mul_le_mul_left _ hbB
        _ = Fintype.card V * sqB (Fintype.card V) * hj j := by ring
    have e3 : Fintype.card V * (Fintype.card V / Λ.b) ≤ KK (Fintype.card V) :=
      le_trans (Nat.le_mul_of_pos_right _ hhj) hNb
    have e4 : searchDepthB Λ * (3 * Fintype.card V * quartRoot (Fintype.card V) *
        (bandMax V + 1)) ≤ 3 * Fintype.card V * quartRoot (Fintype.card V) *
          Nat.clog 2 (2 * Fintype.card V) * (Nat.clog 2 (2 * Fintype.card V) + 1) := by
      calc _ ≤ Nat.clog 2 (2 * Fintype.card V) * (3 * Fintype.card V *
            quartRoot (Fintype.card V) * (Nat.clog 2 (2 * Fintype.card V) + 1)) :=
            Nat.mul_le_mul hD (Nat.mul_le_mul_left _ hLmax)
        _ = _ := by ring
    have e5 : Fintype.card V ≤ KK (Fintype.card V) := by
      unfold KK; have := one_le_sqB (Fintype.card V); nlinarith
    have e6 : KK (Fintype.card V) ≤ KK (Fintype.card V) * hj j := Nat.le_mul_of_pos_right _ hhj
    refine (Nat.add_le_add hdata (friendlyPass_cost _ _ _ _).le).trans ?_
    unfold roundCap
    have e7 : 393216 * searchWork Λ s (fun v g => pref G Λ v g Λ.b) ≤
        393216 * (10 * KK (Fintype.card V) * hj j) := Nat.mul_le_mul_left _ hW
    nlinarith

/-- The public level schedule, with fuel. -/
def roundsProg : ℕ → ℕ → (V → V) → Prog (Finset V) ℝ (V → V)
  | 0, _, p => Prog.pure p
  | fuel + 1, j, p =>
      if 80 < j then (roundProg p j).bind fun p' => roundsProg fuel (nextLevel j) p'
      else Prog.pure p

/-- The summed caps of the schedule. -/
def schedCost (N : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, j => if 80 < j then roundCap N j + schedCost N fuel (nextLevel j) else 0

/-- The level at which the schedule stops. -/
def finalLevel : ℕ → ℕ → ℕ
  | 0, j => j
  | fuel + 1, j => if 80 < j then finalLevel fuel (nextLevel j) else j

theorem finalLevel_le {fuel j : ℕ} (hf : j < fuel) : finalLevel fuel j ≤ 80 := by
  induction fuel generalizing j with
  | zero => omega
  | succ fuel ih =>
    simp only [finalLevel]
    split_ifs with h
    · exact ih (by have := nextLevel_lt (j := j) (by omega); omega)
    · omega

/-- **The schedule**: the invariant at the final level, and the summed cost. -/
theorem rounds_spec {G : WeightedGraph V} (hG : Unweighted G) (hN : 2 ≤ Fintype.card V) :
    ∀ (fuel j : ℕ) (p : V → V), RInv G p j → j ≤ level0 (Fintype.card V) →
      RInv G ((roundsProg fuel j p).eval G.cut) (finalLevel fuel j) ∧
        (roundsProg fuel j p).cost G.cut ≤ schedCost (Fintype.card V) fuel j
  | 0, j, p, hI, _ => by simp [roundsProg, schedCost, finalLevel, hI]
  | fuel + 1, j, p, hI, hj0 => by
      simp only [roundsProg, schedCost, finalLevel]
      split_ifs with h
      · obtain ⟨hI', hc⟩ := round_spec hG hN hI h hj0
        have hj0' : nextLevel j ≤ level0 (Fintype.card V) :=
          (nextLevel_lt (by omega)).le.trans hj0
        obtain ⟨hI'', hc'⟩ := rounds_spec hG hN fuel _ _ hI' hj0'
        simp only [Prog.eval_bind, Prog.cost_bind]
        exact ⟨hI'', by omega⟩
      · simp [hI]

end

end CutQueryComplexity.UnitAllPairsMinCut
