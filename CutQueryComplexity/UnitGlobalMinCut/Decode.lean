import CutQueryComplexity.AllMinCuts.TwoStage
import CutQueryComplexity.AllPairs.Recovery
import CutQueryComplexity.AllPairs.Shaving
import CutQueryComplexity.BoundedFlowMinCut.LowDegree

/-! # Global minimum cuts of simple graphs: the forest branch and the final decoder

Plan `docs/DETERMINISTIC_GLOBAL_MINCUT_PLAN.md`, milestone 1.

* `strictCertificate_family`: a threshold certificate at a level `r` strictly above `λ(G)`
  has exactly the same minimum-cut shores as `G`, so the offline family of the explicit
  certificate is correct for `G`. This is the low-degree branch: with `λ(G) ≤ δ < δ + 1`, the
  forest certificate at level `δ + 1` suffices, including `δ = 0`.
* `decode p deg R`: an offline decoder. Its candidates are the proper shores that are a
  singleton, the complement of a singleton, or a union of blocks of `p`; singletons and their
  complements are scored by the degree table, all other candidates by the explicit graph `R`.
  It returns the least score and all candidates attaining it. `decode_correct`: if the degree
  table is exact, `R` agrees with `G` on every union of blocks (true for the interblock graph
  `G.residual p`, `residual_cut_of_respects`), and every minimum cut with both sides of size at
  least two is a union of blocks, the output is `AllMinCuts.Correct G`.

The decoder is total: it is defined for every block map, degree table and graph.
-/

set_option autoImplicit false

namespace CutQueryComplexity.UnitGlobalMinCut

open WeightedGraph Finset AllPairsAudit

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## The strict threshold certificate -/

/-- **Transfer through a strict certificate.** If `H` is a threshold certificate of `G` at a level
`r` with `λ(G) < r`, the offline family of `H` is the family of `G`. -/
theorem strictCertificate_family (G H : WeightedGraph V) (r : ℕ)
    (hc : IsThresholdCertificate r G H) (hr : mincutValue G < (r : ℝ)) :
    AllMinCuts.Correct G (AllMinCuts.familyOf H) := by
  obtain ⟨hval, hcuts⟩ := AllMinCuts.familyOf_correct H
  have hmin := hc.mincut_eq hr.le
  refine ⟨hval.trans hmin, fun S => ?_⟩
  rw [hcuts, AllMinCuts.isMinCut_iff, AllMinCuts.isMinCut_iff, hmin]
  constructor
  · rintro ⟨hp, hs⟩
    refine ⟨hp, ?_⟩
    have ht := hc.2.2.2 S
    rw [min_eq_right (hs.trans_le hr.le), hs] at ht
    by_cases h : G.cut S ≤ (r : ℝ)
    · simpa [min_eq_right h] using ht.symm
    · rw [min_eq_left (le_of_not_ge h)] at ht
      exact (hr.ne ht).elim
  · rintro ⟨hp, hs⟩
    exact ⟨hp, (hc.cut_eq_of_le (hs.trans_le hr.le)).trans hs⟩

/-! ## Unions of blocks -/

/-- On a union of blocks, the interblock graph has the original cut value. -/
theorem residual_cut_of_respects (G : WeightedGraph V) (p : V → V) {S : Finset V}
    (hS : Respects p S) : (G.residual p).cut S = G.cut S := by
  unfold cut
  refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
  have hne : p u ≠ p v := fun h => (mem_compl.mp hv) ((hS u v h).mp hu)
  simp [WeightedGraph.residual, hne]

/-! ## The decoder -/

open Classical in
/-- The candidate shores: proper shores that are a singleton, the complement of a singleton, or
a union of blocks of `p`. -/
noncomputable def candidates (p : V → V) : Finset (Finset V) :=
  (properShores V).filter fun S => S.card = 1 ∨ Sᶜ.card = 1 ∨ Respects p S

/-- The score of a candidate: the degree table on singletons and their complements, the explicit
graph `R` otherwise. -/
noncomputable def score (deg : V → ℝ) (R : WeightedGraph V) (S : Finset V) : ℝ :=
  if S.card = 1 then ∑ v ∈ S, deg v
  else if Sᶜ.card = 1 then ∑ v ∈ Sᶜ, deg v
  else R.cut S

/-- The least candidate score; zero when there is no candidate. -/
noncomputable def decodeValue (p : V → V) (deg : V → ℝ) (R : WeightedGraph V) : ℝ :=
  if h : (candidates p).Nonempty then (candidates p).inf' h (score deg R) else 0

/-- **The decoder.** All candidates of least score, with that score. -/
noncomputable def decode (p : V → V) (deg : V → ℝ) (R : WeightedGraph V) :
    AllMinCuts.Output V :=
  ⟨(candidates p).filter fun S => score deg R S = decodeValue p deg R, decodeValue p deg R⟩

theorem mem_candidates {p : V → V} {S : Finset V} :
    S ∈ candidates p ↔ ProperShore S ∧ (S.card = 1 ∨ Sᶜ.card = 1 ∨ Respects p S) := by
  classical
  simp [candidates]

/-- A proper shore that is neither a singleton nor the complement of one has both sides of size
at least two. -/
theorem two_le_card_of_proper {S : Finset V} (hS : ProperShore S) (h1 : S.card ≠ 1)
    (h2 : Sᶜ.card ≠ 1) : 2 ≤ S.card ∧ 2 ≤ Sᶜ.card := by
  have hne : Sᶜ.Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, compl_eq_empty_iff]
    exact hS.2
  have a := hS.1.card_pos
  have b := hne.card_pos
  omega

/-- Every minimum cut is a candidate when the nontrivial ones are unions of blocks. -/
theorem isMinCut_mem_candidates {G : WeightedGraph V} {p : V → V}
    (htarget : ∀ S, IsMinCut G S → 2 ≤ S.card → 2 ≤ Sᶜ.card → Respects p S)
    {S : Finset V} (hS : IsMinCut G S) : S ∈ candidates p := by
  refine mem_candidates.mpr ⟨hS.1, ?_⟩
  by_cases h1 : S.card = 1
  · exact Or.inl h1
  by_cases h2 : Sᶜ.card = 1
  · exact Or.inr (Or.inl h2)
  obtain ⟨a, b⟩ := two_le_card_of_proper hS.1 h1 h2
  exact Or.inr (Or.inr (htarget S hS a b))

/-- On every candidate the score is the cut value. -/
theorem score_eq_cut {G : WeightedGraph V} {p : V → V} {deg : V → ℝ} {R : WeightedGraph V}
    (hdeg : ∀ v, deg v = G.degree v) (hR : ∀ S, Respects p S → R.cut S = G.cut S)
    {S : Finset V} (hS : S ∈ candidates p) : score deg R S = G.cut S := by
  obtain ⟨-, hc⟩ := mem_candidates.mp hS
  unfold score
  by_cases h1 : S.card = 1
  · obtain ⟨a, rfl⟩ := card_eq_one.mp h1
    simp [hdeg]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : Sᶜ.card = 1
    · simp only [h2, ↓reduceIte]
      obtain ⟨a, ha⟩ := card_eq_one.mp h2
      rw [ha, sum_singleton, hdeg, ← G.cut_singleton, ← ha, G.cut_compl]
    · simp only [h2, ↓reduceIte]
      rcases hc with h | h | h
      · exact (h1 h).elim
      · exact (h2 h).elim
      · exact hR S h

/-- **Correctness of the decoder.** -/
theorem decode_correct {G : WeightedGraph V} (hn : 2 ≤ Fintype.card V) {p : V → V}
    {deg : V → ℝ} {R : WeightedGraph V} (hdeg : ∀ v, deg v = G.degree v)
    (hR : ∀ S, Respects p S → R.cut S = G.cut S)
    (htarget : ∀ S, IsMinCut G S → 2 ≤ S.card → 2 ≤ Sᶜ.card → Respects p S) :
    AllMinCuts.Correct G (decode p deg R) := by
  obtain ⟨S₀, hS₀⟩ := exists_isMinCut_of_two_le_card G hn
  have hS₀c := isMinCut_mem_candidates htarget hS₀
  have hne : (candidates p).Nonempty := ⟨S₀, hS₀c⟩
  have hval : decodeValue p deg R = mincutValue G := by
    rw [decodeValue, dite_eq_left hne]
    apply le_antisymm
    · calc (candidates p).inf' hne (score deg R) ≤ score deg R S₀ := inf'_le _ hS₀c
        _ = G.cut S₀ := score_eq_cut hdeg hR hS₀c
        _ = mincutValue G := ((AllMinCuts.isMinCut_iff G S₀).mp hS₀).2
    · refine le_inf' _ _ fun S hS => ?_
      rw [score_eq_cut hdeg hR hS]
      exact mincutValue_le G (mem_candidates.mp hS).1
  refine ⟨hval, fun S => ?_⟩
  simp only [decode, mem_filter, hval]
  constructor
  · rintro ⟨hS, hsc⟩
    rw [score_eq_cut hdeg hR hS] at hsc
    exact (AllMinCuts.isMinCut_iff G S).mpr ⟨(mem_candidates.mp hS).1, hsc⟩
  · intro hS
    have hc := isMinCut_mem_candidates htarget hS
    exact ⟨hc, (score_eq_cut hdeg hR hc).trans (((AllMinCuts.isMinCut_iff G S).mp hS).2)⟩

end CutQueryComplexity.UnitGlobalMinCut
