import CutQueryComplexity.MatVecLowerBound.Gadget

/-!
# The gadget on `Fin n`

The gadget of `Gadget.lean`, moved to the vertex set `Fin n` with `n = 2m + 1 + e` along a fixed
bijection `gvEquiv m e`. The family `admissibleFamily m e` holds the gadgets of all admissible
matrices, `finPairs m e` the `m` pairs `{u_i, v_i}`, and `finH m e` the gadget of `P = 0`. For
`m ≥ 1` they satisfy the facts that Theorem 45 requires (`familyFacts_admissible`), so every
subfamily does too (`FamilyFacts.mono`). The minimum cut value is `2Δ − 2 max_i P_ii`
(`mincutValue_finGadget`), which is `2Δ` exactly when the diagonal of `P` is zero. Capacities are
at most `301 m² ≤ 76 n²` (`weightBound_le`).
-/

namespace CutQueryComplexity.MatVecLowerBound

open Finset CapacityGraph

variable {m e : ℕ}

theorem card_GV (m e : ℕ) : Fintype.card (GV m e) = 2 * m + 1 + e := by
  simp [Fintype.card_sum, Fintype.card_option]; ring

/-- A fixed bijection between `Fin (2m + 1 + e)` and the vertices of the gadget. -/
noncomputable def gvEquiv (m e : ℕ) : Fin (2 * m + 1 + e) ≃ GV m e :=
  (Fintype.equivFinOfCardEq (card_GV m e)).symm

/-- The gadget `G_P` on `Fin (2m + 1 + e)`. -/
noncomputable def finGadget (m e : ℕ) (P : Matrix (Fin m) (Fin m) ℕ) (hP : Admissible m P) :
    CapacityGraph (Fin (2 * m + 1 + e)) (301 * m ^ 2) :=
  (gadget P hP).comap (gvEquiv m e)

/-- The graph `H`, the gadget of `P = 0`, on `Fin (2m + 1 + e)`. -/
noncomputable def finH (m e : ℕ) : CapacityGraph (Fin (2 * m + 1 + e)) (301 * m ^ 2) :=
  finGadget m e 0 (admissible_zero m)

/-- The list of the `m` pairs `{u_i, v_i}` on `Fin (2m + 1 + e)`. -/
noncomputable def finPairs (m e : ℕ) : Finset (Finset (Fin (2 * m + 1 + e))) :=
  univ.image fun i => (pair i).map (gvEquiv m e).symm.toEmbedding

/-- The gadgets of all admissible matrices. -/
def admissibleFamily (m e : ℕ) : Set (CapacityGraph (Fin (2 * m + 1 + e)) (301 * m ^ 2)) :=
  {G | ∃ P, ∃ hP : Admissible m P, G = finGadget m e P hP}

theorem finGadget_mem (P : Matrix (Fin m) (Fin m) ℕ) (hP : Admissible m P) :
    finGadget m e P hP ∈ admissibleFamily m e :=
  ⟨P, hP, rfl⟩

theorem map_symm_eq {S : Finset (Fin (2 * m + 1 + e))} {T : Finset (GV m e)}
    (h : S.map (gvEquiv m e).toEmbedding = T) : T.map (gvEquiv m e).symm.toEmbedding = S := by
  rw [← h]; ext; simp [Finset.mem_map_equiv]

/-- **The facts of Theorem 45 (a)** for the family of all admissible gadgets, when `m ≥ 1`. -/
theorem familyFacts_admissible (hm : 1 ≤ m) :
    FamilyFacts (admissibleFamily m e) (finPairs m e) (finH m e) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := Finset.card_image_le (s := (univ : Finset (Fin m)))
      (f := fun i => (pair i).map (gvEquiv m e).symm.toEmbedding)
    rw [Finset.card_univ, Fintype.card_fin] at h
    unfold finPairs
    omega
  · intro S hS
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hS
    rw [Finset.card_map, card_pair]
  · unfold finH finGadget
    rw [edgeCount_comap]
    exact edgeCount_gadget_zero_le
  · rintro G ⟨P, hP, rfl⟩
    refine ⟨(connected_comap_iff _ _).mpr (connected_gadget hm hP), fun S hS => ?_, fun X => ?_⟩
    · rw [finGadget, isMinCut_comap_iff] at hS
      rcases isMinCut_gadget hm hP _ hS with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact Or.inl (Finset.mem_image.mpr ⟨i, mem_univ _, map_symm_eq hi⟩)
      · rw [map_compl] at hi
        exact Or.inr (Finset.mem_image.mpr ⟨i, mem_univ _, map_symm_eq hi⟩)
    · unfold finH finGadget
      rw [cut_comap, cut_comap]
      exact gadget_cut_approx hP _

/-- **The minimum cut value** of the gadget on `Fin n` is `2Δ − 2 max_i P_ii`. -/
theorem mincutValue_finGadget (hm : 1 ≤ m) {P : Matrix (Fin m) (Fin m) ℕ} (hP : Admissible m P) :
    mincutValue (finGadget m e P hP).toWeighted = ((2 * delta m - 2 * maxDiag P : ℕ) : ℝ) := by
  unfold finGadget
  rw [mincutValue_comap]
  exact mincutValue_gadget hm hP

/-- The minimum cut value is `2Δ` exactly when the diagonal of `P` is zero. -/
theorem mincutValue_finGadget_eq_iff (hm : 1 ≤ m) {P : Matrix (Fin m) (Fin m) ℕ}
    (hP : Admissible m P) :
    mincutValue (finGadget m e P hP).toWeighted = 2 * (delta m : ℝ) ↔ ∀ i, P i i = 0 := by
  rw [mincutValue_finGadget hm hP]
  have hle : maxDiag P ≤ delta m := (maxDiag_le hP).trans (by unfold delta; omega)
  have hzero : maxDiag P = 0 ↔ ∀ i, P i i = 0 := by
    unfold maxDiag
    rw [← bot_eq_zero, Finset.sup_eq_bot_iff]
    simp
  rw [← hzero]
  constructor
  · intro h
    have h' : 2 * delta m - 2 * maxDiag P = 2 * delta m := by exact_mod_cast h
    omega
  · intro h
    rw [h, mul_zero, Nat.sub_zero]
    push_cast
    ring

/-- The capacity bound: `301 m² ≤ 76 n²` for `n = 2m + 1 + e`. -/
theorem weightBound_le (m e : ℕ) : 301 * m ^ 2 ≤ 76 * (2 * m + 1 + e) ^ 2 :=
  calc 301 * m ^ 2 ≤ 76 * (2 * m) ^ 2 := by ring_nf; omega
    _ ≤ 76 * (2 * m + 1 + e) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)

end CutQueryComplexity.MatVecLowerBound
