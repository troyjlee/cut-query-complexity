import CutQueryComplexity.Rigidity.Restriction

/-! # The rows of the pair-product matrix are a rigid set in ℓ¹

For `m` distinct pairs, the rows `(zᵢ zⱼ)` of the pair-product matrix, one for each of
the `2 ^ n` sign assignments `z`, are far in ℓ¹ from every linear subspace `U` of
`ℝ ^ m`: summed over the assignments, the distances are at least
`2 ^ n * (m - dim U) / 12`, so some row has distance at least `(m - dim U) / 12`
from `U`.  For `dim U ≤ m / 2` this is `m / 24`.  The rows are indexed by assignments
and need not be distinct (`z` and `-z` give the same row), so they form a set of at
most `2 ^ n` sign vectors, a number subexponential in `m` when all `n (n-1) / 2` pairs
are used.  This is the form of
ℓ¹-rigidity of a set of sign vectors in Malykhin's "Widths and rigidity"
(Statement 4.1 and Question 6.4).
-/

set_option autoImplicit false
noncomputable section
namespace CutQueryComplexity.Rigidity
open Finset Matrix
variable {E : Type} [Fintype E] {n : ℕ}

/-- The ℓ¹ distance from row `z` of the pair-product matrix, restricted to the pairs
`p`, to a vector `v`. -/
def rowError (p : E ↪ Pair n) (z : Cube n) (v : E → ℝ) : ℝ :=
  ∑ i, |products n z (p i) - v i|

/-- The number of sign assignments, which index the rows (the rows need not be distinct). -/
theorem card_cube (n : ℕ) : Fintype.card (Cube n) = 2 ^ n := by
  simp [Cube]

/-- Choose any point `u z` of a subspace `U` for each row `z`.  The total ℓ¹ error is
at least `2 ^ n * (m - dim U) / 12`. -/
theorem rowError_sum (p : E ↪ Pair n) (U : Submodule ℝ (E → ℝ)) (u : Cube n → U) :
    (2 : ℝ) ^ n * ((Fintype.card E : ℝ) - Module.finrank ℝ U) ≤
      12 * ∑ z, rowError p z (u z) := by
  let A : Matrix (Cube n) E ℝ := Matrix.of fun z i => (u z : E → ℝ) i
  have hr : A.rank ≤ Module.finrank ℝ U := by
    rw [rank_eq_finrank_span_row]
    apply Submodule.finrank_mono
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨z, rfl⟩
    exact (u z).2
  have hl := rank_deficit p A (fun _ => 0)
  rw [show (Matrix.of fun z i => A z i - 0) = A by ext; simp] at hl
  have hN : (0 : ℝ) < Fintype.card (Cube n) := by
    rw [card_cube]; positivity
  have hs : ∑ j, mass ((products n).col (p j) - A.col j) =
      (∑ z, rowError p z (u z)) / Fintype.card (Cube n) := by
    unfold mass rowError
    simp only [div_eq_mul_inv]
    rw [← sum_mul, sum_comm]
    rfl
  rw [hs, ← mul_div_assoc, le_div_iff₀ hN] at hl
  have hc : ((Fintype.card (Cube n) : ℕ) : ℝ) = (2 : ℝ) ^ n := by
    rw [card_cube]; push_cast; rfl
  rw [hc] at hl
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
  calc (2 : ℝ) ^ n * ((Fintype.card E : ℝ) - Module.finrank ℝ U)
      ≤ (2 : ℝ) ^ n * ((Fintype.card E : ℝ) - A.rank) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left (Nat.cast_le.mpr hr) _) h2
    _ = ((Fintype.card E : ℝ) - A.rank) * (2 : ℝ) ^ n := mul_comm _ _
    _ ≤ 12 * ∑ z, rowError p z (u z) := hl

/-- Some row is at ℓ¹ distance at least `(m - dim U) / 12` from every point of `U`. -/
theorem exists_far_row (p : E ↪ Pair n) (U : Submodule ℝ (E → ℝ)) :
    ∃ z : Cube n, ∀ v ∈ U,
      ((Fintype.card E : ℝ) - Module.finrank ℝ U) / 12 ≤ rowError p z v := by
  by_contra! h
  choose v hv hlt using h
  have hsum := rowError_sum p U (fun z => ⟨v z, hv z⟩)
  have hlt' : ∑ z : Cube n, rowError p z (v z) <
      ∑ _z : Cube n, ((Fintype.card E : ℝ) - Module.finrank ℝ U) / 12 :=
    sum_lt_sum_of_nonempty univ_nonempty fun z _ => hlt z
  rw [sum_const, card_univ, card_cube, nsmul_eq_mul] at hlt'
  push_cast at hlt'
  linarith

/-- The rows of the pair-product matrix are ℓ¹-rigid: every subspace of dimension at
most `m / 2` misses some row by at least `m / 24`. -/
theorem rows_rigid (p : E ↪ Pair n) (U : Submodule ℝ (E → ℝ))
    (hU : (Module.finrank ℝ U : ℝ) ≤ (Fintype.card E : ℝ) / 2) :
    ∃ z : Cube n, ∀ v ∈ U, (Fintype.card E : ℝ) / 24 ≤ rowError p z v := by
  obtain ⟨z, hz⟩ := exists_far_row p U
  exact ⟨z, fun v hv => le_trans (by linarith) (hz v hv)⟩

end CutQueryComplexity.Rigidity
