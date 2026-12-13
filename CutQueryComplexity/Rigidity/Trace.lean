import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! # A trace bound for a real matrix of arbitrary rank -/

set_option autoImplicit false
noncomputable section
namespace CutQueryComplexity.Rigidity
open Finset Matrix
variable {E : Type} [Fintype E]

/-- Projection onto the row space, obtained from a maximal independent set. -/
theorem row_projection {Z : Type} [Fintype Z] (M : Matrix Z E ℝ) :
    ∃ P : Matrix E E ℝ, Pᵀ = P ∧ P * P = P ∧ M * P = M ∧ P.trace = M.rank := by
  classical
  obtain ⟨κ, a, ha, hs, hi⟩ := exists_linearIndependent' ℝ M.row
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  let B : Matrix κ E ℝ := Matrix.of fun i j => M (a i) j
  let H := B * Bᵀ
  let P := Bᵀ * H⁻¹ * B
  have hu : IsUnit H.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hBv⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr h0
    have hdot : (Bᵀ *ᵥ v) ⬝ᵥ (Bᵀ *ᵥ v) = 0 := by
      have h : v ⬝ᵥ ((B * Bᵀ) *ᵥ v) = 0 := by rw [show B * Bᵀ = H from rfl, hBv, dotProduct_zero]
      rwa [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose] at h
    have hz : v ᵥ* B = 0 := by
      rw [← mulVec_transpose]; exact dotProduct_self_eq_zero.mp hdot
    rw [vecMul_eq_sum] at hz
    exact hv (funext (Fintype.linearIndependent_iff.mp hi v hz))
  have hh : Hᵀ = H := by simp [H, transpose_mul]
  have hb : B * P = B := by
    unfold P
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, show B * Bᵀ = H from rfl,
      mul_nonsing_inv _ hu, Matrix.one_mul]
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · simp only [P, transpose_mul, transpose_transpose, transpose_nonsing_inv, hh, Matrix.mul_assoc]
  · change Bᵀ * H⁻¹ * B * P = P
    rw [Matrix.mul_assoc, hb]
  · ext i j
    have hmem : M.row i ∈ Submodule.span ℝ (Set.range (M.row ∘ a)) := by
      rw [hs]
      exact Submodule.subset_span (Set.mem_range_self _)
    have hfix : M.row i ᵥ* P = M.row i := by
      generalize M.row i = w at hmem ⊢
      induction hmem using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        exact congrArg (fun N : Matrix κ E ℝ => N k) hb
      | zero => exact zero_vecMul _
      | add _ _ _ _ hx hy => rw [add_vecMul, hx, hy]
      | smul c _ _ hx => rw [smul_vecMul, hx]
    exact congrFun hfix j
  · have hr : M.rank = Fintype.card κ := by
      rw [rank_eq_finrank_span_row, ← hs]
      exact (rank_eq_finrank_span_row B).symm.trans (LinearIndependent.rank_matrix (M := B) hi)
    unfold P
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, show B * Bᵀ = H from rfl,
      mul_nonsing_inv _ hu, trace_one, hr]

/-- The dual form avoids square roots and directly averages over the grid. -/
theorem trace_bound (M : Matrix E E ℝ) (b : ℝ) :
    2*b*(∑ i, M i i) - b^2*(∑ i, ∑ j, M i j ^ 2) ≤ (M.rank : ℝ) := by
  obtain ⟨P, hs, hp, hm, ht⟩ := row_projection M
  have hl : ∀ i, 2*b*M i i - b^2*(∑ j, M i j ^ 2) ≤ P i i := by
    intro i
    have hh : ∀ j, P j i = P i j := fun j => congrArg (fun Q : Matrix E E ℝ => Q i j) hs
    have h1 : M i i = ∑ j, M i j * P i j := by
      conv_lhs => rw [← hm, mul_apply]
      simp_rw [hh]
    have h2 : P i i = ∑ j, P i j * P i j := by
      conv_lhs => rw [← hp, mul_apply]
      simp_rw [hh]
    rw [h1, h2, mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_le_sum
    intro j _
    nlinarith [sq_nonneg (b*M i j-P i j)]
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← ht, trace]
  exact sum_le_sum fun i _ => hl i

end CutQueryComplexity.Rigidity
