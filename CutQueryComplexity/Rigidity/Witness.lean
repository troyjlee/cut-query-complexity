import CutQueryComplexity.Rigidity.Certificate

/-! # A bounded perturbation annihilating prescribed real measurements -/

set_option autoImplicit false
noncomputable section
namespace CutQueryComplexity.Rigidity
open Finset Matrix

theorem exists_kernel_witness {n : ℕ} {I : Type} [Fintype I]
    (L : Matrix I (Pair n) ℝ) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
    (hr : (L.rank : ℝ) < Fintype.card (Pair n)*(1-θ)^3/600) :
    ∃ (z : Cube n) (h : Pair n → ℝ), L *ᵥ h = 0 ∧
      (∀ e, |h e| < 1) ∧ (products n).row z ⬝ᵥ h = θ * Fintype.card (Pair n) := by
  classical
  let m : ℝ := Fintype.card (Pair n)
  let U := rowSpace L
  have hm : 0 < m := by
    by_contra! h
    have ht : m * (1-θ)^3/600 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h
        (pow_nonneg (by linarith) _)) (by norm_num)
    exact (Nat.cast_nonneg L.rank).not_gt (hr.trans_le ht)
  have hn : ∃ z : Cube n, ∀ u ∈ U, θ*m < ∑ e, |products n z e - u e| := by
    by_contra! h
    choose f hf he using h
    let A : Matrix (Cube n) (Pair n) ℝ := Matrix.of f
    have hA : (A.rank : ℝ) ≤ L.rank := by
      exact_mod_cast (rank_of_rows A U hf).trans_eq (rank_eq_finrank_span_row L).symm
    have hD : ∑ e, mass ((products n).col e - A.col e) ≤ m * (1 - (1-θ)) := by
      have hs := sum_le_sum (s := univ) fun z _ => he z
      rw [sum_const, card_univ, nsmul_eq_mul, sum_comm] at hs
      simp only [mass, div_eq_mul_inv, ← sum_mul, sub_sub_cancel]
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      exact hs.trans_eq (by ring)
    have hb := average_rigidity A (fun _ => 0) (sub_pos.mpr hθ1) (by linarith) hD
    rw [show (Matrix.of fun z e => A z e - 0) = A by ext; simp] at hb
    exact hr.not_ge (hb.trans hA)
  obtain ⟨z,hz⟩ := hn
  obtain ⟨h,hU,hb,he⟩ := ball_witness U ((products n).row z) (mul_pos hθ hm) hz
  exact ⟨z,h,funext (fun i => hU _ (Submodule.subset_span (Set.mem_range_self i))),hb,he⟩

end CutQueryComplexity.Rigidity
