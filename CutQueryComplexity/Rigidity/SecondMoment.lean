import CutQueryComplexity.Rigidity.Cycle
import CutQueryComplexity.Rigidity.Localization

/-! # Second moment of the diagonal signal on an even half-cycle -/

set_option autoImplicit false
noncomputable section
namespace CutQueryComplexity.Rigidity
open Finset Real

namespace Cycle
variable (k : ℕ) [NeZero (2*k)]

theorem mean_square (hk : 100000 ≤ k) (r : ℕ) (hr : k = 2*r) :
    ∑ x, y k x ^ 2 = (Fintype.card (ZMod (2*k)) : ℝ) * (99/100)^2 / 2 := by
  have ha : (r:ℝ) * angle k = π/2 := by
    have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have he : (k:ℝ) = 2*r := by exact_mod_cast hr
    unfold angle
    field_simp
    linarith [congrArg (fun a : ℝ => a * π) he]
  have hs (x : ZMod (2*k)) : y k (x+r) ^ 2 + y k x ^ 2 = (99/100 : ℝ)^2 := by
    rw [shift k hk, ha, Real.cos_add_pi_div_two, y]
    linear_combination (99/100)^2 * Real.sin_sq_add_cos_sq (x.val * angle k)
  have h := sum_congr (s₁ := univ) rfl fun x _ => hs x
  rw [sum_add_distrib, sum_translate (r : ZMod (2*k)) (fun x => y k x ^ 2),
    sum_const, card_univ, nsmul_eq_mul] at h
  linarith

theorem mean_slope_square (hk : 100000 ≤ k) (r : ℕ) (hr : k = 2*r) :
    (∑ x, (wave k hk).slope x ^ 2) / Fintype.card (ZMod (2*k)) =
      eigen k * (99/100)^2 / 2 := by
  change (∑ x, diff 1 (y k) x ^ 2) / _ = _
  conv_lhs =>
    arg 1; arg 2; ext x; rw [sq]
  rw [summation_by_parts]
  simp_rw [eig k hk, mul_left_comm _ (eigen k), ← sq, ← mul_sum, mean_square k hk r hr]
  have h : (0:ℝ) < Fintype.card (ZMod (2*k)) := by positivity
  field_simp

theorem signal_square {n : ℕ} (hk : 100000 ≤ k) (r : ℕ) (hr : k = 2*r) (e : Pair n) :
    (Fintype.card (Sites (ZMod (2*k)) n) : ℝ) * (593/10000) ≤
      ∑ x, ((wave k hk).T x ((products n).col e) e)^2 := by
  let W := wave k hk
  change _ ≤ ∑ x, (W.T x ((products n).col e) e)^2
  simp only [W.T_on, div_pow, mul_pow, sq_abs]
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [Wave.pair_sum e (fun y => W.slope y ^ 2), mean_slope_square k hk r hr, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← div_eq_mul_inv _ (W.scale ^ 2)]
  change _ ≤ _ / (eigen k / 100 + 2*eigen k)^2
  have h := eigen_pos k hk
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (eigen k)]

end Cycle
end CutQueryComplexity.Rigidity
