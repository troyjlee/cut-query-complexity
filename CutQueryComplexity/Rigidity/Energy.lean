import CutQueryComplexity.Rigidity.Grid

/-! # Counting-measure estimates for the mixed differences -/

set_option autoImplicit false
noncomputable section
namespace CutQueryComplexity.Rigidity

open Finset
variable {I G : Type} [Fintype I] [AddCommGroup G] [Fintype G]

theorem summation_by_parts (s : G) (u v : G → ℝ) :
    ∑ x, diff s u x * diff s v x = ∑ x, u x * lap s v x := by
  have h := sum_translate s (fun x => u x * v x)
  have h' := sum_translate s (fun x => u x * v (x - s))
  simp only [add_sub_cancel_right] at h'
  simp only [diff, lap, sub_mul, mul_sub, sum_sub_distrib, h, h', mul_left_comm _ (2 : ℝ),
    ← mul_sum]
  ring

omit [Fintype G] in
theorem lap_diff (s t : G) (u : G → ℝ) :
    lap s (diff t u) = diff t (lap s u) := by
  funext x
  simp only [lap, diff, sub_eq_add_neg, add_right_comm x _ t]
  ring

theorem sum_mixed (s t : G) (u : G → ℝ) :
    ∑ x, diff s (diff t u) x ^ 2 = ∑ x, lap t u x * lap s u x := by
  simp only [sq]
  rw [summation_by_parts, lap_diff]
  simp_rw [mul_comm (diff t u _) (diff t (lap s u) _)]
  rw [summation_by_parts]
  simp_rw [mul_comm (lap t u _)]

theorem mixed_energy (a : I → G) {d : ℝ} (hd : 0 < d) (u : G → ℝ) :
    ∑ i, ∑ j, ∑ x, diff (a i) (diff (a j) u) x ^ 2 ≤ ∑ x, op a d u x ^ 2 := by
  let w (x : G) := ∑ i, lap (a i) u x
  have he : ∑ i, ∑ j, ∑ x, diff (a i) (diff (a j) u) x ^ 2 = ∑ x, w x ^ 2 := by
    simp_rw [sum_mixed]
    conv_lhs =>
      arg 2; ext i; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp only [w, ← sum_mul, ← mul_sum, sq]
  have hn : 0 ≤ ∑ x, u x * w x := by
    simp only [w, mul_sum]
    rw [sum_comm]
    apply sum_nonneg
    intro i _
    rw [← summation_by_parts]
    exact sum_nonneg fun x _ => mul_self_nonneg _
  have hid (x : G) : op a d u x ^ 2 =
      (d * u x)^2 + 2 * d * (u x * w x) + w x ^ 2 := by
    rw [op_apply]; unfold w; ring
  rw [he]
  simp only [hid, sum_add_distrib, ← mul_sum]
  exact le_add_of_nonneg_left (add_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg (by positivity) hn))

end CutQueryComplexity.Rigidity
