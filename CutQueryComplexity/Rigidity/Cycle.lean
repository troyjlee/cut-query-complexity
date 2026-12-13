import CutQueryComplexity.Rigidity.Wave
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.ZMod.Basic

/-! # An explicit finite cycle

A half-turn exchanges the two signs. The variation estimate only uses
the values at the endpoints of the two half-cycles. -/

set_option autoImplicit false
noncomputable section
namespace CutQueryComplexity.Rigidity.Cycle
open Finset Real
variable (k : ℕ) [NeZero (2*k)]

def angle (k : ℕ) := π / (k : ℝ)
def y (x : ZMod (2*k)) := 99/100 * cos (x.val * angle k)
def eigen (k : ℕ) := 4 * sin (angle k / 2)^2

omit [NeZero (2*k)] in
theorem angle_pos (hk : 100000 ≤ k) : 0 < angle k := by
  have hk' : 0 < k := by omega
  unfold angle; positivity

omit [NeZero (2*k)] in
theorem angle_small (hk : 100000 ≤ k) : angle k ≤ 1/25000 := by
  have hh : (100000 : ℝ) ≤ k := by exact_mod_cast hk
  rw [angle, div_le_iff₀ (by linarith : (0:ℝ) < k)]
  linarith [Real.pi_lt_d2]

omit [NeZero (2*k)] in
theorem eigen_pos (hk : 100000 ≤ k) : 0 < eigen k := by
  have hp := Real.sin_pos_of_pos_of_lt_pi (half_pos (angle_pos k hk))
    (by linarith [angle_small k hk, Real.pi_gt_three])
  unfold eigen; positivity

omit [NeZero (2*k)] in
theorem eigen_le (hk : 100000 ≤ k) : eigen k ≤ angle k ^ 2 := by
  have h := Real.abs_sin_le_abs (x := angle k / 2)
  rw [abs_of_pos (half_pos (angle_pos k hk))] at h
  have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h'
  unfold eigen
  linarith

omit [NeZero (2*k)] in
theorem y_cast (hk : 100000 ≤ k) (r : ℕ) :
    y k (r : ZMod (2*k)) = 99/100 * cos (r * angle k) := by
  have hp : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hm : (r : ℝ) = (r % (2*k) : ℕ) + 2 * (k : ℝ) * (r / (2*k) : ℕ) := by
    exact_mod_cast (Nat.mod_add_div r (2*k)).symm
  have he : (r : ℝ)*angle k = (r % (2*k) : ℕ)*angle k + (r / (2*k) : ℕ)*(2*π) := by
    unfold angle
    conv_lhs => rw [hm]
    field_simp
  rw [y, ZMod.val_natCast, he, Real.cos_add_nat_mul_two_pi]

theorem shift (hk : 100000 ≤ k) (r : ℕ) (x : ZMod (2*k)) :
    y k (x + r) = 99/100 * cos (x.val * angle k + r * angle k) := by
  rw [← add_mul, ← Nat.cast_add, ← y_cast k hk, Nat.cast_add, ZMod.natCast_zmod_val]

theorem flip (hk : 100000 ≤ k) (x : ZMod (2*k)) : y k (x + k) = -y k x := by
  have hp : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have h : (k : ℝ) * angle k = π := by unfold angle; field_simp
  rw [shift k hk, h, Real.cos_add_pi, mul_neg]
  rfl

theorem next (hk : 100000 ≤ k) (x : ZMod (2*k)) :
    y k (x + 1) = 99/100 * cos (x.val * angle k + angle k) := by
  simpa using shift k hk 1 x

theorem eig (hk : 100000 ≤ k) (x : ZMod (2*k)) :
    lap 1 (y k) x = eigen k * y k x := by
  have hcos : 2 - 2 * cos (angle k) = eigen k := by
    unfold eigen
    conv_lhs => rw [show angle k = 2*(angle k/2) by ring, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (angle k / 2)]
  have hs (t a : ℝ) : 2 * cos (t+a) - cos (t+2*a) - cos t =
      (2 - 2*cos a)*cos (t+a) := by
    have h := Real.cos_sub (t+a) a
    rw [add_sub_cancel_right] at h
    rw [show t+2*a = (t+a)+a by ring, Real.cos_add (t+a) a]
    linarith
  obtain ⟨v,rfl⟩ := (Equiv.addRight (1 : ZMod (2*k))).surjective x
  change lap 1 (y k) (v+1) = eigen k * y k (v+1)
  rw [lap, add_sub_cancel_right, add_assoc, ← Nat.cast_one (R := ZMod (2*k)),
      ← Nat.cast_add, shift k hk, shift k hk, ← hcos]
  simp only [Nat.cast_one, Nat.cast_add, one_mul, y, show (1:ℝ)+1=2 by norm_num]
  linear_combination (99/100)*hs (v.val * angle k) (angle k)

theorem grad (hk : 100000 ≤ k) (x : ZMod (2*k)) : diff 1 (y k) x ^ 2 ≤ eigen k := by
  have he : diff 1 (y k) x = -(99/100)*2*
      sin ((x.val * angle k + angle k + x.val * angle k)/2) * sin (angle k / 2) := by
    rw [diff, next k hk, y, ← mul_sub, Real.cos_sub_cos, add_sub_cancel_left]
    ring
  rw [he, eigen, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hs := Real.sin_sq_add_cos_sq ((x.val * angle k + angle k + x.val * angle k)/2)
  nlinarith [sq_nonneg (cos ((x.val * angle k + angle k + x.val * angle k)/2))]

theorem variation (hk : 100000 ≤ k) :
    19/100 * (201/100 * eigen k) ≤
      ((∑ x, |diff (1 : ZMod (2*k)) (y k) x|) / Fintype.card (ZMod (2*k)))^2 := by
  let f (i : ℕ) := y k (i : ZMod (2*k))
  have hz : f 0 = 99/100 := by simp [f, y]
  have hm : f k = -(99/100) := by simpa [f, y] using flip k hk 0
  have he : f (k+k) = 99/100 := by
    rw [show k+k=2*k by omega, show f (2*k) = f 0 by simp [f], hz]
  have ha := abs_sum_le_sum_abs (fun i => f (i+1) - f i) (range k)
  have hb := abs_sum_le_sum_abs (fun i => f (k+i+1) - f (k+i)) (range k)
  rw [sum_range_sub, hm, hz] at ha
  simp only [add_assoc] at hb
  rw [sum_range_sub (fun i => f (k+i)), add_zero, he, hm] at hb
  norm_num at ha hb
  have ht : ∑ x, |diff (1 : ZMod (2*k)) (y k) x| =
      ∑ i ∈ range (k+k), |f (i+1) - f i| := by
    symm
    refine sum_bij (fun (i : ℕ) _ => (i : ZMod (2*k))) ?_ ?_ ?_ ?_
    · intros; exact mem_univ _
    · intro i hi j hj hij
      have h := congrArg ZMod.val hij
      simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (show i < 2*k by simpa [two_mul] using mem_range.mp hi),
        Nat.mod_eq_of_lt (show j < 2*k by simpa [two_mul] using mem_range.mp hj)] at h
      exact h
    · intro x _
      exact ⟨x.val, mem_range.mpr (by simpa [two_mul] using x.val_lt), ZMod.natCast_zmod_val _⟩
    · intro i _
      simp [f, diff]
  have hl : 396/100 ≤ ∑ x, |diff (1 : ZMod (2*k)) (y k) x| := by
    rw [ht, sum_range_add]
    simp only [add_assoc]
    linarith
  rw [ZMod.card]
  apply le_trans _ (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right hl (by positivity : 0 ≤ ((2*k : ℕ) : ℝ))) 2)
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (eigen_le k hk) (by norm_num)) (by norm_num))
  have hp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  unfold angle
  push_cast
  field_simp
  nlinarith [Real.pi_lt_d2, Real.pi_pos]

def wave (hk : 100000 ≤ k) : Wave (ZMod (2*k)) where
  s := 1
  flip := k
  y := y k
  l := eigen k
  pos := eigen_pos k hk
  eig := eig k hk
  anti := flip k hk
  small x := by
    rw [y, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<99/100)]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
  slow x := by
    have h := (grad k hk x).trans (eigen_le k hk)
    have hz := sq_abs (diff 1 (y k) x)
    nlinarith [angle_small k hk, angle_pos k hk, abs_nonneg (diff 1 (y k) x)]
  grad := grad k hk
  variation := variation k hk

end CutQueryComplexity.Rigidity.Cycle
