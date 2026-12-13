import CutQueryComplexity.Rigidity.Signal
import CutQueryComplexity.Rigidity.Packing

/-! # The exact coordinatewise L1 cost

The kernel for an input atom has the sign of the corresponding quadratic
product. Translating by half periods equates the costs for all atoms. -/

set_option autoImplicit false
noncomputable section
namespace CutQueryComplexity.Rigidity.Wave
open Finset
variable {G : Type} [Fintype G] [AddCommGroup G] {n : ℕ} (W : Wave G)

theorem test_sign (z : Cube n) (e : Pair n) (x : Sites G n) :
    products n z e * W.test x (W.atom z) e = |W.test x (W.atom z) e| := by
  have hs : |products n z e| = 1 := by
    simp only [products, Matrix.of_apply, abs_mul]
    unfold sign
    split_ifs <;> norm_num
  have hn : 0 ≤ products n z e * W.test x (W.atom z) e := by
    rw [test_apply, mixed_atom]
    have ht : 0 ≤ solve W.axis W.scale_pos (W.rest z e) x :=
      solve_nonneg W.axis W.scale_pos (W.rest_nonneg z e) x
    have ho := W.orient_mul x e
    have he := mul_nonneg (sq_nonneg (products n z e))
      (mul_nonneg (mul_nonneg (abs_nonneg (W.slope (x e.1.1)))
        (abs_nonneg (W.slope (x e.1.2)))) ht)
    rw [← ho] at he
    convert he using 1
    ring
  exact (abs_of_nonneg hn).symm.trans (by rw [abs_mul, hs, one_mul])

theorem atom_cost_eq (z w : Cube n) (e : Pair n) :
    ∑ x, |W.test x (W.atom z) e| = ∑ x, |W.test x (W.atom w) e| := by
  let s : Sites G n := fun i => if z i = w i then 0 else W.flip
  have h : W.atom z = fun x => W.atom w (x + s) := by
    funext x
    apply prod_congr rfl
    intro i _
    cases hz : z i <;> cases hw : w i <;> simp [s, hz, hw, sign, anti]
  rw [← sum_translate s (fun x => |W.test x (W.atom w) e|)]
  apply sum_congr rfl
  intro x _
  rw [test_apply, test_apply, abs_mul, abs_mul, abs_orient, abs_orient, h, solve_translate]
  simp [diff, add_right_comm _ _ s]

theorem expansion (f : Cube n → ℝ) (e : Pair n) (x : Sites G n) :
    W.T x f e = (∑ z, f z * W.test x (W.atom z) e) / Fintype.card (Cube n) := by
  have h : W.lift n f = (Fintype.card (Cube n) : ℝ)⁻¹ • ∑ z, f z • W.atom z := by
    ext y
    simp only [lift_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, div_eq_mul_inv]
    ring
  rw [T, LinearMap.comp_apply, h, map_smul, map_sum]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, div_eq_mul_inv]
  ring

theorem atom_cost (z : Cube n) (e : Pair n) :
    ∑ x, |W.test x (W.atom z) e| = (Fintype.card (Sites G n) : ℝ)*W.gamma := by
  have h := W.T_sum e
  have hc (w : Cube n) (x : Sites G n) : (products n).col e w * W.test x (W.atom w) e =
      |W.test x (W.atom w) e| := W.test_sign w e x
  simp only [expansion, hc, div_eq_mul_inv, ← sum_mul] at h
  rw [sum_comm] at h
  have he (w : Cube n) := W.atom_cost_eq w z e
  simp_rw [he] at h
  rw [sum_const, card_univ, nsmul_eq_mul] at h
  have hp : (Fintype.card (Cube n) : ℝ) ≠ 0 := by positivity
  rw [← h]
  field_simp

theorem diagonal_cost (e : Pair n) (f : Cube n → ℝ) :
    ∑ x, |W.T x f e| ≤ (Fintype.card (Sites G n) : ℝ) * W.gamma * mass f := by
  have h (x : Sites G n) : |W.T x f e| ≤
      (∑ z, |f z| * |W.test x (W.atom z) e|) / Fintype.card (Cube n) := by
    rw [expansion, abs_div, abs_of_nonneg (show 0 ≤ (Fintype.card (Cube n) : ℝ) from Nat.cast_nonneg _)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    simp_rw [← abs_mul]
    exact abs_sum_le_sum_abs _ _
  apply le_trans (sum_le_sum fun x _ => h x)
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]
  simp_rw [← mul_sum, atom_cost, ← sum_mul]
  unfold mass
  exact le_of_eq (by ring)

end CutQueryComplexity.Rigidity.Wave
