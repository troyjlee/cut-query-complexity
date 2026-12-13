import CutQueryComplexity.Rigidity.Grid
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

/-! # Lifting sign functions to a finite product of cycles -/

set_option autoImplicit false
noncomputable section
namespace CutQueryComplexity.Rigidity
open Finset

abbrev Pair (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}
abbrev Cube (n : ℕ) := Fin n → Bool
abbrev Sites (G : Type) (n : ℕ) := Fin n → G
def sign (b : Bool) : ℝ := if b then 1 else -1
def products (n : ℕ) : Matrix (Cube n) (Pair n) ℝ :=
  Matrix.of fun z e => sign (z e.1.1) * sign (z e.1.2)

variable {G : Type} [Fintype G] [AddCommGroup G] {n : ℕ}

structure Wave (G : Type) [Fintype G] [AddCommGroup G] where
  s : G
  flip : G
  y : G → ℝ
  l : ℝ
  pos : 0 < l
  eig : ∀ x, lap s y x = l * y x
  anti : ∀ x, y (x + flip) = -y x
  small : ∀ x, |y x| ≤ 99/100
  slow : ∀ x, |diff s y x| ≤ 1/25000
  grad : ∀ x, (diff s y x)^2 ≤ l
  variation : 19/100 * (201/100*l) ≤ ((∑ x, |diff s y x|) / Fintype.card G)^2

namespace Wave
variable (W : Wave G)

def axis (i : Fin n) : Sites G n := fun k => if k = i then W.s else 0
def δ : ℝ := W.l / 100
theorem δpos : 0 < W.δ := div_pos W.pos (by norm_num)
def scale : ℝ := W.δ + 2*W.l
theorem scale_pos : 0 < W.scale := add_pos W.δpos (by have := W.pos; positivity)
def slope (x : G) := diff W.s W.y x

def atom (z : Cube n) (x : Sites G n) : ℝ :=
  ∏ i, (1 + sign (z i) * W.y (x i))

def lift (n : ℕ) : (Cube n → ℝ) →ₗ[ℝ] (Sites G n → ℝ) where
  toFun f x := (∑ z, f z * W.atom z x) / Fintype.card (Cube n)
  map_add' u v := by
    funext x
    simp only [Pi.add_apply, add_mul, sum_add_distrib, add_div]
  map_smul' c u := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← mul_sum, mul_div_assoc]

theorem lift_apply (f : Cube n → ℝ) (x : Sites G n) :
    W.lift n f x = (∑ z, f z * W.atom z x) / Fintype.card (Cube n) := rfl

theorem atom_factor (z : Cube n) (x : Sites G n) (i : Fin n) :
    1/100 ≤ 1 + sign (z i) * W.y (x i) := by
  have h := abs_le.mp (W.small (x i))
  cases hz : z i <;> norm_num [sign] <;> linarith

theorem atom_nonneg (z : Cube n) (x : Sites G n) : 0 ≤ W.atom z x :=
  prod_nonneg fun i _ => le_trans (by norm_num) (W.atom_factor z x i)

theorem lift_nonneg {f : Cube n → ℝ} (h : 0 ≤ f) : 0 ≤ W.lift n f := by
  intro x
  exact div_nonneg (sum_nonneg fun z _ => mul_nonneg (h z) (W.atom_nonneg z x)) (by positivity)

theorem atom_step (z : Cube n) (x : Sites G n) (i : Fin n) :
    W.atom z (x + W.axis i) ≤ 251/250 * W.atom z x := by
  let b (x : Sites G n) (k : Fin n) := 1 + sign (z k) * W.y (x k)
  have hrest : ∏ k ∈ univ.erase i, b (x + W.axis i) k = ∏ k ∈ univ.erase i, b x k := by
    apply prod_congr rfl
    intro k hk
    simp [b, axis, (mem_erase.mp hk).1]
  have hi : b (x + W.axis i) i ≤ 251/250 * b x i := by
    have h := abs_le.mp (W.slow (x i))
    have hh := W.atom_factor z x i
    unfold diff at h
    simp only [b, Pi.add_apply, axis, ↓reduceIte]
    cases hz : z i <;> rw [hz] at hh <;> norm_num [sign] at hh ⊢ <;> linarith
  change ∏ k, b (x + W.axis i) k ≤ 251/250 * ∏ k, b x k
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (b x) (mem_univ i),
    hrest, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hi (prod_nonneg fun k _ =>
    le_trans (by norm_num) (W.atom_factor z x k))

theorem lift_step {f : Cube n → ℝ} (h : 0 ≤ f) (x : Sites G n) (i : Fin n) :
    W.lift n f (x + W.axis i) ≤ 251/250 * W.lift n f x := by
  rw [lift_apply, lift_apply, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [mul_left_comm (251/250 : ℝ)]
  exact mul_le_mul_of_nonneg_left (W.atom_step z x i) (h z)

theorem y_sum : ∑ x, W.y x = 0 := by
  have h := sum_translate W.flip W.y
  simp_rw [W.anti, sum_neg_distrib] at h
  linarith

theorem atom_sum (z : Cube n) : ∑ x, W.atom z x = (Fintype.card (Sites G n) : ℝ) := by
  unfold atom
  rw [← Fintype.prod_sum (fun i x => 1 + sign (z i) * W.y x)]
  simp [sum_add_distrib, ← mul_sum, W.y_sum, Sites]

theorem lift_sum (f : Cube n → ℝ) :
    ∑ x, W.lift n f x = Fintype.card (Sites G n) * ((∑ z, f z) / Fintype.card (Cube n)) := by
  simp only [lift_apply, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]
  simp_rw [← mul_sum, W.atom_sum, ← sum_mul]
  ring

theorem lift_tensor (f : Fin n → Bool → ℝ) (x : Sites G n) :
    W.lift n (fun z => ∏ i, f i (z i)) x =
      ∏ i, ((∑ b, f i b * (1 + sign b * W.y (x i))) / 2) := by
  simp only [lift_apply, atom, ← prod_mul_distrib, prod_div_distrib, prod_const, card_univ]
  rw [← Fintype.prod_sum (fun i b => f i b * (1 + sign b * W.y (x i)))]
  simp [Cube]

theorem lift_const (b : ℝ) : W.lift n (fun _ => b) = fun _ => b := by
  funext x
  have h := W.lift_tensor (fun (_ : Fin n) (_ : Bool) => 1) x
  have hk (i : Fin n) : (∑ c : Bool, (1:ℝ) * (1 + sign c * W.y (x i)))/2 = 1 := by
    simp [sign]; ring
  simp only [hk, prod_const_one] at h
  have hb : (fun _ : Cube n => b) = b • (fun _ => (1 : ℝ)) := by ext; simp
  rw [hb, map_smul, Pi.smul_apply, smul_eq_mul, h, mul_one]

theorem lift_products (e : Pair n) (x : Sites G n) :
    W.lift n ((products n).col e) x = W.y (x e.1.1) * W.y (x e.1.2) := by
  let b (i : Fin n) (c : Bool) : ℝ :=
    (if i = e.1.1 then sign c else 1) * (if i = e.1.2 then sign c else 1)
  have h : (products n).col e = fun z => ∏ i, b i (z i) := by
    funext z
    simp only [b, prod_mul_distrib]
    simp [products, Matrix.col]
  rw [h, W.lift_tensor]
  have hk (i : Fin n) :
      (∑ c : Bool, b i c * (1 + sign c * W.y (x i))) / 2 =
        (if i = e.1.1 then W.y (x i) else 1) * (if i = e.1.2 then W.y (x i) else 1) := by
    have hn := e.property.ne
    by_cases hi : i = e.1.1
    · subst i; simp [sign, b, hn]; ring
    · by_cases hj : i = e.1.2
      · subst i; simp [sign, b, hn.symm]; ring
      · simp [sign, b, hi, hj]; ring
  simp_rw [hk]
  rw [prod_mul_distrib]
  simp

end Wave
end CutQueryComplexity.Rigidity
