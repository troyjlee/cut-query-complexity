import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Differences and a shifted Laplacian on a finite abelian group

The positive zeroth-order term makes the Poisson problem invertible even
when the steps do not generate the group. All sums use counting measure. -/

set_option autoImplicit false
noncomputable section
namespace CutQueryComplexity.Rigidity
open Finset

variable {I G : Type} [Fintype I] [AddCommGroup G]

def diff (s : G) (u : G → ℝ) (x : G) : ℝ := u (x + s) - u x

def lap (s : G) (u : G → ℝ) (x : G) : ℝ :=
  2 * u x - u (x + s) - u (x - s)

def op (a : I → G) (d : ℝ) : (G → ℝ) →ₗ[ℝ] (G → ℝ) where
  toFun u x := d * u x + ∑ i, lap (a i) u x
  map_add' u v := by
    funext x
    have h (i : I) : lap (a i) (u + v) x = lap (a i) u x + lap (a i) v x := by
      simp only [lap, Pi.add_apply]; ring
    simp only [h, Pi.add_apply, sum_add_distrib]
    ring
  map_smul' c u := by
    funext x
    have h (i : I) : lap (a i) (c • u) x = c * lap (a i) u x := by
      simp only [lap, Pi.smul_apply, smul_eq_mul]; ring
    simp only [h, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, ← mul_sum]
    ring

theorem op_apply (a : I → G) (d : ℝ) (u : G → ℝ) (x : G) :
    op a d u x = d * u x + ∑ i, lap (a i) u x := rfl

theorem op_translate (a : I → G) (d : ℝ) (u : G → ℝ) (s x : G) :
    op a d (fun y => u (y + s)) x = op a d u (x + s) := by
  simp only [op_apply, lap, sub_eq_add_neg, add_right_comm x _ s]

theorem op_diff (a : I → G) (d : ℝ) (u : G → ℝ) (s : G) :
    op a d (diff s u) = diff s (op a d u) := by
  change op a d ((fun y => u (y + s)) - u) = _
  rw [map_sub]
  funext x
  rw [Pi.sub_apply, op_translate]
  rfl

variable [Fintype G] {a : I → G} {d : ℝ}

/-- A comparison principle that only tests the region of strict inequality. -/
theorem comparison (hd : 0 < d) {u v : G → ℝ}
    (h : ∀ x, v x < u x → op a d u x ≤ op a d v x) : u ≤ v := by
  obtain ⟨x, hx⟩ := Finite.exists_max (fun y => u y - v y)
  have hn : ∑ i, lap (a i) v x ≤ ∑ i, lap (a i) u x := by
    apply sum_le_sum
    intro i _
    unfold lap
    linarith [hx (x + a i), hx (x - a i)]
  intro y
  by_contra! hy
  have hpos : v x < u x := by linarith [hx y]
  have hbad := h x hpos
  rw [op_apply, op_apply] at hbad
  linarith [mul_lt_mul_of_pos_left hpos hd]

theorem op_inj (a : I → G) (hd : 0 < d) : Function.Injective (op a d) := by
  intro u v h
  exact le_antisymm (comparison hd (a := a) fun x _ => (congrFun h x).le)
    (comparison hd (a := a) fun x _ => (congrFun h x).ge)

def solve (a : I → G) (hd : 0 < d) : (G → ℝ) ≃ₗ[ℝ] (G → ℝ) :=
  (LinearEquiv.ofBijective (op a d)
    ⟨op_inj a hd, LinearMap.surjective_of_injective (op_inj a hd)⟩).symm

@[simp] theorem op_solve (a : I → G) (hd : 0 < d) (p : G → ℝ) :
    op a d (solve a hd p) = p :=
  (solve a hd).symm_apply_apply p

theorem solve_nonneg (a : I → G) (hd : 0 < d) {p : G → ℝ} (hp : 0 ≤ p) :
    0 ≤ solve a hd p := by
  apply comparison (a := a) hd
  intro x _
  rw [map_zero, op_solve]
  exact hp x

theorem sum_translate (s : G) (u : G → ℝ) : ∑ x, u (x + s) = ∑ x, u x :=
  Fintype.sum_equiv (Equiv.addRight s) _ _ (fun _ => rfl)

theorem sum_op (a : I → G) (d : ℝ) (u : G → ℝ) :
    ∑ x, op a d u x = d * ∑ x, u x := by
  simp only [op_apply, sum_add_distrib, ← mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun x i => lap (a i) u x)]
  suffices ∑ i, ∑ x, lap (a i) u x = 0 by rw [this, add_zero]
  apply sum_eq_zero
  intro i _
  simp only [lap, sub_eq_add_neg, sum_add_distrib, sum_neg_distrib, ← mul_sum, sum_translate]
  ring

end CutQueryComplexity.Rigidity
