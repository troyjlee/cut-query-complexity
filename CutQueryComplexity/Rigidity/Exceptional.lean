import Mathlib.Tactic.Abel
import CutQueryComplexity.Rigidity.Energy
import CutQueryComplexity.Rigidity.Obstacle

/-! # Localizing the error of the inverse Laplacian

One obstacle for the majorant controls all four sites of every forward
mixed difference. This avoids a loss depending on the number of directions. -/

set_option autoImplicit false
noncomputable section
namespace CutQueryComplexity.Rigidity
open Finset
variable {I G : Type} [Fintype I] [AddCommGroup G] [Fintype G] {d t : ℝ}

/-- The four translates needed to compute a mixed difference. -/
def Covers (a : I → G) (p q : G → ℝ) : Prop :=
  ∀ x, p x ≤ q x ∧ (∀ i, p (x + a i) ≤ q x) ∧
    (∀ i j, p (x + a i + a j) ≤ q x)

private theorem local_zero {a : I → G} {p q u v : G → ℝ}
    (hd : 0 < d) (h : Obstacle a d t p u) (k : Obstacle a d t q v)
    (hc : Covers a p q) {x : G} (hx : v x ≤ 0) (i j : I) :
    diff (a i) (diff (a j) u) x = 0 := by
  have hz (s : G) (hs : ∀ y, p (y + s) ≤ q y) : u (x + s) = 0 :=
    le_antisymm ((h.translate_le hd k s hs x).trans hx) (h.nonneg _)
  have h0 : u x = 0 := by simpa using hz 0 (by simpa using fun y => (hc y).1)
  have h1 (l : I) := hz (a l) (fun y => (hc y).2.1 l)
  have h2 : u (x + a i + a j) = 0 := by
    simp only [add_assoc]
    exact hz _ fun y => by simpa [add_assoc] using (hc y).2.2 i j
  simp [diff, h0, h1, h2]

open scoped Classical in
theorem exceptional (a : I → G) (hd : 0 < d) (ht : 0 < t) {p r q : G → ℝ}
    (hp : 0 ≤ p) (hr : 0 ≤ r) (cp : Covers a p q) (cr : Covers a r q) :
    ∃ (bad : G → Prop) (g : G → ℝ),
      (t * ∑ x, (if bad x then (1:ℝ) else 0) ≤ ∑ x, q x) ∧
      (∑ x, g x ^ 2 ≤ t * ∑ x, (p x + r x)) ∧
      ∀ x, ¬ bad x → ∀ i j, diff (a i) (diff (a j) (solve a hd (p - r))) x =
        diff (a i) (diff (a j) (solve a hd g)) x := by
  classical
  obtain ⟨u, hu⟩ := exists_obstacle a hd t p
  obtain ⟨w, hw⟩ := exists_obstacle a hd t r
  obtain ⟨v, hv⟩ := exists_obstacle a hd t q
  let f := p - op a d u
  let b := r - op a d w
  refine ⟨fun x => 0 < v x, f - b, ?_, ?_, ?_⟩
  · apply le_trans _ (hv.mass hd)
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    split_ifs with hx
    · rw [hv.contact x hx]; linarith
    · rw [mul_zero]
      exact (hv.residual (fun y => (hp y).trans (cp y).1) ht x).1
  · calc
      _ ≤ ∑ x, t * (f x + b x) := by
        apply sum_le_sum
        intro x _
        have hf : 0 ≤ f x ∧ f x ≤ t := hu.residual hp ht x
        have hb : 0 ≤ b x ∧ b x ≤ t := hw.residual hr ht x
        rw [Pi.sub_apply]
        nlinarith [mul_nonneg hf.1 hb.1, mul_le_mul_of_nonneg_right hf.2 hf.1,
          mul_le_mul_of_nonneg_right hb.2 hb.1]
      _ ≤ _ := by
        rw [← mul_sum, sum_add_distrib, sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (add_le_add (hu.mass hd) (hw.mass hd)) ht.le
  · intro x hx i j
    have hsol : solve a hd (p - r) = solve a hd (f - b) + (u - w) := by
      apply op_inj a hd
      rw [map_add, op_solve, op_solve, map_sub]
      unfold f b
      abel
    have hz := local_zero hd hu hv cp (not_lt.mp hx) i j
    have hzw := local_zero hd hw hv cr (not_lt.mp hx) i j
    rw [hsol]
    simp only [diff, Pi.add_apply, Pi.sub_apply] at *
    linarith

end CutQueryComplexity.Rigidity
