import CutQueryComplexity.Rigidity.Grid
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # A finite obstacle problem

The solution is the greatest subsolution. Comparison with translated
solutions controls the sites needed by a mixed forward difference. -/

set_option autoImplicit false
noncomputable section
namespace CutQueryComplexity.Rigidity
open Finset

variable {I G : Type} [Fintype I] [AddCommGroup G] {a : I → G} {d t : ℝ}

structure Obstacle (a : I → G) (d t : ℝ) (p u : G → ℝ) : Prop where
  nonneg : 0 ≤ u
  above : ∀ x, p x - t ≤ op a d u x
  contact : ∀ x, 0 < u x → op a d u x = p x - t

private def step (a : I → G) (d t : ℝ) (p u : G → ℝ) (x : G) : ℝ :=
  max 0 ((p x - t + ∑ i, (u (x + a i) + u (x - a i))) /
    (d + 2 * Fintype.card I))

private theorem step_mono (a : I → G) (hd : 0 < d) (t : ℝ) (p : G → ℝ) :
    Monotone (step a d t p) := by
  intro u v huv x
  exact max_le_max le_rfl (div_le_div_of_nonneg_right
    (add_le_add le_rfl (sum_le_sum fun i _ => add_le_add (huv _) (huv _))) (by positivity))

private theorem op_eq (a : I → G) (d : ℝ) (u : G → ℝ) (x : G) :
    op a d u x = u x * (d + 2 * Fintype.card I) -
      ∑ i, (u (x + a i) + u (x - a i)) := by
  simp only [op_apply, lap, sum_sub_distrib, sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul]
  ring

private theorem subsol (hd : 0 < d) {p u : G → ℝ} (hu : u ≤ step a d t p u)
    (x : G) (hx : 0 < u x) : op a d u x ≤ p x - t := by
  have hr := (le_max_iff.mp (hu x)).resolve_left hx.not_ge
  have h := (le_div_iff₀ (by positivity : 0 < d + 2 * (Fintype.card I : ℝ))).mp hr
  rw [op_eq]
  exact sub_le_iff_le_add.mpr h

variable [Fintype G]

theorem exists_obstacle (a : I → G) (hd : 0 < d) (t : ℝ) (p : G → ℝ) :
    ∃ u, Obstacle a d t p u := by
  let F := step a d t p
  let S : G → Set ℝ := fun x => {y | ∃ v : G → ℝ, v ≤ F v ∧ v x = y}
  have h0 : (0 : G → ℝ) ≤ F 0 := fun _ => le_max_left _ _
  have hne (x : G) : (S x).Nonempty := ⟨0, 0, h0, rfl⟩
  obtain ⟨b, hb⟩ := Finite.exists_max p
  let w : G → ℝ := fun _ => max 0 ((p b - t) / d)
  have hbd (x : G) : BddAbove (S x) := by
    refine ⟨w x, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    suffices v ≤ w from this x
    apply comparison (a := a) hd
    intro y hy
    apply (subsol hd hv y (lt_of_le_of_lt (le_max_left _ _) hy)).trans
    have hw : op a d w y = d * w y := by
      rw [op_apply]
      have hz (i : I) : lap (a i) w y = 0 := by unfold lap w; ring
      simp [hz]
    rw [hw, mul_comm]
    exact (sub_le_sub (hb y) le_rfl : p y - t ≤ p b - t) |>.trans
      ((div_le_iff₀ hd).mp (le_max_right _ _))
  let u x := sSup (S x)
  have htop {v : G → ℝ} (hv : v ≤ F v) : v ≤ u :=
    fun x => le_csSup (hbd x) ⟨v, hv, rfl⟩
  have hmono : Monotone F := step_mono a hd t p
  have hu : u ≤ F u := by
    intro x
    apply csSup_le (hne x)
    rintro _ ⟨v, hv, rfl⟩
    exact (hv x).trans (hmono (htop hv) x)
  have hl (x : G) : p x - t ≤ op a d u x := by
    rw [op_eq, le_sub_iff_add_le]
    apply (div_le_iff₀ (by positivity : 0 < d + 2 * (Fintype.card I : ℝ))).mp
    exact (le_max_right _ _).trans (htop (hmono hu) x)
  exact ⟨u, htop h0, hl, fun x hx => le_antisymm (subsol hd hu x hx) (hl x)⟩

variable {p u : G → ℝ}

omit [Fintype G] in
theorem Obstacle.residual (h : Obstacle a d t p u) (hp : 0 ≤ p) (ht : 0 < t) (x : G) :
    0 ≤ p x - op a d u x ∧ p x - op a d u x ≤ t := by
  refine ⟨?_, by linarith [h.above x]⟩
  rcases (show 0 ≤ u x from h.nonneg x).eq_or_lt with hx | hx
  · have hn : ∑ i, lap (a i) u x ≤ 0 := by
      apply sum_nonpos
      intro i _
      unfold lap
      linarith [show 0 ≤ u (x + a i) from h.nonneg _, show 0 ≤ u (x - a i) from h.nonneg _]
    rw [op_apply, ← hx, mul_zero, zero_add]
    exact sub_nonneg.mpr (hn.trans (hp x))
  · rw [h.contact _ hx]; linarith

theorem Obstacle.mass (h : Obstacle a d t p u) (hd : 0 < d) :
    ∑ x, (p x - op a d u x) ≤ ∑ x, p x := by
  rw [sum_sub_distrib, sum_op]
  exact sub_le_self _ (mul_nonneg hd.le (sum_nonneg fun x _ => h.nonneg x))

theorem Obstacle.translate_le (h : Obstacle a d t p u) (hd : 0 < d)
    {q v : G → ℝ} (k : Obstacle a d t q v) (s : G) (hdom : ∀ x, p (x+s) ≤ q x) :
    ∀ x, u (x+s) ≤ v x := by
  change (fun x => u (x+s)) ≤ v
  apply comparison (a := a) hd
  intro x hx
  rw [op_translate, h.contact _ (lt_of_le_of_lt (k.nonneg x) hx)]
  exact (sub_le_sub (hdom x) le_rfl).trans (k.above x)

end CutQueryComplexity.Rigidity
