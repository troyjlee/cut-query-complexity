import CutQueryComplexity.Rigidity.Diagonal
import CutQueryComplexity.Rigidity.Exceptional

/-! # The localized finite transform for every admissible wave -/

set_option autoImplicit false
noncomputable section
namespace CutQueryComplexity.Rigidity
open Finset

private theorem pair_energy {n : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (a : Fin n → G) {d : ℝ} (hd : 0 < d) (g : G → ℝ) :
    2 * (∑ x, ∑ e : Pair n, diff (a e.1.1) (diff (a e.1.2) (solve a hd g)) x ^ 2)
      ≤ ∑ x, g x ^ 2 := by
  let u := solve a hd g
  let H (i j : Fin n) := ∑ x, diff (a i) (diff (a j) u) x ^ 2
  have hs (i j : Fin n) : H i j = H j i := by
    simp only [H, sum_mixed]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have h0 (i j : Fin n) : 0 ≤ H i j := sum_nonneg fun _ _ => sq_nonneg _
  have hpair : ∑ e : Pair n, H e.1.1 e.1.2 =
      ∑ i, ∑ j, if i < j then H i j else 0 := by
    have h := sum_subtype (univ.filter fun p : Fin n × Fin n => p.1 < p.2)
      (p := fun p : Fin n × Fin n => p.1 < p.2) (F := inferInstance) (fun x => by simp)
      (fun p => H p.1 p.2)
    rw [← h, sum_filter, Fintype.sum_prod_type]
  have hb : ∑ i, ∑ j, H i j ≤ ∑ x, g x ^ 2 := by
    have ht := mixed_energy a hd u
    rw [show op a d u = g from op_solve a hd g] at ht
    exact ht
  rw [sum_comm]
  change 2 * (∑ e : Pair n, H e.1.1 e.1.2) ≤ _
  rw [hpair, two_mul]
  apply le_trans _ hb
  have ht : (∑ i, ∑ j, if i < j then H i j else 0) =
      ∑ i, ∑ j, if j < i then H i j else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [hs i j]
  conv_lhs => rhs; rw [ht]
  simp only [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rcases lt_trichotomy i j with h|h|h
  · simp [h, not_lt_of_gt h]
  · subst j; simpa using h0 i i
  · simp [h, not_lt_of_gt h]

namespace Wave
variable {G : Type} [Fintype G] [AddCommGroup G] {n : ℕ} (W : Wave G)

theorem lift_covers {p f : Cube n → ℝ} (hp : 0 ≤ p) (h : p ≤ f) :
    Covers W.axis (W.lift n p) (fun x => 101/100 * W.lift n f x) := by
  have hl : W.lift n p ≤ W.lift n f := by
    have hs := W.lift_nonneg (sub_nonneg.mpr h)
    rw [map_sub] at hs
    exact sub_nonneg.mp hs
  intro x
  have hn : 0 ≤ W.lift n p x := W.lift_nonneg hp x
  refine ⟨by linarith [hl x], fun i => ?_, fun i j => ?_⟩
  · linarith [hl x, W.lift_step hp x i]
  · linarith [hl x, W.lift_step hp x i, W.lift_step hp (x + W.axis i) j]

theorem localize (f : Cube n → ℝ) (t : ℝ) (ht : 0 < t) :
    ∃ k : Sites G n → ℝ, (∀ x, k x = 0 ∨ k x = 1) ∧
    t * (∑ x, (1 - k x)) ≤ 101/100 * Fintype.card (Sites G n) * mass f ∧
    (∑ x, ∑ i, (W.T x f i * k x)^2) ≤ t / 2 * Fintype.card (Sites G n) * mass f := by
  classical
  let u (z : Cube n) := max (f z) 0
  let v (z : Cube n) := max (-f z) 0
  let p (z : Cube n) := |f z|
  have hu : 0 ≤ u := fun _ => le_max_right _ _
  have hv : 0 ≤ v := fun _ => le_max_right _ _
  have ha : u ≤ p := fun z => max_le (le_abs_self _) (abs_nonneg _)
  have hb : v ≤ p := fun z => max_le (neg_le_abs _) (abs_nonneg _)
  have hadd : u+v=p := by
    ext z; simp only [Pi.add_apply, u, v, p, abs_eq_max_neg, max_def]; split_ifs <;> linarith
  have hsub : u-v=f := by
    ext z; simp only [Pi.sub_apply, u, v, max_def]; split_ifs <;> linarith
  obtain ⟨bad, g, hl, hg, he⟩ := exceptional W.axis W.δpos ht
    (W.lift_nonneg hu) (W.lift_nonneg hv) (W.lift_covers hu ha) (W.lift_covers hv hb)
  let k (x : Sites G n) : ℝ := if bad x then 0 else 1
  refine ⟨k, fun x => by unfold k; split <;> simp, ?_, ?_⟩
  · have hk (x) : 1 - k x = if bad x then (1:ℝ) else 0 := by unfold k; split <;> norm_num
    simp_rw [hk]
    rw [← mul_sum, W.lift_sum, ← mul_assoc] at hl
    exact hl
  · have hh : W.lift n u - W.lift n v = W.lift n f := by rw [← map_sub, hsub]
    rw [hh] at he
    have hp : ∀ x, W.lift n u x + W.lift n v x = W.lift n p x :=
      fun x => congrFun ((map_add (W.lift n) u v).symm.trans (congrArg (W.lift n) hadd)) x
    simp_rw [hp, W.lift_sum] at hg
    have hpt (x : Sites G n) (e : Pair n) : (W.T x f e * k x)^2 ≤
        diff (W.axis e.1.1) (diff (W.axis e.1.2) (solve W.axis W.δpos g)) x ^ 2 := by
      by_cases hx : bad x
      · simpa [k, hx] using sq_nonneg
          (diff (W.axis e.1.1) (diff (W.axis e.1.2) (solve W.axis W.δpos g)) x)
      · have ho : W.orient x e ^ 2 = 1 := by rw [← sq_abs, abs_orient, one_pow]
        simp only [k, hx, ↓reduceIte, mul_one, T, LinearMap.comp_apply, test_apply, he x hx,
          mul_pow, ho, one_mul, le_refl]
    have hj := sum_le_sum (s := univ) fun x _ =>
      sum_le_sum (s := univ) fun e _ => hpt x e
    have hz := pair_energy W.axis W.δpos g
    change ∑ x, g x ^ 2 ≤ t * ((Fintype.card (Sites G n) : ℝ) * mass f) at hg
    linarith

def transform (n : ℕ) : Transform (products n) (Sites G n) where
  T := W.T
  gamma := W.gamma
  gamma_le := W.gamma_lower
  const := W.T_const
  signal := W.T_cap
  signalSum := W.T_sum
  off := W.T_off
  diag := W.diagonal_cost
  localize := W.localize

end Wave
end CutQueryComplexity.Rigidity
