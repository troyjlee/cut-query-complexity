import CutQueryComplexity.Rigidity.Witness
import CutQueryComplexity.MaxCutLowerBound.Projection
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.NhdsWithin

/-! # Rational perturbations of a real kernel vector

Approximate the input to the rational projection, so the resulting
perturbation preserves every equality exactly. -/

set_option autoImplicit false
noncomputable section
namespace CutQueryComplexity.MaxCutLowerBound

open Finset Matrix
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]

theorem rational_kernel (B : Matrix I E ℚ) (hi : LinearIndependent ℚ B)
    (s h : E → ℝ) {r : ℝ}
    (hk : (B.map (fun a => (a : ℝ))) *ᵥ h = 0) (hb : ∀ e, |h e| < 1)
    (hr : r < s ⬝ᵥ h) :
    ∃ y : E → ℚ, B *ᵥ y = 0 ∧ (∀ e, |y e| < 1) ∧ r < s ⬝ᵥ (fun e => (y e : ℝ)) := by
  let P := proj univ B
  let T (v : E → ℝ) (i : E) := v i - ∑ j, (P i j : ℝ) * v j
  have hfix : T h = h := by
    have h0 (k : I) : ∑ j, (B k j : ℝ)*h j = 0 := congrFun hk k
    let C := Bᵀ * (gram univ B)⁻¹
    have hP : P = C * B := by simp [P, proj, C]
    funext i
    have hz : ∑ j, (P i j : ℝ)*h j = 0 := by
      simp only [hP, Matrix.mul_apply, Rat.cast_sum, Rat.cast_mul, sum_mul, mul_assoc]
      rw [sum_comm]
      simp only [← mul_sum, h0, mul_zero, sum_const_zero]
    exact sub_eq_self.mpr hz
  let S : Set (E → ℝ) := {v | r < s ⬝ᵥ T v ∧ ∀ i, |T v i| < 1}
  have hc (i : E) : Continuous (fun v => T v i) := by unfold T; fun_prop
  have ho : IsOpen S := by
    have hc' : Continuous (fun v => s ⬝ᵥ T v) := by
      unfold dotProduct
      exact continuous_finsetSum _ fun i _ => continuous_const.mul (hc i)
    have ho' : IsOpen {v | ∀ i, |T v i| < 1} := by
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt (hc i).abs continuous_const
    exact (isOpen_lt continuous_const hc').inter ho'
  have hm : h ∈ S := by
    change r < s ⬝ᵥ T h ∧ ∀ i, |T h i| < 1
    rw [hfix]; exact ⟨hr,hb⟩
  have hd : DenseRange (fun v : E → ℚ => fun i => (v i : ℝ)) :=
    DenseRange.piMap (f := fun _ : E => fun q : ℚ => (q : ℝ)) (fun _ => Rat.denseRange_cast)
  obtain ⟨_,⟨v,rfl⟩,hv⟩ := Dense.exists_mem_open hd ho ⟨h,hm⟩
  let y := v - P *ᵥ v
  have he : T (fun i => (v i : ℝ)) = fun i => (y i : ℝ) := by
    funext i
    simp [T, y, mulVec, dotProduct, Rat.cast_sum]
  change r < s ⬝ᵥ T (fun i => (v i : ℝ)) ∧ ∀ i, |T (fun i => (v i : ℝ)) i| < 1 at hv
  rw [he] at hv
  refine ⟨y, ?_, fun e => by
    have hy : |(y e : ℝ)| < 1 := hv.2 e
    exact_mod_cast hy, hv.1⟩
  have hp : B * P = B := by
    simpa [P] using mul_proj (isUnit_det_gram_univ hi)
  unfold y
  rw [mulVec_sub, mulVec_mulVec, hp, sub_self]

end CutQueryComplexity.MaxCutLowerBound
