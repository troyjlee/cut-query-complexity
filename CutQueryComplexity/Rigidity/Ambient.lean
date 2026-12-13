import CutQueryComplexity.Rigidity.Restriction
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Rademacher products in an ambient L¹ space

Averaging over the fibres of the joint sign vector sends a subspace of
the original L¹ space to a subspace of at most the same dimension on
the cube. It contracts the error in approximating any sign function.
-/

set_option autoImplicit false
noncomputable section
namespace CutQueryComplexity.Rigidity
open MeasureTheory Matrix Finset
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω) (σ : Ω → Cube n)

/-- Average on each sign fibre, normalized for a uniform joint law. -/
def fibreMean : (Ω →₁[μ] ℝ) →ₗ[ℝ] (Cube n → ℝ) where
  toFun f z := Fintype.card (Cube n) * ∫ x in {x | σ x = z}, f x ∂μ
  map_add' f g := by
    funext z
    simp only [Pi.add_apply]
    rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add f g))]
    simp only [Pi.add_apply]
    rw [integral_add (L1.integrable_coeFn f).integrableOn
      (L1.integrable_coeFn g).integrableOn, mul_add]
  map_smul' c f := by
    funext z
    rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c f))]
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, integral_const_mul]
    ring

variable [IsProbabilityMeasure μ]

theorem fibreMean_error
    (hm : ∀ z, MeasurableSet {x | σ x = z})
    (hu : ∀ z, μ.real {x | σ x = z} = (Fintype.card (Cube n) : ℝ)⁻¹)
    (g : Cube n → ℝ) (f : Ω →₁[μ] ℝ) :
    mass (g - fibreMean μ σ f) ≤ ∫ x, |g (σ x) - f x| ∂μ := by
  classical
  let F (z : Cube n) := {x | σ x = z}
  let h (z : Cube n) := (F z).indicator (fun x => |g z - f x|)
  have hh (z : Cube n) : Integrable (h z) μ :=
    (((integrable_const _).sub (L1.integrable_coeFn f)).abs).indicator (hm z)
  have he (x : Ω) : ∑ z, h z x = |g (σ x) - f x| := by
    rw [sum_eq_single (σ x)]
    · simp [h, F]
    · intro z _ hz
      simp [h, F, Ne.symm hz]
    · simp
  let N : ℝ := Fintype.card (Cube n)
  have hN : 0 < N := by unfold N; positivity
  have hz (z : Cube n) :
      |(g - fibreMean μ σ f) z| ≤ N * ∫ x, h z x ∂μ := by
    have h1 : (g - fibreMean μ σ f) z = N * ∫ x in F z, g z - f x ∂μ := by
      rw [integral_sub (integrable_const _) (L1.integrable_coeFn f).integrableOn,
        setIntegral_const, show μ.real (F z) = N⁻¹ from hu z, smul_eq_mul,
        mul_sub, ← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
      rfl
    rw [h1, abs_mul, abs_of_pos hN]
    unfold h
    rw [integral_indicator (hm z)]
    apply mul_le_mul_of_nonneg_left _ hN.le
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (μ := μ.restrict (F z)) (fun x => g z - f x)
  have ha := sum_le_sum (s := univ) fun z _ => hz z
  rw [← mul_sum, ← integral_finsetSum univ (fun z _ => hh z)] at ha
  simp_rw [he] at ha
  unfold mass
  rw [div_le_iff₀ hN, mul_comm]
  exact ha

/-- For a uniform joint sign vector on an arbitrary probability space,
a common r-dimensional L¹ subspace pays at least (m-r)/12 total error
on any m distinct quadratic products. -/
theorem rademacher_L1 {E : Type} [Fintype E] (p : E ↪ Pair n)
    (hm : ∀ z, MeasurableSet {x | σ x = z})
    (hu : ∀ z, μ.real {x | σ x = z} = (Fintype.card (Cube n) : ℝ)⁻¹)
    (V : Submodule ℝ (Ω →₁[μ] ℝ)) [FiniteDimensional ℝ V] (a : E → V) :
    (Fintype.card E : ℝ) - Module.finrank ℝ V ≤
      12 * ∑ i, ∫ x, |products n (σ x) (p i) - (a i).val x| ∂μ := by
  let P := (fibreMean μ σ).comp V.subtype
  let A := Matrix.of fun z i => P (a i) z
  have hr : A.rank ≤ Module.finrank ℝ V := by
    rw [rank_eq_finrank_span_cols]
    apply le_trans _ (LinearMap.finrank_range_le P)
    apply Submodule.finrank_mono
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact ⟨a i,rfl⟩
  have hl := rank_deficit p A (fun _ => 0)
  rw [show (Matrix.of fun z i => A z i - 0) = A by ext; simp] at hl
  refine (sub_le_sub_left (Nat.cast_le.mpr hr) _).trans (hl.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact sum_le_sum fun i _ => fibreMean_error μ σ hm hu ((products n).col (p i)) (a i).val

end CutQueryComplexity.Rigidity
