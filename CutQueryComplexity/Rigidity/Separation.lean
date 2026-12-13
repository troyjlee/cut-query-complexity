import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Rank
import CutQueryComplexity.Rigidity.Main

/-! # Two finite separation arguments for query lower bounds -/

set_option autoImplicit false
noncomputable section
namespace CutQueryComplexity.Rigidity
open Finset Matrix

variable {E I : Type} [Fintype E]

/-- A finite family outside a subspace, together with its convex hull,
admits a strictly positive linear functional vanishing on the subspace. -/
theorem separate (U : Submodule ℝ (E → ℝ)) {K V : Set (E → ℝ)}
    (hK : Convex ℝ K) (hdis : ∀ u ∈ U, u ∉ K) (hf : V.Finite) (hv : V ⊆ K) :
    ∃ h : E → ℝ, (∀ u ∈ U, u ⬝ᵥ h = 0) ∧ ∀ v ∈ V, 0 < v ⬝ᵥ h := by
  classical
  have hd : Disjoint (U : Set (E → ℝ)) (convexHull ℝ V) :=
    Set.disjoint_left.mpr fun _ hu hx => hdis _ hu (convexHull_min hv hK hx)
  obtain ⟨F, a, b, hU, hab, hV⟩ := geometric_hahn_banach_closed_compact
    U.convex U.closed_of_finiteDimensional (convex_convexHull ℝ V)
    (hf.isCompact_convexHull ℝ) hd
  let h (i : E) := F (Pi.single i (1:ℝ))
  have repr (v : E → ℝ) : v ⬝ᵥ h = F v := by
    have hh : (∑ i, v i • (Pi.single i (1:ℝ) : E → ℝ)) = v := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      _ = F (∑ i, v i • (Pi.single i (1:ℝ) : E → ℝ)) := by
        simp [dotProduct, h, map_sum]
      _ = _ := by rw [hh]
  refine ⟨h, fun u hu => ?_, fun v hv' => ?_⟩
  · rw [repr]
    by_contra hn
    have hz := hU _ (U.smul_mem (a/F u) hu)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn] at hz
    exact lt_irrefl _ hz
  · rw [repr]
    have ha := hU _ U.zero_mem
    rw [map_zero] at ha
    exact ha.trans (hab.trans (hV _ (subset_convexHull ℝ _ hv')))

theorem rank_of_rows {Z : Type} [Fintype Z] (A : Matrix Z E ℝ)
    (U : Submodule ℝ (E → ℝ)) (hu : ∀ z, A.row z ∈ U) :
    A.rank ≤ Module.finrank ℝ U := by
  rw [rank_eq_finrank_span_row]
  exact Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr hu))

/-- Extract an annihilator with strict coordinate bounds from a missed
closed L1 ball. The radius is positive, so no normalization at zero occurs. -/
theorem ball_witness (U : Submodule ℝ (E → ℝ)) (s : E → ℝ) {r : ℝ} (hr : 0 < r)
    (hfar : ∀ u ∈ U, r < ∑ e, |s e - u e|) :
    ∃ h : E → ℝ, (∀ u ∈ U, u ⬝ᵥ h = 0) ∧ (∀ e, |h e| < 1) ∧ s ⬝ᵥ h = r := by
  classical
  let K : Set (E → ℝ) := {u | ∑ e, |s e - u e| ≤ r}
  have hK : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    change ∑ e, |s e - x e| ≤ r at hx
    change ∑ e, |s e - y e| ≤ r at hy
    change ∑ e, |s e - (a*x e + b*y e)| ≤ r
    calc
      _ ≤ ∑ e, (a*|s e-x e| + b*|s e-y e|) := by
        refine sum_le_sum fun i _ => ?_
        have he : s i-(a*x i+b*y i)=a*(s i-x i)+b*(s i-y i) := by
          linear_combination -s i * hab
        rw [he]
        exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha,
          abs_of_nonneg hb])
      _ ≤ r := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
          congrArg (fun t : ℝ => t*r) hab]
  let pts (q : ℝ) (i : E) := s + Pi.single i q
  have hm (q : ℝ) (hq : |q| ≤ r) : Set.range (pts q) ⊆ K := by
    rintro _ ⟨i,rfl⟩
    change ∑ j, |s j - (s j + (Pi.single i q : E → ℝ) j)| ≤ r
    simpa [Pi.single_apply, apply_ite abs] using hq
  have hs : s ∈ K := by simp [K, hr.le]
  obtain ⟨g,hg,hp⟩ := separate U hK (fun u hu => (hfar u hu).not_ge)
    (((Set.finite_range (pts r)).union (Set.finite_range (pts (-r)))).insert s)
    (Set.insert_subset hs (Set.union_subset (hm _ (abs_of_pos hr).le)
      (hm _ (by rw [abs_neg, abs_of_pos hr]))))
  have hD := hp s (Set.mem_insert _ _)
  refine ⟨(r/(s ⬝ᵥ g)) • g, ?_, ?_, ?_⟩
  · intro u hu
    rw [dotProduct_smul, hg u hu, smul_zero]
  · intro i
    have h₁ := hp (pts r i) (Set.mem_insert_of_mem _ (Or.inl ⟨i,rfl⟩))
    have h₂ := hp (pts (-r) i) (Set.mem_insert_of_mem _ (Or.inr ⟨i,rfl⟩))
    unfold pts at h₁ h₂
    rw [add_dotProduct, single_dotProduct] at h₁ h₂
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, abs_lt]
    exact ⟨(lt_div_iff₀ hD).mpr (by linarith), (div_lt_iff₀ hD).mpr (by linarith)⟩
  · rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hD.ne']

end CutQueryComplexity.Rigidity
