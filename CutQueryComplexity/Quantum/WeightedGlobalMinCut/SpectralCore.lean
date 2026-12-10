import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

set_option autoImplicit false

/-! # The spectral core of the residual estimate (plan, step 6)

Abstract linear algebra in a finite-dimensional real inner product space `E` with a symmetric
operator `T`, in coordinates of an orthonormal eigenbasis (`ecoord`, `eproj`).

* `core_estimate`: **the projected-error estimate.** If every eigenvalue lies in `[−1, 1]` and the
  subspace `K` captures every vector of the `|λ| ≥ 2γ` eigenspace up to relative error `ξ`, then
  with `v = z − P_K z`,
  `|⟨v, T v⟩| ≤ (4γ / (1 − 2γ)) ⟨z, (I − T) z⟩ + (4γ + 1) ξ² ‖z‖²` for every `z`. The large part
  of `v` is at most `ξ ‖z‖` (by self-adjointness of the two projections); on the small eigenvalues
  `I − T ≥ (1 − 2γ)`, which bounds the small part of `v` by the quadratic form of `I − T`, not by
  `‖z‖`. This is what keeps small cuts accurate.
* `estimator_sub`: the estimate `‖z‖² − 2⟨z, T P z⟩ + ⟨P z, T P z⟩` of `⟨z, (I − T) z⟩` errs by
  exactly `⟨v, T v⟩`.
* `capture_of_power`: **power iteration captures the large eigenspace.** If the test vectors
  `ω_c` have norm at most `M` and the coordinate matrix `Z_{a,b} = ⟨u_a, ω_{e b}⟩` on the
  `|λ| > γ` eigenvectors satisfies `‖Z x‖² ≥ μ² ‖x‖²`, the span of the `T^t ω_c` captures the
  `|λ| ≥ 2γ` eigenspace up to `2^{-t} √r M / μ`, `r` the number of `|λ| > γ` eigenvalues.
-/

open scoped RealInnerProductSpace

namespace CutQueryComplexity.Quantum.WeightedGlobalMinCut

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) {d : ℕ} (hd : Module.finrank ℝ E = d)

/-- Eigen-coordinates. -/
def ecoord (z : E) (a : Fin d) : ℝ := ⟪hT.eigenvectorBasis hd a, z⟫

/-- Partial sums of eigen-components. -/
def eproj (S : Finset (Fin d)) (z : E) : E :=
  ∑ a ∈ S, ecoord hT hd z a • hT.eigenvectorBasis hd a

theorem inner_eq_sum (x y : E) : ⟪x, y⟫ = ∑ a, ecoord hT hd x a * ecoord hT hd y a := by
  rw [← (hT.eigenvectorBasis hd).sum_inner_mul_inner x y]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [ecoord, real_inner_comm]

theorem norm_sq_eq_sum (x : E) : ‖x‖ ^ 2 = ∑ a, ecoord hT hd x a ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum hT hd]
  simp [sq]

theorem ecoord_T (z : E) (a : Fin d) :
    ecoord hT hd (T z) a = hT.eigenvalues hd a * ecoord hT hd z a := by
  rw [ecoord, ← hT, hT.apply_eigenvectorBasis, real_inner_smul_left]
  rfl

theorem ecoord_eproj (S : Finset (Fin d)) (z : E) (a : Fin d) :
    ecoord hT hd (eproj hT hd S z) a = if a ∈ S then ecoord hT hd z a else 0 := by
  rw [ecoord, eproj, inner_sum]
  simp only [real_inner_smul_right, orthonormal_iff_ite.mp (hT.eigenvectorBasis hd).orthonormal]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]

theorem inner_T_eq_sum (z : E) :
    ⟪z, T z⟫ = ∑ a, hT.eigenvalues hd a * ecoord hT hd z a ^ 2 := by
  rw [inner_eq_sum hT hd]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ecoord_T]; ring

theorem ext_ecoord {x y : E} (h : ∀ a, ecoord hT hd x a = ecoord hT hd y a) : x = y := by
  rw [← (hT.eigenvectorBasis hd).sum_repr x, ← (hT.eigenvectorBasis hd).sum_repr y]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply]
  have := h a
  simp only [ecoord] at this
  rw [this]

theorem ecoord_add (x y : E) (a : Fin d) :
    ecoord hT hd (x + y) a = ecoord hT hd x a + ecoord hT hd y a := inner_add_right _ _ _

theorem ecoord_sub (x y : E) (a : Fin d) :
    ecoord hT hd (x - y) a = ecoord hT hd x a - ecoord hT hd y a := inner_sub_right _ _ _

theorem eproj_eproj (S : Finset (Fin d)) (z : E) :
    eproj hT hd S (eproj hT hd S z) = eproj hT hd S z := by
  refine ext_ecoord hT hd fun a => ?_
  rw [ecoord_eproj, ecoord_eproj]
  split_ifs <;> rfl

theorem norm_sq_eproj (S : Finset (Fin d)) (z : E) :
    ‖eproj hT hd S z‖ ^ 2 = ∑ a ∈ S, ecoord hT hd z a ^ 2 := by
  rw [norm_sq_eq_sum hT hd]
  calc ∑ a, ecoord hT hd (eproj hT hd S z) a ^ 2
      = ∑ a, (if a ∈ S then ecoord hT hd z a ^ 2 else 0) :=
        Finset.sum_congr rfl fun a _ => by rw [ecoord_eproj]; split_ifs <;> simp
    _ = ∑ a ∈ S, ecoord hT hd z a ^ 2 := by rw [Finset.sum_ite_mem, Finset.univ_inter]

theorem norm_eproj_le (S : Finset (Fin d)) (z : E) : ‖eproj hT hd S z‖ ≤ ‖z‖ := by
  have h1 := norm_sq_eproj hT hd S z
  have h2 := norm_sq_eq_sum hT hd z
  have : ∑ a ∈ S, ecoord hT hd z a ^ 2 ≤ ∑ a, ecoord hT hd z a ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [h1, h2]; exact this)

theorem eproj_add_compl (S : Finset (Fin d)) (z : E) :
    eproj hT hd S z + eproj hT hd Sᶜ z = z := by
  refine ext_ecoord hT hd fun a => ?_
  rw [ecoord_add, ecoord_eproj, ecoord_eproj]
  by_cases ha : a ∈ S <;> simp [ha]

omit [FiniteDimensional ℝ E] in
/-- A projection does not lengthen the distance from a vector to its projection. -/
theorem norm_sub_starProjection_le (K : Submodule ℝ E) [K.HasOrthogonalProjection] (x : E) :
    ‖x - K.starProjection x‖ ≤ ‖x‖ := by
  have h := norm_sub_sq_eq_norm_sq_add_norm_sq_real (x := x) (y := K.starProjection x)
  have horth : ⟪K.starProjection x, x - K.starProjection x⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem K x)
      (Submodule.sub_starProjection_mem_orthogonal x)
  have hpy : ‖x‖ ^ 2 = ‖K.starProjection x‖ ^ 2 + ‖x - K.starProjection x‖ ^ 2 := by
    have := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
    rw [add_sub_cancel] at this
    rw [sq, sq, sq]; exact this
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖K.starProjection x‖])

/-- The eigen-indices with `|λ| ≥ 2γ`. -/
def bigSet (γ : ℝ) : Finset (Fin d) := Finset.univ.filter fun a => 2 * γ ≤ |hT.eigenvalues hd a|

/-- **The core estimate.** Let `T` be symmetric with eigenvalues in `[−1, 1]`, and let the
subspace `K` capture every vector of the `|λ| ≥ 2γ` eigenspace up to relative error `ξ`. Then
for every `z`, with `v = z − P_K z`,
`|⟨v, T v⟩| ≤ (4γ / (1 − 2γ)) ⟨z, (I − T) z⟩ + (4γ + 1) ξ² ‖z‖²`. -/
theorem core_estimate (K : Submodule ℝ E) [K.HasOrthogonalProjection] {γ ξ : ℝ} (hγ : 0 < γ)
    (hγ1 : 2 * γ < 1) (hξ : 0 ≤ ξ) (hev : ∀ a, |hT.eigenvalues hd a| ≤ 1)
    (hcap : ∀ z, ‖eproj hT hd (bigSet hT hd γ) z - K.starProjection (eproj hT hd (bigSet hT hd γ) z)‖ ≤
      ξ * ‖eproj hT hd (bigSet hT hd γ) z‖) (z : E) :
    |⟪z - K.starProjection z, T (z - K.starProjection z)⟫| ≤
      4 * γ / (1 - 2 * γ) * (‖z‖ ^ 2 - ⟪z, T z⟫) + (4 * γ + 1) * ξ ^ 2 * ‖z‖ ^ 2 := by
  set P := K.starProjection
  set Bg := bigSet hT hd γ
  set v := z - P z with hv
  set y := eproj hT hd Bg v with hy
  -- (1) the big part of `v` is small
  have hy1 : ‖y‖ ≤ ξ * ‖z‖ := by
    have hyy : ‖y‖ ^ 2 = ⟪y, v⟫ := by
      rw [hy, norm_sq_eproj hT hd, inner_eq_sum hT hd]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => a ∈ Bg)]
      have h0 : ∑ a ∈ Finset.univ.filter (fun a => a ∉ Bg),
          ecoord hT hd (eproj hT hd Bg v) a * ecoord hT hd v a = 0 :=
        Finset.sum_eq_zero fun a ha => by
          rw [ecoord_eproj, ite_eq_right (Finset.mem_filter.mp ha).2, zero_mul]
      rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [ecoord_eproj, ite_eq_left ha]; ring
    have hyv : ⟪y, v⟫ = ⟪y - P y, z⟫ := by
      rw [hv, inner_sub_right, inner_sub_left, Submodule.inner_starProjection_left_eq_right]
    have hcy : ‖y - P y‖ ≤ ξ * ‖y‖ := hcap v
    have h2 : ‖y‖ ^ 2 ≤ ξ * ‖y‖ * ‖z‖ := by
      rw [hyy, hyv]
      calc ⟪y - P y, z⟫ ≤ ‖y - P y‖ * ‖z‖ := real_inner_le_norm _ _
        _ ≤ ξ * ‖y‖ * ‖z‖ := mul_le_mul_of_nonneg_right hcy (norm_nonneg _)
    rcases (norm_nonneg y).lt_or_eq with hpos | hzero
    · nlinarith
    · rw [← hzero]; positivity
  -- (2) split the quadratic form of `v`
  have hsplit : ⟪v, T v⟫ = ∑ a ∈ Bg, hT.eigenvalues hd a * ecoord hT hd v a ^ 2 +
      ∑ a ∈ Bgᶜ, hT.eigenvalues hd a * ecoord hT hd v a ^ 2 := by
    rw [inner_T_eq_sum hT hd, ← Finset.sum_add_sum_compl Bg]
  have hbig : |∑ a ∈ Bg, hT.eigenvalues hd a * ecoord hT hd v a ^ 2| ≤ ‖y‖ ^ 2 := by
    rw [hy, norm_sq_eproj hT hd]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_mul, abs_of_nonneg (sq_nonneg (ecoord hT hd v a))]
    exact mul_le_of_le_one_left (sq_nonneg _) (hev a)
  have hsmall : |∑ a ∈ Bgᶜ, hT.eigenvalues hd a * ecoord hT hd v a ^ 2| ≤ 2 * γ * ‖v‖ ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a ∈ Bgᶜ, |hT.eigenvalues hd a * ecoord hT hd v a ^ 2|
        ≤ ∑ a ∈ Bgᶜ, 2 * γ * ecoord hT hd v a ^ 2 := Finset.sum_le_sum fun a ha => by
          rw [abs_mul, abs_of_nonneg (sq_nonneg (ecoord hT hd v a))]
          have : |hT.eigenvalues hd a| < 2 * γ := by
            have := Finset.mem_compl.mp ha
            simp only [Bg, bigSet, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
            exact this
          exact mul_le_mul_of_nonneg_right this.le (sq_nonneg _)
      _ ≤ ∑ a, 2 * γ * ecoord hT hd v a ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ => by positivity
      _ = 2 * γ * ‖v‖ ^ 2 := by rw [← Finset.mul_sum, norm_sq_eq_sum hT hd]
  -- (3) the length of `v`
  set Q := ‖z‖ ^ 2 - ⟪z, T z⟫ with hQ
  have hQsum : Q = ∑ a, (1 - hT.eigenvalues hd a) * ecoord hT hd z a ^ 2 := by
    rw [hQ, norm_sq_eq_sum hT hd, inner_T_eq_sum hT hd, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hC : ‖eproj hT hd Bgᶜ z‖ ^ 2 ≤ Q / (1 - 2 * γ) := by
    rw [norm_sq_eproj hT hd, le_div_iff₀ (by linarith), hQsum]
    calc (∑ a ∈ Bgᶜ, ecoord hT hd z a ^ 2) * (1 - 2 * γ)
        = ∑ a ∈ Bgᶜ, (1 - 2 * γ) * ecoord hT hd z a ^ 2 := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
      _ ≤ ∑ a ∈ Bgᶜ, (1 - hT.eigenvalues hd a) * ecoord hT hd z a ^ 2 :=
          Finset.sum_le_sum fun a ha => by
            have : |hT.eigenvalues hd a| < 2 * γ := by
              have := Finset.mem_compl.mp ha
              simp only [Bg, bigSet, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
              exact this
            have := (abs_lt.mp this).2
            exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ ∑ a, (1 - hT.eigenvalues hd a) * ecoord hT hd z a ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ =>
            mul_nonneg (by linarith [(abs_le.mp (hev a)).2]) (sq_nonneg _)
  have hvle : ‖v‖ ≤ ξ * ‖z‖ + ‖eproj hT hd Bgᶜ z‖ := by
    have hdec : v = (eproj hT hd Bg z - P (eproj hT hd Bg z)) +
        (eproj hT hd Bgᶜ z - P (eproj hT hd Bgᶜ z)) := by
      have := eproj_add_compl hT hd Bg z
      rw [hv]
      conv_lhs => rw [← this]
      rw [map_add]; abel
    rw [hdec]
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_sub_starProjection_le K _))
    exact (hcap z).trans (mul_le_mul_of_nonneg_left (norm_eproj_le hT hd Bg z) hξ)
  have hv2 : ‖v‖ ^ 2 ≤ 2 * ξ ^ 2 * ‖z‖ ^ 2 + 2 * (Q / (1 - 2 * γ)) := by
    have h1 : ‖v‖ ^ 2 ≤ (ξ * ‖z‖ + ‖eproj hT hd Bgᶜ z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hvle 2
    nlinarith [sq_nonneg (ξ * ‖z‖ - ‖eproj hT hd Bgᶜ z‖)]
  -- (4) combine
  rw [hsplit]
  have hQ0 : 0 ≤ Q := by
    rw [hQsum]
    exact Finset.sum_nonneg fun a _ =>
      mul_nonneg (by linarith [(abs_le.mp (hev a)).2]) (sq_nonneg _)
  calc |∑ a ∈ Bg, hT.eigenvalues hd a * ecoord hT hd v a ^ 2 +
        ∑ a ∈ Bgᶜ, hT.eigenvalues hd a * ecoord hT hd v a ^ 2|
      ≤ ‖y‖ ^ 2 + 2 * γ * ‖v‖ ^ 2 := (abs_add_le _ _).trans (add_le_add hbig hsmall)
    _ ≤ (ξ * ‖z‖) ^ 2 + 2 * γ * (2 * ξ ^ 2 * ‖z‖ ^ 2 + 2 * (Q / (1 - 2 * γ))) := by
        gcongr
    _ = 4 * γ / (1 - 2 * γ) * Q + (4 * γ + 1) * ξ ^ 2 * ‖z‖ ^ 2 := by
        field_simp
        ring

omit [FiniteDimensional ℝ E] in
include hT in
/-- **The estimator identity**: `‖z‖² − 2⟨z, T P z⟩ + ⟨P z, T P z⟩ − ⟨z, (I − T) z⟩ = ⟨v, T v⟩`. -/
theorem estimator_sub (K : Submodule ℝ E) [K.HasOrthogonalProjection] (z : E) :
    (‖z‖ ^ 2 - 2 * ⟪z, T (K.starProjection z)⟫ +
        ⟪K.starProjection z, T (K.starProjection z)⟫) - (‖z‖ ^ 2 - ⟪z, T z⟫) =
      ⟪z - K.starProjection z, T (z - K.starProjection z)⟫ := by
  have hs : ⟪K.starProjection z, T z⟫ = ⟪z, T (K.starProjection z)⟫ := by
    rw [← hT, real_inner_comm]
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hs]
  ring

theorem ecoord_pow (t : ℕ) (x : E) (a : Fin d) :
    ecoord hT hd ((T ^ t) x) a = hT.eigenvalues hd a ^ t * ecoord hT hd x a := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [pow_succ', Module.End.mul_apply, ecoord_T, ih]
      ring

theorem ecoord_smul (c : ℝ) (x : E) (a : Fin d) :
    ecoord hT hd (c • x) a = c * ecoord hT hd x a := inner_smul_right _ _ _

theorem ecoord_sum {ι : Type*} (s : Finset ι) (f : ι → E) (a : Fin d) :
    ecoord hT hd (∑ i ∈ s, f i) a = ∑ i ∈ s, ecoord hT hd (f i) a := inner_sum _ _ _

omit [FiniteDimensional ℝ E] in
/-- Distance to the projection is at most the distance to any point of the subspace. -/
theorem norm_sub_starProjection_le_of_mem (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (q : E) {y : E} (hy : y ∈ K) : ‖q - K.starProjection q‖ ≤ ‖q - y‖ := by
  have horth : ⟪q - K.starProjection q, K.starProjection q - y⟫ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (K.sub_mem (Submodule.starProjection_apply_mem K q) hy)
      (Submodule.sub_starProjection_mem_orthogonal q)
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  have he : q - K.starProjection q + (K.starProjection q - y) = q - y := by abel
  rw [he] at h
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖K.starProjection q - y‖])

/-- The eigen-indices with `|λ| > γ`. -/
def midSet (γ : ℝ) : Finset (Fin d) := Finset.univ.filter fun a => γ < |hT.eigenvalues hd a|

theorem bigSet_subset_midSet {γ : ℝ} (hγ : 0 < γ) : bigSet hT hd γ ⊆ midSet hT hd γ := by
  intro a ha
  simp only [bigSet, midSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  linarith

/-- **Power iteration captures the large eigenspace.** Let `ω_c` (`c < ℓ`) be test vectors of
norm at most `M`, and suppose some `r = |{|λ| > γ}|` of them, through an injection `e`, have a
coordinate matrix `Z_{a,b} = ⟨u_a, ω_{e b}⟩` on the `|λ| > γ` eigenvectors with
`‖Z x‖² ≥ μ² ‖x‖²`. Then the span `K` of the vectors `T^t ω_c` captures every vector of the
`|λ| ≥ 2γ` eigenspace up to relative error `2^{-t} √r M / μ`. -/
theorem capture_of_power {ℓ : ℕ} (ω : Fin ℓ → E) (t : ℕ) {γ μ M : ℝ} (hγ : 0 < γ) (hμ : 0 < μ)
    (hM0 : 0 ≤ M) (hM : ∀ c, ‖ω c‖ ≤ M) (e : midSet hT hd γ → Fin ℓ) 
    (hZ : ∀ x : midSet hT hd γ → ℝ, μ ^ 2 * ∑ b, x b ^ 2 ≤
      ∑ a : midSet hT hd γ, (∑ b, ecoord hT hd (ω (e b)) a * x b) ^ 2)
    [(Submodule.span ℝ (Set.range fun c => (T ^ t) (ω c))).HasOrthogonalProjection] (p : E) :
    ‖eproj hT hd (bigSet hT hd γ) p -
        (Submodule.span ℝ (Set.range fun c => (T ^ t) (ω c))).starProjection
          (eproj hT hd (bigSet hT hd γ) p)‖ ≤
      (1 / 2) ^ t * Real.sqrt (midSet hT hd γ).card * M / μ *
        ‖eproj hT hd (bigSet hT hd γ) p‖ := by
  classical
  set K := Submodule.span ℝ (Set.range fun c => (T ^ t) (ω c))
  set q := eproj hT hd (bigSet hT hd γ) p with hq
  have hBgBm := bigSet_subset_midSet hT hd hγ
  have hevne : ∀ a ∈ (midSet hT hd γ), hT.eigenvalues hd a ≠ 0 := fun a ha h => by
    simp only [midSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [h, abs_zero] at ha; linarith
  -- the coordinate map `Z` is invertible
  let Zlin : ((midSet hT hd γ) → ℝ) →ₗ[ℝ] ((midSet hT hd γ) → ℝ) :=
    { toFun := fun x a => ∑ b, ecoord hT hd (ω (e b)) a * x b
      map_add' := fun x y => by
        funext a; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        funext a; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring }
  have hinj : Function.Injective Zlin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h := hZ x
    have h0 : ∑ a : (midSet hT hd γ), (∑ b, ecoord hT hd (ω (e b)) a * x b) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      have := congrFun hx a
      simp only [Zlin, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
      rw [this]; ring
    rw [h0] at h
    have hs : ∑ b, x b ^ 2 = 0 := by
      have := Finset.sum_nonneg (fun b (_ : b ∈ Finset.univ) => sq_nonneg (x b))
      nlinarith [sq_nonneg μ, mul_pos hμ hμ]
    funext b
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg (x b))).mp hs b
      (Finset.mem_univ _)
    simpa using this
  have hsurj : Function.Surjective Zlin := LinearMap.injective_iff_surjective.mp hinj
  -- the target coordinates
  let g : (midSet hT hd γ) → ℝ := fun a => ecoord hT hd q a / hT.eigenvalues hd a ^ t
  obtain ⟨β, hβ⟩ := hsurj g
  have hβg : ∀ a : (midSet hT hd γ), ∑ b, ecoord hT hd (ω (e b)) a * β b = g a := fun a => congrFun hβ a
  have hcoordq : ∀ a, a ∉ (midSet hT hd γ) → ecoord hT hd q a = 0 := fun a ha => by
    rw [hq, ecoord_eproj, ite_eq_right (fun h => ha (hBgBm h))]
  -- the approximant in `K`
  set ωβ := ∑ b, β b • ω (e b) with hωβ
  set y := (T ^ t) ωβ with hy
  have hyK : y ∈ K := by
    rw [hy, hωβ, map_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e b, rfl⟩)
  have hcy : ∀ a, ecoord hT hd y a = hT.eigenvalues hd a ^ t * ∑ b, β b * ecoord hT hd (ω (e b)) a := by
    intro a
    rw [hy, ecoord_pow, hωβ, ecoord_sum]
    simp only [ecoord_smul]
  -- `q - y` lives on the small eigenvalues
  have hdiff : ‖q - y‖ ^ 2 ≤ γ ^ (2 * t) * ‖ωβ‖ ^ 2 := by
    rw [norm_sq_eq_sum hT hd (q - y), norm_sq_eq_sum hT hd ωβ, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [ecoord_sub, hcy]
    by_cases ha : a ∈ (midSet hT hd γ)
    · have := hβg ⟨a, ha⟩
      have h2 : ∑ b, ecoord hT hd (ω (e b)) a * β b =
          ecoord hT hd q a / hT.eigenvalues hd a ^ t := this
      have hsum : ∑ b, β b * ecoord hT hd (ω (e b)) a = ecoord hT hd q a / hT.eigenvalues hd a ^ t := by
        rw [← h2]; exact Finset.sum_congr rfl fun b _ => by ring
      rw [hsum, mul_div_cancel₀ _ (pow_ne_zero _ (hevne a ha)), sub_self]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · rw [hcoordq a ha, zero_sub, neg_sq]
      have hle : |hT.eigenvalues hd a| ≤ γ := by
        simp only [midSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
        exact ha
      have hco : ecoord hT hd ωβ a = ∑ b, β b * ecoord hT hd (ω (e b)) a := by
        rw [hωβ, ecoord_sum]; simp only [ecoord_smul]
      rw [mul_pow, ← hco, ← pow_mul, mul_comm t 2, pow_mul, pow_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs (hT.eigenvalues hd a)]
      exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) hle 2) t
  -- the size of the coefficients
  have hgsum : ∑ a : (midSet hT hd γ), g a ^ 2 ≤ ((2 * γ) ^ (2 * t))⁻¹ * ‖q‖ ^ 2 := by
    calc ∑ a : (midSet hT hd γ), g a ^ 2 ≤ ∑ a : (midSet hT hd γ), ((2 * γ) ^ (2 * t))⁻¹ * ecoord hT hd q a ^ 2 :=
          Finset.sum_le_sum fun a _ => by
            by_cases hab : (a : Fin d) ∈ (bigSet hT hd γ)
            · have h2 : 2 * γ ≤ |hT.eigenvalues hd a| := by
                simp only [bigSet, Finset.mem_filter, Finset.mem_univ, true_and] at hab
                exact hab
              simp only [g, div_pow]
              rw [div_eq_inv_mul]
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              rw [← pow_mul, mul_comm t 2, pow_mul, pow_mul]
              apply inv_anti₀ (by positivity)
              rw [← sq_abs (hT.eigenvalues hd a)]
              exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) h2 2) t
            · have : ecoord hT hd q a = 0 := by rw [hq, ecoord_eproj, ite_eq_right hab]
              simp [g, this]
      _ ≤ ∑ a : Fin d, ((2 * γ) ^ (2 * t))⁻¹ * ecoord hT hd q a ^ 2 := by
          rw [Finset.sum_coe_sort (midSet hT hd γ)
            (fun a => ((2 * γ) ^ (2 * t))⁻¹ * ecoord hT hd q a ^ 2)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun a _ _ => mul_nonneg (by positivity) (sq_nonneg _)
      _ = ((2 * γ) ^ (2 * t))⁻¹ * ‖q‖ ^ 2 := by rw [← Finset.mul_sum, norm_sq_eq_sum hT hd]
  -- the size of the combination
  have hωβ1 : ‖ωβ‖ ≤ M * ∑ b, |β b| := by
    rw [hωβ, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)
  have hcs : (∑ b, |β b|) ^ 2 ≤ (midSet hT hd γ).card * ∑ b, β b ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (midSet hT hd γ))
      (fun _ => (1 : ℝ)) (fun b => |β b|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      nsmul_eq_mul, mul_one, sq_abs] at this
    exact this
  have hωβ2 : ‖ωβ‖ ^ 2 ≤ M ^ 2 * ((midSet hT hd γ).card * ∑ b, β b ^ 2) := by
    have h0 : 0 ≤ ‖ωβ‖ := norm_nonneg _
    calc ‖ωβ‖ ^ 2 ≤ (M * ∑ b, |β b|) ^ 2 := pow_le_pow_left₀ h0 hωβ1 2
      _ = M ^ 2 * (∑ b, |β b|) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
  have hβ2 : μ ^ 2 * ∑ b, β b ^ 2 ≤ ((2 * γ) ^ (2 * t))⁻¹ * ‖q‖ ^ 2 := by
    refine (hZ β).trans (le_trans (le_of_eq ?_) hgsum)
    exact Finset.sum_congr rfl fun a _ => by rw [hβg a]
  -- combine
  have hkey : ‖q - y‖ ^ 2 ≤ ((1 / 2) ^ t * Real.sqrt (midSet hT hd γ).card * M / μ * ‖q‖) ^ 2 := by
    have hr : (0 : ℝ) ≤ (midSet hT hd γ).card := Nat.cast_nonneg _
    have hs : Real.sqrt (midSet hT hd γ).card ^ 2 = (midSet hT hd γ).card := Real.sq_sqrt hr
    have hγ2 : γ ^ (2 * t) * ((2 * γ) ^ (2 * t))⁻¹ = ((1 / 2) ^ t) ^ 2 := by
      rw [← pow_mul, mul_comm t 2, ← div_eq_mul_inv, ← div_pow]
      congr 1; field_simp
    have hsum : ∑ b, β b ^ 2 ≤ ((2 * γ) ^ (2 * t))⁻¹ * ‖q‖ ^ 2 / μ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc ‖q - y‖ ^ 2 ≤ γ ^ (2 * t) * ‖ωβ‖ ^ 2 := hdiff
      _ ≤ γ ^ (2 * t) * (M ^ 2 * ((midSet hT hd γ).card * ∑ b, β b ^ 2)) :=
          mul_le_mul_of_nonneg_left hωβ2 (by positivity)
      _ ≤ γ ^ (2 * t) * (M ^ 2 * ((midSet hT hd γ).card *
            (((2 * γ) ^ (2 * t))⁻¹ * ‖q‖ ^ 2 / μ ^ 2))) := by gcongr
      _ = (γ ^ (2 * t) * ((2 * γ) ^ (2 * t))⁻¹) * (midSet hT hd γ).card * M ^ 2 * ‖q‖ ^ 2 /
            μ ^ 2 := by ring
      _ = ((1 / 2) ^ t * Real.sqrt (midSet hT hd γ).card * M / μ * ‖q‖) ^ 2 := by
          rw [hγ2]; field_simp; rw [hs]; ring
  have hpos : 0 ≤ (1 / 2) ^ t * Real.sqrt (midSet hT hd γ).card * M / μ * ‖q‖ := by positivity
  exact (norm_sub_starProjection_le_of_mem K q hyK).trans
    ((sq_le_sq₀ (norm_nonneg _) hpos).mp hkey)

end

end CutQueryComplexity.Quantum.WeightedGlobalMinCut
