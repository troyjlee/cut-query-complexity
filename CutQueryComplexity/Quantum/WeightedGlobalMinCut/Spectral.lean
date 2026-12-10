import CutQueryComplexity.Quantum.WeightedGlobalMinCut.SpectralHonest

set_option autoImplicit false

/-! # The spectral phase: every residual cut of one layer (plan, step 6)

`spectralPhase n W side k κ H₀` draws a uniform grid matrix `Ω ∈ {0, …, 2^κ − 1}^{n × ℓ}`
(`ℓ = spCols n k`) and runs the deterministic product program `specProg` (exactly
`specBudget n W k κ` products on every answer function). Its output is a function
`f : Finset (Fin n) → ℝ`.

**`spectralPhase_spec`**: for every `G` whose residual `G.w − H₀` on the layer is spread, except
with probability at most `n ℓ / 2^κ`, simultaneously for all shores `X`,
`|f X − residCut X| ≤ (residCut X + 1) / 1000`.

Proof. On honest answers the program computes the degrees, `Y = B^t Ω` and `B Y` exactly
(`eval_specProg_honest`), so `f(X) = ‖z‖² − 2⟨z, B E z⟩ + ⟨E z, B E z⟩` with `E` the projection
onto the span of the columns of `Y` and `z = J₀^{-1} 1_X` (`spEstimate_honest`). By
`estimator_sub` and `qform_zvec`, `f(X) − residCut X = ⟨v, B v⟩`, `v = z − E z`. When the finite-grid
condition holds for the `|λ| > γ` eigenvectors (`gridGood`, failure probability `≤ r n / 2^κ` with
`r ≤ ℓ` by `card_midSet_le`), power iteration captures the `|λ| ≥ 2γ` eigenspace up to
`ξ = 2^{-t} √r · n 2^κ · 4 n ℓ` (`capture_of_power`), and `core_estimate` gives
`|⟨v, B v⟩| ≤ (4γ/(1 − 2γ)) residCut X + (4γ + 1) ξ² ‖z‖²`; the first coefficient is below
`1/1000` for `γ = 10⁻⁵` and the second term is below `1/1000` because `‖z‖² ≤ n 4^σ` and
`2^t ≥ 2^8 n³ ℓ² 2^κ 2^σ` (`err_le`).
-/

open scoped RealInnerProductSpace ENNReal
open CutQueryComplexity.StarContraction2022.Quantum
open CutQueryComplexity.Probability

namespace CutQueryComplexity.Quantum.WeightedGlobalMinCut

noncomputable section

/-! ## The estimator on honest data -/

/-- `f^[m+1] x = f (f^[m] x)`, stated with `m + 1` so that it applies syntactically. -/
theorem iter_succ {α : Type} (f : α → α) (m : ℕ) (x : α) : f^[m + 1] x = f (f^[m] x) :=
  Function.iterate_succ_apply' f m x

/-- The grid column `c` in Euclidean space. -/
def gridLp {n ℓ K : ℕ} (Ω : Fin ℓ → Fin n → Fin K) (c : Fin ℓ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (gridCol Ω c)

theorem gridVec_eq_gridLp {n ℓ K : ℕ} (Ω : Fin ℓ → Fin n → Fin K) (c : Fin ℓ) :
    gridVec Ω c = gridLp Ω c := rfl

theorem toLp_iter {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    ∀ m, WithLp.toLp 2 ((bMul B)^[m] x) = (Matrix.toEuclideanLin B ^ m) (WithLp.toLp 2 x)
  | 0 => by simp
  | m + 1 => by
      rw [Function.iterate_succ_apply', toLp_bMul, toLp_iter B x m, pow_succ',
        Module.End.mul_apply]

theorem toLp_iter_grid {n ℓ K : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (Ω : Fin ℓ → Fin n → Fin K)
    (m : ℕ) (c : Fin ℓ) :
    WithLp.toLp 2 ((bMul B)^[m] (gridCol Ω c)) = (Matrix.toEuclideanLin B ^ m) (gridLp Ω c) :=
  toLp_iter B _ m

theorem norm_gridLp_le {n ℓ κ : ℕ} (Ω : Fin ℓ → Fin n → Fin (2 ^ κ)) (c : Fin ℓ) :
    ‖gridLp Ω c‖ ≤ n * 2 ^ κ :=
  norm_gridCol_le Ω c

/-- The projection estimator `‖z‖² − 2⟨z, T E z⟩ + ⟨E z, T E z⟩` of `⟨z, (I − T) z⟩`, with `E` the
projection onto `K` (generic, so that every use shares one instance path). -/
def estimatorE {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (T : E →ₗ[ℝ] E)
    (K : Submodule ℝ E) [K.HasOrthogonalProjection] (z : E) : ℝ :=
  ‖z‖ ^ 2 - 2 * ⟪z, T (K.starProjection z)⟫ + ⟪K.starProjection z, T (K.starProjection z)⟫

/-- **The estimator from honest data**: when `Z_c = B Y_c`, `spEstimate` is the projection
estimator for `B` and the span of the `Y_c` (written as `V_c`). -/
theorem spEstimate_honest {n ℓ : ℕ} (σ : ℕ) (d : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (Y Z : Fin ℓ → Fin n → ℝ) (hZ : ∀ c, Z c = bMul B (Y c)) (V : Fin ℓ → EuclideanSpace ℝ (Fin n))
    (hV : ∀ c, WithLp.toLp 2 (Y c) = V c) (X : Finset (Fin n)) :
    spEstimate σ d Y Z X =
      estimatorE (Matrix.toEuclideanLin B) (Submodule.span ℝ (Set.range V)) (zvec σ d X) := by
  have hfun : (fun c => WithLp.toLp 2 (Y c)) = V := funext hV
  subst hfun
  set K := Submodule.span ℝ (Set.range fun c => WithLp.toLp 2 (Y c))
  have key : ∀ coef : Fin ℓ → ℝ, ∑ c, coef c • WithLp.toLp 2 (Y c) = K.starProjection (zvec σ d X) →
      ∑ c, coef c • WithLp.toLp 2 (Z c) = Matrix.toEuclideanLin B (K.starProjection (zvec σ d X)) := by
    intro coef h
    rw [← h, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, hZ c, toLp_bMul]
  unfold spEstimate estimatorE
  simp only []
  rw [key _ (Classical.choose_spec ((Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (Submodule.starProjection_apply_mem K (zvec σ d X))))]

/-! ## The error term -/

theorem spIters_pow (n W k κ : ℕ) :
    256 * n ^ 3 * spCols n k ^ 2 * 2 ^ κ * 2 ^ spSigma n W ≤ 2 ^ spIters n W k κ := by
  have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) n
  have h2 := Nat.le_pow_clog (by norm_num : 1 < 2) (spCols n k)
  have h3 : n ^ 3 ≤ 2 ^ (3 * Nat.clog 2 n) := by rw [pow_mul']; exact Nat.pow_le_pow_left h1 3
  have h4 : spCols n k ^ 2 ≤ 2 ^ (2 * Nat.clog 2 (spCols n k)) := by
    rw [pow_mul']; exact Nat.pow_le_pow_left h2 2
  unfold spIters
  rw [pow_add, pow_add, pow_add, pow_add]
  have e : 256 * n ^ 3 * spCols n k ^ 2 * 2 ^ κ * 2 ^ spSigma n W =
      2 ^ κ * 2 ^ spSigma n W * n ^ 3 * spCols n k ^ 2 * 2 ^ 8 := by ring
  rw [e]
  gcongr

/-- **The power-iteration error is below `1/1000`.** -/
theorem err_le {n ℓ κ σ t r : ℕ} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (ht : 256 * n ^ 3 * ℓ ^ 2 * 2 ^ κ * 2 ^ σ ≤ 2 ^ t) (hr : r ≤ ℓ) {zz : ℝ} (hz0 : 0 ≤ zz)
    (hz : zz ≤ n * 4 ^ σ) :
    (4 * spGamma + 1) * ((1 / 2) ^ t * Real.sqrt r * (n * 2 ^ κ) / (1 / (4 * n * ℓ))) ^ 2 * zz ≤
      1 / 1000 := by
  have hA : 256 * (n : ℝ) ^ 3 * ℓ ^ 2 * 2 ^ κ * 2 ^ σ ≤ 2 ^ t := by exact_mod_cast ht
  have h4 : (4 : ℝ) ^ σ = (2 ^ σ) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h4] at hz
  set A : ℝ := 2 ^ t
  set P : ℝ := 2 ^ κ
  set Q : ℝ := 2 ^ σ
  have hA0 : 0 < A := by positivity
  have hP0 : 0 < P := by positivity
  have hQ0 : 0 < Q := by positivity
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hr' : (r : ℝ) ≤ ℓ := by exact_mod_cast hr
  have hγ : 4 * spGamma + 1 ≤ 2 := by norm_num [spGamma]
  have hγ0 : 0 ≤ 4 * spGamma + 1 := by norm_num [spGamma]
  have hξ : ((1 / 2) ^ t * Real.sqrt r * (n * P) / (1 / (4 * n * ℓ))) ^ 2 =
      r * (n * P) ^ 2 * (4 * n * ℓ) ^ 2 / A ^ 2 := by
    have : ((1 : ℝ) / 2) ^ t = 1 / A := by simp [A]
    rw [this, Real.sqrt_eq_rpow]
    have hs : (Real.sqrt r) ^ 2 = r := Real.sq_sqrt (Nat.cast_nonneg r)
    rw [← Real.sqrt_eq_rpow]
    field_simp
    rw [hs]
  rw [hξ]
  have hnum : (4 * spGamma + 1) * (r * (n * P) ^ 2 * (4 * n * ℓ) ^ 2) * zz ≤
      (256 * (n : ℝ) ^ 3 * ℓ ^ 2 * P * Q) ^ 2 / 1000 := by
    calc (4 * spGamma + 1) * (r * (n * P) ^ 2 * (4 * n * ℓ) ^ 2) * zz
        ≤ 2 * (ℓ * (n * P) ^ 2 * (4 * n * ℓ) ^ 2) * (n * Q ^ 2) := by
          gcongr
      _ = 32 * (n : ℝ) ^ 5 * ℓ ^ 3 * P ^ 2 * Q ^ 2 := by ring
      _ ≤ 32 * (n : ℝ) ^ 5 * ℓ ^ 3 * P ^ 2 * Q ^ 2 * (n * ℓ) := by
          have : (1 : ℝ) ≤ n * ℓ := by nlinarith
          have h0 : (0 : ℝ) ≤ 32 * (n : ℝ) ^ 5 * ℓ ^ 3 * P ^ 2 * Q ^ 2 := by positivity
          nlinarith
      _ ≤ (256 * (n : ℝ) ^ 3 * ℓ ^ 2 * P * Q) ^ 2 / 1000 := by
          rw [le_div_iff₀ (by norm_num)]
          ring_nf
          have h0 : (0 : ℝ) ≤ (n : ℝ) ^ 6 * ℓ ^ 4 * P ^ 2 * Q ^ 2 := by positivity
          nlinarith
  have hA2 : (256 * (n : ℝ) ^ 3 * ℓ ^ 2 * P * Q) ^ 2 ≤ A ^ 2 :=
    pow_le_pow_left₀ (by positivity) hA 2
  rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

theorem spCols_pos (n k : ℕ) : 0 < spCols n k := by unfold spCols; positivity

/-- **The estimate for a matrix operator**: for `T = B` symmetric with eigenvalues in `[−1, 1]`
and test vectors whose coordinate matrix on the `|λ| > γ` eigenvectors is well conditioned, the
estimator built from the span of the `T^t ω_c` errs by at most
`(4γ/(1 − 2γ)) Q(z) + (4γ + 1) ξ² ‖z‖²`, `Q(z) = ‖z‖² − ⟨z, T z⟩`, `ξ = 2^{-t} √r M / μ`.
(Stated for a matrix variable `B` so that it is instantiated syntactically.) -/
theorem estimate_of_grid {n ℓ : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hT : (Matrix.toEuclideanLin B).IsSymmetric) (hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n)
    (ω : Fin ℓ → EuclideanSpace ℝ (Fin n)) (t : ℕ) {γ μ M : ℝ} (hγ : 0 < γ)
    (hγ1 : 2 * γ < 1) (hμ : 0 < μ) (hM0 : 0 ≤ M) (hM : ∀ c, ‖ω c‖ ≤ M)
    (e : midSet hT hd γ → Fin ℓ)
    (hZ : ∀ x : midSet hT hd γ → ℝ, μ ^ 2 * ∑ b, x b ^ 2 ≤
      ∑ a : midSet hT hd γ, (∑ b, ecoord hT hd (ω (e b)) a * x b) ^ 2)
    (hev : ∀ a, |hT.eigenvalues hd a| ≤ 1) (z : EuclideanSpace ℝ (Fin n)) :
    |estimatorE (Matrix.toEuclideanLin B)
        (Submodule.span ℝ (Set.range fun c => (Matrix.toEuclideanLin B ^ t) (ω c))) z -
        (‖z‖ ^ 2 - ⟪z, Matrix.toEuclideanLin B z⟫)| ≤
      4 * γ / (1 - 2 * γ) * (‖z‖ ^ 2 - ⟪z, Matrix.toEuclideanLin B z⟫) +
        (4 * γ + 1) * ((1 / 2) ^ t * Real.sqrt (midSet hT hd γ).card * M / μ) ^ 2 * ‖z‖ ^ 2 := by
  unfold estimatorE
  rw [estimator_sub hT _ z]
  exact core_estimate hT hd _ hγ hγ1 (by positivity) hev
    (capture_of_power hT hd ω t hγ hμ hM0 hM e hZ) z

/-! ## The finite-grid event -/

/-- The finite-grid condition for an orthonormal family `u` through an injection `e`:
`‖Z x‖² ≥ ‖x‖² / (16 n r)` for `Z_{a,b} = ⟨u_a, ω_{e b}⟩`. -/
def gridGood {n ℓ K : ℕ} {β : Type} [Fintype β] (u : β → EuclideanSpace ℝ (Fin n))
    (e : β → Fin ℓ) (Ω : Fin ℓ → Fin n → Fin K) : Prop :=
  ∀ x : β → ℝ, (∑ b, x b ^ 2) / (16 * n * Fintype.card β) ≤
    ∑ a, (∑ b, ⟪u a, gridVec Ω (e b)⟫ * x b) ^ 2

section Main

variable {n W k : ℕ} {side : Fin n → Bool} {G : CapacityGraph (Fin n) W} {H₀ : Fin n → Fin n → ℕ}

/-- The large eigen-indices `|λ| > γ` of `B`. -/
abbrev bigEig (side : Fin n → Bool) (G : CapacityGraph (Fin n) W) (H₀ : Fin n → Fin n → ℕ) :
    Finset (Fin n) :=
  midSet (layerB_symm (side := side) (G := G) (H₀ := H₀) (spSigma n W)) finrank_euclideanSpace_fin
    spGamma

/-- Their eigenvectors. -/
def bigVec (side : Fin n → Bool) (G : CapacityGraph (Fin n) W) (H₀ : Fin n → Fin n → ℕ)
    (b : bigEig side G H₀) : EuclideanSpace ℝ (Fin n) :=
  (layerB_symm (side := side) (G := G) (H₀ := H₀) (spSigma n W)).eigenvectorBasis
    finrank_euclideanSpace_fin b

/-- Their test columns: an injection into the `spCols n k` columns. -/
def bigEmb (hk : 1 ≤ k) (hS : Spread side k G H₀) (b : bigEig side G H₀) : Fin (spCols n k) :=
  Fin.castLE (card_midSet_le hk hS _ _) ((bigEig side G H₀).equivFin b)

theorem bigEmb_injective (hk : 1 ≤ k) (hS : Spread side k G H₀) :
    Function.Injective (bigEmb hk hS) := by
  intro b b' h
  exact (bigEig side G H₀).equivFin.injective (Fin.castLE_injective _ h)

theorem bigVec_orthonormal : Orthonormal ℝ (bigVec side G H₀) :=
  ((layerB_symm (side := side) (G := G) (H₀ := H₀) (spSigma n W)).eigenvectorBasis
    finrank_euclideanSpace_fin).orthonormal.comp _ Subtype.val_injective

/-- **The deterministic guarantee**: on honest answers, whenever the finite-grid condition holds,
the spectral program estimates every residual cut within `(residCut X + 1)/1000`. -/
theorem specProg_correct (hk : 1 ≤ k) (hS : Spread side k G H₀) (κ : ℕ)
    (Ω : Fin (spCols n k) → Fin n → Fin (2 ^ κ))
    (hg : 0 < n → gridGood (bigVec side G H₀) (bigEmb hk hS) Ω) (X : Finset (Fin n)) :
    |(specProg n W k κ side H₀ Ω).eval (productRead G) X - residCut side G H₀ X| ≤
      (residCut side G H₀ X + 1) / 1000 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have : IsEmpty (Fin n) := by rw [hn]; infer_instance
    rw [eval_specProg_honest hS κ Ω]
    have h1 : zvec (spSigma n W) (degOf (layerW side G H₀)) X = 0 := by
      ext i; exact isEmptyElim i
    have hrc : residCut side G H₀ X = 0 := by
      unfold residCut; rw [Finset.univ_eq_empty, Finset.sum_empty]
    rw [hrc]
    unfold spEstimate
    simp only [h1, norm_zero, inner_zero_left, map_zero]
    norm_num
  rw [eval_specProg_honest hS κ Ω]
  have hpow := spIters_pow n W k κ
  generalize spIters n W k κ = t at hpow ⊢
  rw [spEstimate_honest (spSigma n W) (degOf (layerW side G H₀))
      (layerB (spSigma n W) (layerW side G H₀))
      (fun c => (bMul (layerB (spSigma n W) (layerW side G H₀)))^[t] (gridCol Ω c))
      (fun c => (bMul (layerB (spSigma n W) (layerW side G H₀)))^[t + 1] (gridCol Ω c))
      (fun c => iter_succ _ _ _)
      (fun c => (Matrix.toEuclideanLin (layerB (spSigma n W) (layerW side G H₀)) ^ t) (gridLp Ω c))
      (toLp_iter_grid _ Ω t)]
  have hT := layerB_symm (side := side) (G := G) (H₀ := H₀) (spSigma n W)
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hpos : ∀ u v, 0 ≤ layerW side G H₀ u v := layerW_nonneg hS
  have hdeg0 : ∀ u, 0 ≤ degOf (layerW side G H₀) u := fun u =>
    Finset.sum_nonneg fun v _ => hpos u v
  have hσv : ∀ v, Real.sqrt (degOf (layerW side G H₀) v) ≤ 2 ^ spSigma n W := fun v =>
    sqrt_le_two_pow_spSigma (hdeg0 v) (degOf_layerW_le v)
  have hjz : ∀ v, 0 < degOf (layerW side G H₀) v →
      0 < jz (spSigma n W) (degOf (layerW side G H₀) v) := fun v hv =>
    lt_of_lt_of_le (by positivity) (jz_ge hv (hσv v))
  have hev := abs_eigenvalue_layerB_le (spSigma n W) (layerW side G H₀) layerW_symm hpos hT hd
  have hγ : (0 : ℝ) < spGamma := by norm_num [spGamma]
  have hγ1 : 2 * spGamma < 1 := by norm_num [spGamma]
  have hℓ : 1 ≤ spCols n k := spCols_pos n k
  have hℓ1 : (1 : ℝ) ≤ spCols n k := by exact_mod_cast hℓ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  -- the cut identity
  have hq := qform_zvec (spSigma n W) (layerW side G H₀) layerW_symm hpos hjz X
  rw [← residCut_eq_form] at hq
  have hrc0 : 0 ≤ residCut side G H₀ X := by
    rw [residCut_eq_form]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      mul_nonneg (hpos u v) (sq_nonneg _))
  -- the grid condition in the form used by power iteration
  have hcard : (midSet hT hd spGamma).card ≤ spCols n k := card_midSet_le hk hS hT hd
  have hμ : (0 : ℝ) < 1 / (4 * n * spCols n k) := by positivity
  have hZ : ∀ x : midSet hT hd spGamma → ℝ, (1 / (4 * (n : ℝ) * spCols n k)) ^ 2 * ∑ b, x b ^ 2 ≤
      ∑ a : midSet hT hd spGamma,
        (∑ b, ecoord hT hd (gridLp Ω (bigEmb hk hS b)) a * x b) ^ 2 := by
    intro x
    have h := hg hn x
    simp only [gridVec_eq_gridLp] at h
    refine le_trans ?_ h
    have hS0 : 0 ≤ ∑ b, x b ^ 2 := Finset.sum_nonneg fun b _ => sq_nonneg _
    by_cases hc : Fintype.card (midSet hT hd spGamma) = 0
    · have : ∑ b, x b ^ 2 = 0 := by
        rw [Fintype.card_eq_zero_iff] at hc
        simp
      rw [this]; simp
    · have hc1 : (1 : ℝ) ≤ Fintype.card (midSet hT hd spGamma) := by
        have : 1 ≤ Fintype.card (midSet hT hd spGamma) := Nat.one_le_iff_ne_zero.mpr hc
        exact_mod_cast this
      have hcℓ : (Fintype.card (midSet hT hd spGamma) : ℝ) ≤ spCols n k := by
        rw [Fintype.card_coe]; exact_mod_cast hcard
      have hμ2 : (1 / (4 * (n : ℝ) * spCols n k)) ^ 2 = 1 / (16 * n ^ 2 * (spCols n k : ℝ) ^ 2) := by
        field_simp; ring
      rw [hμ2, one_div_mul_eq_div]
      refine div_le_div_of_nonneg_left hS0 (by positivity) ?_
      have h1 : (Fintype.card (midSet hT hd spGamma) : ℝ) ≤ (spCols n k : ℝ) ^ 2 := by nlinarith
      have h2 : (spCols n k : ℝ) ^ 2 ≤ n * (spCols n k : ℝ) ^ 2 := by nlinarith
      nlinarith
  -- the abstract estimate, instantiated
  have h := estimate_of_grid hT hd (gridLp Ω) t hγ hγ1 hμ (by positivity) (norm_gridLp_le Ω)
    (bigEmb hk hS) hZ hev (zvec (spSigma n W) (degOf (layerW side G H₀)) X)
  rw [hq] at h
  have hzz := norm_zvec_sq_le (spSigma n W) (layerW side G H₀) hσv X
  have herr := err_le (r := (midSet hT hd spGamma).card) hn hℓ hpow hcard (sq_nonneg _) hzz
  have hc1 : 4 * spGamma / (1 - 2 * spGamma) ≤ 1 / 1000 := by norm_num [spGamma]
  have h1 := mul_le_mul_of_nonneg_right hc1 hrc0
  refine h.trans ?_
  linarith

end Main

/-! ## The randomized tree -/

theorem eval_ofDet {I A O : Type} {q : ℕ} (T : DTree I A O q) (read : I → A) :
    (RTree.ofDeterministic T).eval read = PMF.pure (T.eval read) := by
  simp [RTree.eval, RTree.run_ofDeterministic, DTree.eval, PMF.pure_map]

instance neZero_two_pow (κ : ℕ) : NeZero (2 ^ κ) := ⟨by positivity⟩

/-- **The spectral phase**: draw a uniform grid matrix and run the product program, with budget
`specBudget n W k κ` (respected on every answer function; on every run the program makes exactly
that many products, `cost_specProg`). -/
def spectralPhase (n W : ℕ) (side : Fin n → Bool) (k κ : ℕ) (H₀ : Fin n → Fin n → ℕ) :
    PTree n W (Finset (Fin n) → ℝ) (specBudget n W k κ) :=
  (RTree.mix ((PMF.uniformOfFintype (Fin (spCols n k) → Fin n → Fin (2 ^ κ))).map fun Ω =>
    RTree.ofDeterministic ((specProg n W k κ side H₀ Ω).toDTree (specBudget n W k κ)))).map
    fun o => o.getD fun _ => 0

theorem eval_spectralPhase (n W : ℕ) (side : Fin n → Bool) (k κ : ℕ) (H₀ : Fin n → Fin n → ℕ)
    (read : Finset (Fin n) → ProductAnswer n W) :
    (spectralPhase n W side k κ H₀).eval read =
      (PMF.uniformOfFintype (Fin (spCols n k) → Fin n → Fin (2 ^ κ))).map fun Ω =>
        (specProg n W k κ side H₀ Ω).eval read := by
  rw [spectralPhase, RTree.eval_map, RTree.eval_mix, PMF.bind_map, PMF.map_bind]
  rw [PMF.map]
  congr 1
  funext Ω
  rw [Function.comp_apply, eval_ofDet,
    Prog.toDTree_eval read _ _ (cost_specProg side H₀ read k κ Ω).le, PMF.pure_map, Option.getD_some,
    Function.comp_apply]

/-- **The spectral phase estimates every residual cut of a spread layer.** For `k ≥ 1`, a layer
`side`, an explicit `H₀` and a grid exponent `κ`, the public randomized product-query tree
`spectralPhase n W side k κ H₀` (budget `specBudget n W k κ`) outputs `f : Finset (Fin n) → ℝ`;
for every `G` with `Spread side k G H₀`, except with probability at most `n · spCols n k / 2^κ`
over the tree's own choices, simultaneously for all shores `X`,
`|f X − residCut side G H₀ X| ≤ (residCut side G H₀ X + 1) / 1000`. -/
theorem spectralPhase_spec (n W k κ : ℕ) (side : Fin n → Bool) (H₀ : Fin n → Fin n → ℕ)
    (hk : 1 ≤ k) (G : CapacityGraph (Fin n) W) (hS : Spread side k G H₀) :
    mass ((spectralPhase n W side k κ H₀).eval (productRead G))
        (fun f => ¬ ∀ X : Finset (Fin n),
          |f X - residCut side G H₀ X| ≤ (residCut side G H₀ X + 1) / 1000) ≤
      (n * spCols n k : ℝ≥0∞) / 2 ^ κ := by
  classical
  rw [eval_spectralPhase, mass_map]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · calc mass _ _ ≤ mass (PMF.uniformOfFintype (Fin (spCols n k) → Fin n → Fin (2 ^ κ)))
          (fun _ => False) := mass_mono _ fun Ω h =>
            h fun X => specProg_correct hk hS κ Ω (fun h => absurd h (by omega)) X
      _ = 0 := mass_false _
      _ ≤ _ := zero_le
  · calc mass _ _ ≤ mass (PMF.uniformOfFintype (Fin (spCols n k) → Fin n → Fin (2 ^ κ)))
          (fun Ω => ¬ gridGood (bigVec side G H₀) (bigEmb hk hS) Ω) :=
            mass_mono _ fun Ω h hg => h fun X => specProg_correct hk hS κ Ω (fun _ => hg) X
      _ ≤ (Fintype.card (bigEig side G H₀) * n : ℝ≥0∞) / ((2 ^ κ : ℕ) : ℝ≥0∞) :=
            mass_not_zcond_le hn bigVec_orthonormal (bigEmb_injective hk hS)
      _ ≤ (n * spCols n k : ℝ≥0∞) / 2 ^ κ := by
            rw [Nat.cast_pow, Nat.cast_ofNat, mul_comm (Fintype.card (bigEig side G H₀) : ℝ≥0∞)]
            gcongr
            rw [Fintype.card_coe]
            exact_mod_cast card_midSet_le hk hS _ _

end

end CutQueryComplexity.Quantum.WeightedGlobalMinCut
