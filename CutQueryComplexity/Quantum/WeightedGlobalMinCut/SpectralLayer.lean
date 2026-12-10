import CutQueryComplexity.Quantum.WeightedGlobalMinCut.SpectralCore
import CutQueryComplexity.Quantum.WeightedGlobalMinCut.Hashing
import Mathlib.Analysis.Matrix.Spectrum

set_option autoImplicit false

/-! # The residual operator of one layer (plan, step 6)

The residual layer is the symmetric weight matrix `layerW` (`R_ij = G.w i j − H₀ i j` between
`I` and `J`), with degrees `degOf`, Laplacian `lap` and cut `residCut`. With a dyadic
`J₀ ≈ D^{-1/2}` (`jz σ d = ⌊2^σ / √d⌋ / 2^σ`) the operator is `B = P − J₀ L J₀` (`layerB`), `P` the
diagonal of the active (positive-degree) vertices.

* `lap_form`, `lap_form_nonneg`, `lap_form_le`: `yᵀ L y = ½ Σ a_uv (y_u − y_v)² ∈ [0, 2 Σ d_u y_u²]`;
* `abs_qform_layerB_le`: `|xᵀ B x| ≤ ‖x‖²`, so every eigenvalue of `B` lies in `[−1, 1]`;
* `sum_eigenvalues_sq`: `Σ λ_a² = Σ_{u,v} B_uv²`;
* `frob_layerB_le`: with a spread residual and `4^σ ≥ 8 W n²`, `Σ B_uv² ≤ 8n/k + 1/2`; hence at
  most `spCols n k` eigenvalues exceed `γ = 10⁻⁵` in absolute value (`card_midSet_le`).
* `residCut_eq_form`, `qform_zvec`: with `z = J₀^{-1} 1_X` on the active vertices (`zvec`),
  `‖z‖² − zᵀ B z = ½ Σ a_uv (1_X(u) − 1_X(v))² = residCut X`; `norm_zvec_sq_le`: `‖z‖² ≤ n 4^σ`.
* Parameters: `spGamma = 10⁻⁵`, `spSigma n W` bits for `J₀` (`2^σ ≥ 8 (W n + 1) n`), and
  `spCols n k = (8 ⌈n/k⌉ + 1) · 10¹⁰` test columns.
-/

open scoped RealInnerProductSpace

namespace CutQueryComplexity.Quantum.WeightedGlobalMinCut

noncomputable section

variable {n : ℕ}

/-- Degrees of a weight matrix. -/
def degOf (a : Fin n → Fin n → ℝ) (u : Fin n) : ℝ := ∑ v, a u v

/-- The Laplacian. -/
def lap (a : Fin n → Fin n → ℝ) (u v : Fin n) : ℝ := (if u = v then degOf a u else 0) - a u v

/-- **The Laplacian form**: `yᵀ L y = ½ Σ_{u,v} a_uv (y_u − y_v)²` for symmetric `a`. -/
theorem lap_form (a : Fin n → Fin n → ℝ) (ha : ∀ u v, a u v = a v u) (y : Fin n → ℝ) :
    ∑ u, ∑ v, y u * lap a u v * y v = (1 / 2) * ∑ u, ∑ v, a u v * (y u - y v) ^ 2 := by
  have hdeg : ∑ u, ∑ v, y u * (if u = v then degOf a u else 0) * y v = ∑ u, degOf a u * y u ^ 2 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single u (fun v _ hv => by simp [Ne.symm hv]) (by simp)]
    simp; ring
  have h1 : ∑ u, degOf a u * y u ^ 2 = ∑ u, ∑ v, a u v * y u ^ 2 := by
    simp only [degOf, Finset.sum_mul]
  have h2 : ∑ u, ∑ v, a u v * y v ^ 2 = ∑ u, ∑ v, a u v * y u ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [ha]
  simp only [lap, mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [hdeg, h1]
  have h3 : ∑ u, ∑ v, a u v * (y u - y v) ^ 2 =
      ∑ u, ∑ v, a u v * y u ^ 2 + ∑ u, ∑ v, a u v * y v ^ 2 - 2 * ∑ u, ∑ v, y u * a u v * y v := by
    simp only [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  rw [h3, h2]; ring

theorem lap_form_nonneg (a : Fin n → Fin n → ℝ) (ha : ∀ u v, a u v = a v u)
    (hpos : ∀ u v, 0 ≤ a u v) (y : Fin n → ℝ) : 0 ≤ ∑ u, ∑ v, y u * lap a u v * y v := by
  rw [lap_form a ha]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
    mul_nonneg (hpos u v) (sq_nonneg _))

theorem lap_form_le (a : Fin n → Fin n → ℝ) (ha : ∀ u v, a u v = a v u)
    (hpos : ∀ u v, 0 ≤ a u v) (y : Fin n → ℝ) :
    ∑ u, ∑ v, y u * lap a u v * y v ≤ 2 * ∑ u, degOf a u * y u ^ 2 := by
  rw [lap_form a ha]
  have h1 : ∑ u, degOf a u * y u ^ 2 = ∑ u, ∑ v, a u v * y u ^ 2 := by
    simp only [degOf, Finset.sum_mul]
  have h2 : ∑ u, ∑ v, a u v * y v ^ 2 = ∑ u, ∑ v, a u v * y u ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [ha]
  have h3 : ∑ u, ∑ v, a u v * (y u - y v) ^ 2 ≤
      ∑ u, ∑ v, a u v * y u ^ 2 + ∑ u, ∑ v, a u v * y v ^ 2 + (∑ u, ∑ v, a u v * y u ^ 2 + ∑ u, ∑ v, a u v * y v ^ 2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => by
      nlinarith [hpos u v, sq_nonneg (y u + y v)]
  rw [h1]; rw [h2] at h3; linarith



theorem toEuclideanLin_apply_ofLp (B : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (u : Fin n) : (Matrix.toEuclideanLin B x).ofLp u = ∑ v, B u v * x.ofLp v := by
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

/-- **Sum of squared eigenvalues is the squared Frobenius norm.** -/
theorem sum_eigenvalues_sq {B : Matrix (Fin n) (Fin n) ℝ}
    (hT : (Matrix.toEuclideanLin B).IsSymmetric) (hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) :
    ∑ a, hT.eigenvalues hd a ^ 2 = ∑ u, ∑ v, B u v ^ 2 := by
  set T := Matrix.toEuclideanLin B
  set ub := hT.eigenvectorBasis hd
  set eb := EuclideanSpace.basisFun (Fin n) ℝ
  -- `‖T u_a‖² = λ_a²`
  have h1 : ∀ a, ‖T (ub a)‖ ^ 2 = hT.eigenvalues hd a ^ 2 := fun a => by
    rw [hT.apply_eigenvectorBasis, norm_smul, mul_pow, ub.orthonormal.1 a]
    simp
  -- Parseval twice
  have h2 : ∑ a, ‖T (ub a)‖ ^ 2 = ∑ v, ‖T (eb v)‖ ^ 2 := by
    calc ∑ a, ‖T (ub a)‖ ^ 2 = ∑ a, ∑ v, ⟪eb v, T (ub a)⟫ ^ 2 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← real_inner_self_eq_norm_sq, ← eb.sum_inner_mul_inner]
          exact Finset.sum_congr rfl fun v _ => by rw [real_inner_comm]; ring
      _ = ∑ v, ∑ a, ⟪ub a, T (eb v)⟫ ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ => ?_
          rw [← hT, real_inner_comm]
      _ = ∑ v, ‖T (eb v)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← real_inner_self_eq_norm_sq, ← ub.sum_inner_mul_inner]
          exact Finset.sum_congr rfl fun a _ => by rw [real_inner_comm]; ring
  have h3 : ∀ v, ‖T (eb v)‖ ^ 2 = ∑ u, B u v ^ 2 := fun v => by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [toEuclideanLin_apply_ofLp]
    simp [eb, EuclideanSpace.basisFun_apply, Finset.sum_ite_eq']
  rw [← Finset.sum_congr rfl fun a _ => h1 a, h2, Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => h3 v |>.trans (Finset.sum_congr rfl fun u _ => rfl)


/-! ## The dyadic inverse square root -/

/-- `⌊2^σ / √d⌋ / 2^σ` for `d > 0`, else `0`: a dyadic approximation of `d^{-1/2}` from below. -/
def jz (σ : ℕ) (d : ℝ) : ℝ := if 0 < d then (⌊(2 : ℝ) ^ σ / Real.sqrt d⌋ : ℝ) / 2 ^ σ else 0

theorem jz_nonneg (σ : ℕ) (d : ℝ) : 0 ≤ jz σ d := by
  unfold jz
  split_ifs with hd
  · have : (0 : ℝ) ≤ ⌊(2 : ℝ) ^ σ / Real.sqrt d⌋ := by
      exact_mod_cast Int.floor_nonneg.mpr (by positivity)
    positivity
  · exact le_rfl

theorem jz_le_inv_sqrt {σ : ℕ} {d : ℝ} (hd : 0 < d) : jz σ d ≤ 1 / Real.sqrt d := by
  unfold jz
  rw [ite_eq_left hd, div_le_iff₀ (by positivity)]
  have := Int.floor_le ((2 : ℝ) ^ σ / Real.sqrt d)
  calc (⌊(2 : ℝ) ^ σ / Real.sqrt d⌋ : ℝ) ≤ 2 ^ σ / Real.sqrt d := this
    _ = 1 / Real.sqrt d * 2 ^ σ := by ring

theorem jz_sq_mul_le (σ : ℕ) {d : ℝ} (hd : 0 ≤ d) : jz σ d ^ 2 * d ≤ 1 := by
  rcases hd.lt_or_eq with hd | rfl
  · have h1 := jz_le_inv_sqrt (σ := σ) hd
    have h0 := jz_nonneg σ d
    have hs : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd.le
    have hspos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
    have : jz σ d * Real.sqrt d ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h1 hspos.le
      rwa [div_mul_cancel₀ _ hspos.ne'] at this
    nlinarith [mul_nonneg h0 hspos.le]
  · simp

theorem jz_lower {σ : ℕ} {d : ℝ} (hd : 0 < d) :
    1 / Real.sqrt d - 1 / 2 ^ σ < jz σ d := by
  unfold jz
  rw [ite_eq_left hd]
  have h := Int.lt_floor_add_one ((2 : ℝ) ^ σ / Real.sqrt d)
  have h2 : (0 : ℝ) < 2 ^ σ := by positivity
  rw [lt_div_iff₀ h2]
  have : (1 / Real.sqrt d - 1 / 2 ^ σ) * 2 ^ σ = 2 ^ σ / Real.sqrt d - 1 := by
    field_simp
  rw [this]; linarith

/-- The diagonal defect `1 − J₀² d ≤ 2 √d / 2^σ`. -/
theorem one_sub_jz_sq_le {σ : ℕ} {d : ℝ} (hd : 0 < d) :
    1 - jz σ d ^ 2 * d ≤ 2 * Real.sqrt d / 2 ^ σ := by
  have hspos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hs : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd.le
  have h1 := jz_lower (σ := σ) hd
  have h2 : (0 : ℝ) < 2 ^ σ := by positivity
  -- `J₀ √d > 1 − √d / 2^σ`
  have h3 : 1 - Real.sqrt d / 2 ^ σ < jz σ d * Real.sqrt d := by
    have := mul_lt_mul_of_pos_right h1 hspos
    have e : (1 / Real.sqrt d - 1 / 2 ^ σ) * Real.sqrt d = 1 - Real.sqrt d / 2 ^ σ := by
      field_simp
    linarith
  by_cases hc : Real.sqrt d / 2 ^ σ ≤ 1
  · have h4 : (1 - Real.sqrt d / 2 ^ σ) ^ 2 ≤ (jz σ d * Real.sqrt d) ^ 2 :=
      pow_le_pow_left₀ (by linarith) h3.le 2
    have h5 : (jz σ d * Real.sqrt d) ^ 2 = jz σ d ^ 2 * d := by rw [mul_pow, hs]
    have h6 : 0 ≤ (Real.sqrt d / 2 ^ σ) ^ 2 := sq_nonneg _
    have e : 2 * Real.sqrt d / 2 ^ σ = 2 * (Real.sqrt d / 2 ^ σ) := by ring
    nlinarith
  · push Not at hc
    have : 0 ≤ jz σ d ^ 2 * d := mul_nonneg (sq_nonneg _) hd.le
    have e : 2 * Real.sqrt d / 2 ^ σ = 2 * (Real.sqrt d / 2 ^ σ) := by ring
    linarith

/-- With enough bits, `J₀ ≥ 2^{-σ}`. -/
theorem jz_ge {σ : ℕ} {d : ℝ} (hd : 0 < d) (hσ : Real.sqrt d ≤ 2 ^ σ) : 1 / 2 ^ σ ≤ jz σ d := by
  unfold jz
  rw [ite_eq_left hd]
  have hspos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have h1 : (1 : ℝ) ≤ 2 ^ σ / Real.sqrt d := by rw [le_div_iff₀ hspos]; linarith
  have h2 : (1 : ℝ) ≤ ⌊(2 : ℝ) ^ σ / Real.sqrt d⌋ := by
    exact_mod_cast Int.le_floor.mpr (by exact_mod_cast h1)
  exact div_le_div_of_nonneg_right h2 (by positivity)

/-! ## The operator `B = P − J₀ L J₀` -/

/-- `B = P − J₀ L J₀` for the weight matrix `a`, `P` the diagonal of positive-degree vertices. -/
def layerB (σ : ℕ) (a : Fin n → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := fun u v =>
  (if u = v ∧ 0 < degOf a u then 1 else 0) - jz σ (degOf a u) * lap a u v * jz σ (degOf a v)

theorem lap_symm (a : Fin n → Fin n → ℝ) (ha : ∀ u v, a u v = a v u) (u v : Fin n) :
    lap a u v = lap a v u := by
  unfold lap
  by_cases h : u = v
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), ha]

theorem layerB_isHermitian (σ : ℕ) (a : Fin n → Fin n → ℝ) (ha : ∀ u v, a u v = a v u) :
    (layerB σ a).IsHermitian := by
  ext u v
  simp only [Matrix.conjTranspose_apply, star_trivial, layerB]
  rw [lap_symm a ha v u]
  by_cases h : u = v
  · subst h; ring
  · rw [ite_eq_right (fun h' => h h'.1.symm), ite_eq_right (fun h' => h h'.1)]; ring

/-- The quadratic form of `B`. -/
theorem qform_layerB (σ : ℕ) (a : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    ∑ u, ∑ v, x u * layerB σ a u v * x v =
      ∑ u, (if 0 < degOf a u then x u ^ 2 else 0) -
        ∑ u, ∑ v, (jz σ (degOf a u) * x u) * lap a u v * (jz σ (degOf a v) * x v) := by
  simp only [layerB, mul_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single u]
    · by_cases hu : 0 < degOf a u <;> simp [hu, sq]
    · intro v _ hv; simp [Ne.symm hv]
    · simp
  · exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

/-- **Every value of the quadratic form of `B` is at most `‖x‖²` in absolute value.** -/
theorem abs_qform_layerB_le (σ : ℕ) (a : Fin n → Fin n → ℝ) (ha : ∀ u v, a u v = a v u)
    (hpos : ∀ u v, 0 ≤ a u v) (x : Fin n → ℝ) :
    |∑ u, ∑ v, x u * layerB σ a u v * x v| ≤ ∑ u, x u ^ 2 := by
  rw [qform_layerB]
  set y : Fin n → ℝ := fun u => jz σ (degOf a u) * x u
  have hdeg : ∀ u, 0 ≤ degOf a u := fun u => Finset.sum_nonneg fun v _ => hpos u v
  have h0 := lap_form_nonneg a ha hpos y
  have h1 := lap_form_le a ha hpos y
  have h2 : ∑ u, degOf a u * y u ^ 2 ≤ ∑ u, (if 0 < degOf a u then x u ^ 2 else 0) := by
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases hu : 0 < degOf a u
    · rw [ite_eq_left hu]
      have := jz_sq_mul_le σ (hdeg u)
      simp only [y, mul_pow]
      nlinarith [sq_nonneg (x u)]
    · have hz : degOf a u = 0 := le_antisymm (not_lt.mp hu) (hdeg u)
      simp [hz]
  have h3 : ∑ u, (if 0 < degOf a u then x u ^ 2 else 0) ≤ ∑ u, x u ^ 2 :=
    Finset.sum_le_sum fun u _ => by split_ifs <;> simp [sq_nonneg]
  have h4 : 0 ≤ ∑ u, (if 0 < degOf a u then x u ^ 2 else 0) :=
    Finset.sum_nonneg fun u _ => by split_ifs <;> positivity
  rw [abs_le]
  constructor <;> linarith

/-! ## The residual layer -/

section Layer

variable {W : ℕ}

/-- The residual layer as a symmetric weight matrix: `R_ij = G.w i j − H₀ i j` between `I` and
`J` (both orders), zero elsewhere. -/
def layerW (side : Fin n → Bool) (G : CapacityGraph (Fin n) W) (H₀ : Fin n → Fin n → ℕ)
    (u v : Fin n) : ℝ :=
  if side u = false ∧ side v = true then (resid G H₀ u v : ℝ)
  else if side u = true ∧ side v = false then (resid G H₀ v u : ℝ) else 0

variable {side : Fin n → Bool} {G : CapacityGraph (Fin n) W} {H₀ : Fin n → Fin n → ℕ}

theorem layerW_symm (u v : Fin n) : layerW side G H₀ u v = layerW side G H₀ v u := by
  unfold layerW
  rcases hu : side u <;> rcases hv : side v <;> simp

theorem layerW_self (u : Fin n) : layerW side G H₀ u u = 0 := by
  unfold layerW
  rcases hu : side u <;> simp

theorem layerW_nonneg {k : ℕ} (hS : Spread side k G H₀) (u v : Fin n) :
    0 ≤ layerW side G H₀ u v := by
  unfold layerW
  split_ifs with h1 h2
  · exact_mod_cast resid_nonneg (hS u h1.1 v h1.2).1
  · exact_mod_cast resid_nonneg (hS v h2.2 u h2.1).1
  · exact le_rfl

theorem layerW_le (u v : Fin n) : layerW side G H₀ u v ≤ W := by
  unfold layerW resid
  have h1 := (G.w u v).isLt
  have h2 := (G.w v u).isLt
  split_ifs
  · have : (((G.w u v : ℕ) : ℤ) - H₀ u v) ≤ W := by omega
    exact_mod_cast this
  · have : (((G.w v u : ℕ) : ℤ) - H₀ v u) ≤ W := by omega
    exact_mod_cast this
  · positivity

theorem degOf_layerW_row {u : Fin n} (hu : side u = false) :
    degOf (layerW side G H₀) u = rowDeg side G H₀ u := by
  unfold degOf rowDeg
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => side v = true)]
  have h0 : ∑ v ∈ Finset.univ.filter (fun v => ¬ side v = true), layerW side G H₀ u v = 0 :=
    Finset.sum_eq_zero fun v hv => by
      have := (Finset.mem_filter.mp hv).2
      simp [layerW, hu, this]
  rw [h0, add_zero]
  push_cast
  refine Finset.sum_congr (by ext v; simp [cols]) fun v hv => ?_
  have := (Finset.mem_filter.mp hv).2
  simp [layerW, hu, this]

/-- The cut of the residual layer: the residual weight between `I ∩ X` and `J \ X` and between
`I \ X` and `J ∩ X`. -/
def residCut (side : Fin n → Bool) (G : CapacityGraph (Fin n) W) (H₀ : Fin n → Fin n → ℕ)
    (X : Finset (Fin n)) : ℝ :=
  ∑ i, ∑ j, if side i = false ∧ side j = true ∧ ((i ∈ X ∧ j ∉ X) ∨ (i ∉ X ∧ j ∈ X)) then
    (resid G H₀ i j : ℝ) else 0

/-- The indicator of a shore. -/
def ind (X : Finset (Fin n)) (u : Fin n) : ℝ := if u ∈ X then 1 else 0

theorem ind_sub_sq (X : Finset (Fin n)) (u v : Fin n) :
    (ind X u - ind X v) ^ 2 = if (u ∈ X ∧ v ∉ X) ∨ (u ∉ X ∧ v ∈ X) then 1 else 0 := by
  unfold ind
  by_cases hu : u ∈ X <;> by_cases hv : v ∈ X <;> simp [hu, hv]

/-- **The residual cut is the Laplacian form of the indicator.** -/
theorem residCut_eq_form (X : Finset (Fin n)) :
    residCut side G H₀ X = (1 / 2) * ∑ u, ∑ v, layerW side G H₀ u v * (ind X u - ind X v) ^ 2 := by
  set f : Fin n → Fin n → ℝ := fun u v =>
    if side u = false ∧ side v = true then (resid G H₀ u v : ℝ) * (ind X u - ind X v) ^ 2 else 0
  have hsplit : ∀ u v, layerW side G H₀ u v * (ind X u - ind X v) ^ 2 = f u v + f v u := by
    intro u v
    simp only [f, layerW]
    rcases hu : side u <;> rcases hv : side v <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, and_self, and_true, and_false,
        ite_true, ite_false, zero_mul, add_zero, zero_add]
    all_goals ring
  have hswap : ∑ u, ∑ v, f v u = ∑ u, ∑ v, f u v := Finset.sum_comm
  have hf : ∀ u v, f u v = if side u = false ∧ side v = true ∧ ((u ∈ X ∧ v ∉ X) ∨ (u ∉ X ∧ v ∈ X))
      then (resid G H₀ u v : ℝ) else 0 := by
    intro u v
    simp only [f, ind_sub_sq]
    by_cases h : side u = false ∧ side v = true
    · by_cases hx : (u ∈ X ∧ v ∉ X) ∨ (u ∉ X ∧ v ∈ X) <;> simp [h, hx]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.1, h'.2.1⟩)]
  simp only [hsplit, Finset.sum_add_distrib, hswap]
  rw [residCut]
  simp only [← hf]
  ring

theorem degOf_layerW_col {v : Fin n} (hv : side v = true) :
    degOf (layerW side G H₀) v =
      ∑ u ∈ Finset.univ.filter (fun u => side u = false), (resid G H₀ u v : ℝ) := by
  unfold degOf
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => side u = false)]
  have h0 : ∑ u ∈ Finset.univ.filter (fun u => ¬ side u = false), layerW side G H₀ v u = 0 :=
    Finset.sum_eq_zero fun u hu => by
      have := (Finset.mem_filter.mp hu).2
      simp only [Bool.not_eq_false] at this
      simp [layerW, hv, this]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun u hu => ?_
  have := (Finset.mem_filter.mp hu).2
  simp [layerW, hv, this]

theorem degOf_layerW_le (u : Fin n) : degOf (layerW side G H₀) u ≤ W * n := by
  unfold degOf
  calc ∑ v, layerW side G H₀ u v ≤ ∑ _v : Fin n, (W : ℝ) := Finset.sum_le_sum fun v _ => layerW_le u v
    _ = W * n := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **The Frobenius bound from spread.** -/
theorem frob_layerB_le {k : ℕ} (hk : 1 ≤ k) (hS : Spread side k G H₀) {σ : ℕ}
    (hσ : 8 * (W : ℝ) * n ^ 2 ≤ 4 ^ σ) :
    ∑ u, ∑ v, layerB σ (layerW side G H₀) u v ^ 2 ≤ 8 * n / k + 1 / 2 := by
  set a := layerW side G H₀
  set d := degOf a
  have hpos : ∀ u v, 0 ≤ a u v := layerW_nonneg hS
  have hsymm : ∀ u v, a u v = a v u := layerW_symm
  have hdeg : ∀ u, 0 ≤ d u := fun u => Finset.sum_nonneg fun v _ => hpos u v
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have h4 : (0 : ℝ) < 4 ^ σ := by positivity
  have hsq4 : ((2 : ℝ) ^ σ) ^ 2 = 4 ^ σ := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  -- entrywise bounds
  have hdiag : ∀ u, layerB σ a u u ^ 2 ≤ 1 / (2 * n) := by
    intro u
    have hnpos : (0 : ℝ) < n := by exact_mod_cast Fin.pos u
    have hlap : lap a u u = d u := by simp [lap, a, layerW_self, d]
    simp only [layerB, hlap, true_and]
    by_cases hu : 0 < d u
    · rw [ite_eq_left hu]
      have h1 := jz_sq_mul_le σ (hdeg u)
      have h2 := one_sub_jz_sq_le (σ := σ) hu
      have hle : 1 - jz σ (d u) * d u * jz σ (d u) = 1 - jz σ (d u) ^ 2 * d u := by ring
      rw [hle]
      have h3 : 0 ≤ 1 - jz σ (d u) ^ 2 * d u := by linarith
      have h5 : (1 - jz σ (d u) ^ 2 * d u) ^ 2 ≤ (2 * Real.sqrt (d u) / 2 ^ σ) ^ 2 :=
        pow_le_pow_left₀ h3 h2 2
      have h6 : (2 * Real.sqrt (d u) / 2 ^ σ) ^ 2 = 4 * d u / 4 ^ σ := by
        rw [div_pow, mul_pow, Real.sq_sqrt (hdeg u), hsq4]; ring
      have h7 : d u ≤ W * n := degOf_layerW_le u
      have h8 : 4 * d u / 4 ^ σ ≤ 1 / (2 * n) := by
        rw [div_le_div_iff₀ h4 (by positivity)]
        nlinarith
      linarith
    · have hz : d u = 0 := le_antisymm (not_lt.mp hu) (hdeg u)
      rw [ite_eq_right hu, hz]
      simp [jz]
  have hoff : ∀ u v, u ≠ v → layerB σ a u v ^ 2 =
      jz σ (d u) ^ 2 * a u v ^ 2 * jz σ (d v) ^ 2 := by
    intro u v huv
    simp only [layerB, lap, ite_eq_right huv, zero_sub, mul_neg, neg_mul, ite_eq_right (fun h : u = v ∧ _ => huv h.1)]
    ring
  -- off-diagonal terms through spread
  have hterm : ∀ u v, jz σ (d u) ^ 2 * a u v ^ 2 * jz σ (d v) ^ 2 ≤
      4 / k * ((if side u = false ∧ side v = true then a u v / d v else 0) +
        (if side u = true ∧ side v = false then a u v / d u else 0)) := by
    intro u v
    by_cases ha0 : a u v = 0
    · simp [ha0]
    have hapos : 0 < a u v := lt_of_le_of_ne (hpos u v) (Ne.symm ha0)
    have hdu : a u v ≤ d u := Finset.single_le_sum (fun w _ => hpos u w) (Finset.mem_univ v)
    have hdv : a u v ≤ d v := by
      rw [hsymm u v]; exact Finset.single_le_sum (fun w _ => hpos v w) (Finset.mem_univ u)
    have hdupos : 0 < d u := lt_of_lt_of_le hapos hdu
    have hdvpos : 0 < d v := lt_of_lt_of_le hapos hdv
    have hju : jz σ (d u) ^ 2 ≤ 1 / d u := by
      rw [le_div_iff₀ hdupos]; exact jz_sq_mul_le σ (hdeg u)
    have hjv : jz σ (d v) ^ 2 ≤ 1 / d v := by
      rw [le_div_iff₀ hdvpos]; exact jz_sq_mul_le σ (hdeg v)
    have hbase : jz σ (d u) ^ 2 * a u v ^ 2 * jz σ (d v) ^ 2 ≤ a u v ^ 2 / (d u * d v) := by
      have e : a u v ^ 2 / (d u * d v) = 1 / d u * a u v ^ 2 * (1 / d v) := by field_simp
      rw [e]
      gcongr
    -- the side of the nonzero entry
    have hside : (side u = false ∧ side v = true) ∨ (side u = true ∧ side v = false) := by
      by_contra h
      apply ha0
      simp only [a, layerW]
      rw [ite_eq_right (fun h' => h (Or.inl h')), ite_eq_right (fun h' => h (Or.inr h'))]
    rcases hside with h | h
    · have hsp : (k : ℝ) * a u v ≤ 4 * d u := by
        have := (hS u h.1 v h.2).2
        have e1 : a u v = resid G H₀ u v := by simp [a, layerW, h.1, h.2]
        have e2 : d u = rowDeg side G H₀ u := degOf_layerW_row h.1
        rw [e1, e2]; exact_mod_cast this
      have hother : ¬ (side u = true ∧ side v = false) := fun h' => by simp [h.1] at h'
      rw [ite_eq_left h, ite_eq_right hother, add_zero]
      calc jz σ (d u) ^ 2 * a u v ^ 2 * jz σ (d v) ^ 2 ≤ a u v ^ 2 / (d u * d v) := hbase
        _ ≤ 4 / k * (a u v / d v) := by
          rw [div_le_iff₀ (mul_pos hdupos hdvpos)]
          have : 4 / k * (a u v / d v) * (d u * d v) = 4 * d u / k * a u v := by field_simp
          rw [this, div_mul_eq_mul_div, le_div_iff₀ hkpos]
          nlinarith
    · have hsp : (k : ℝ) * a u v ≤ 4 * d v := by
        have := (hS v h.2 u h.1).2
        have e1 : a u v = resid G H₀ v u := by simp [a, layerW, h.1, h.2]
        have e2 : d v = rowDeg side G H₀ v := degOf_layerW_row h.2
        rw [e1, e2]; exact_mod_cast this
      have hother : ¬ (side u = false ∧ side v = true) := fun h' => by simp [h.1] at h'
      rw [ite_eq_right hother, ite_eq_left h, zero_add]
      calc jz σ (d u) ^ 2 * a u v ^ 2 * jz σ (d v) ^ 2 ≤ a u v ^ 2 / (d u * d v) := hbase
        _ ≤ 4 / k * (a u v / d u) := by
          rw [div_le_iff₀ (mul_pos hdupos hdvpos)]
          have : 4 / k * (a u v / d u) * (d u * d v) = 4 * d v / k * a u v := by field_simp
          rw [this, div_mul_eq_mul_div, le_div_iff₀ hkpos]
          nlinarith
  -- each column of the `I × J` part sums to at most one
  have hcol : ∀ v, ∑ u, (if side u = false ∧ side v = true then a u v / d v else 0) ≤ 1 := by
    intro v
    by_cases hv : side v = true
    · have hsum : ∑ u, (if side u = false ∧ side v = true then a u v / d v else 0) =
          (∑ u ∈ Finset.univ.filter (fun u => side u = false), a u v) / d v := by
        rw [Finset.sum_div, Finset.sum_filter]
        exact Finset.sum_congr rfl fun u _ => by simp [hv]
      have hdv : d v = ∑ u ∈ Finset.univ.filter (fun u => side u = false), a u v := by
        rw [show d v = degOf a v from rfl, degOf_layerW_col hv]
        refine Finset.sum_congr rfl fun u hu => ?_
        have := (Finset.mem_filter.mp hu).2
        simp [a, layerW, this, hv]
      rw [hsum, ← hdv]
      by_cases hd0 : d v = 0
      · simp [hd0]
      · rw [div_self hd0]
    · simp [hv]
  have hrow : ∀ u, ∑ v, (if side u = true ∧ side v = false then a u v / d u else 0) ≤ 1 := by
    intro u
    have h := hcol u
    calc ∑ v, (if side u = true ∧ side v = false then a u v / d u else 0)
        = ∑ v, (if side v = false ∧ side u = true then a v u / d u else 0) :=
          Finset.sum_congr rfl fun v _ => by rw [hsymm u v]; simp only [and_comm]
      _ ≤ 1 := h
  -- sum everything
  have hoffsum : ∑ u, ∑ v, (if u = v then 0 else layerB σ a u v ^ 2) ≤ 8 * n / k := by
    calc ∑ u, ∑ v, (if u = v then 0 else layerB σ a u v ^ 2)
        ≤ ∑ u, ∑ v, 4 / k * ((if side u = false ∧ side v = true then a u v / d v else 0) +
            (if side u = true ∧ side v = false then a u v / d u else 0)) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => by
            by_cases huv : u = v
            · rw [ite_eq_left huv]
              have : 0 ≤ (if side u = false ∧ side v = true then a u v / d v else 0) +
                  (if side u = true ∧ side v = false then a u v / d u else 0) := by
                have h1 : 0 ≤ a u v / d v := div_nonneg (hpos u v) (hdeg v)
                have h2 : 0 ≤ a u v / d u := div_nonneg (hpos u v) (hdeg u)
                split_ifs <;> linarith
              positivity
            · rw [ite_eq_right huv, hoff u v huv]; exact hterm u v
      _ = 4 / k * (∑ v, ∑ u, (if side u = false ∧ side v = true then a u v / d v else 0) +
            ∑ u, ∑ v, (if side u = true ∧ side v = false then a u v / d u else 0)) := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          exact Finset.sum_comm
      _ ≤ 4 / k * (n + n) := by
          gcongr
          · calc ∑ v, ∑ u, (if side u = false ∧ side v = true then a u v / d v else 0)
                ≤ ∑ _v : Fin n, (1 : ℝ) := Finset.sum_le_sum fun v _ => hcol v
              _ = n := by simp
          · calc ∑ u, ∑ v, (if side u = true ∧ side v = false then a u v / d u else 0)
                ≤ ∑ _u : Fin n, (1 : ℝ) := Finset.sum_le_sum fun u _ => hrow u
              _ = n := by simp
      _ = 8 * n / k := by ring
  have hdiagsum : ∑ u, layerB σ a u u ^ 2 ≤ 1 / 2 := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    calc ∑ u, layerB σ a u u ^ 2 ≤ ∑ _u : Fin n, 1 / (2 * (n : ℝ)) := Finset.sum_le_sum fun u _ => hdiag u
      _ = 1 / 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  have hsplit : ∑ u, ∑ v, layerB σ a u v ^ 2 =
      ∑ u, layerB σ a u u ^ 2 + ∑ u, ∑ v, (if u = v then 0 else layerB σ a u v ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    calc ∑ v, layerB σ a u v ^ 2
        = ∑ v, ((if u = v then layerB σ a u u ^ 2 else 0) +
            (if u = v then 0 else layerB σ a u v ^ 2)) :=
          Finset.sum_congr rfl fun v _ => by by_cases h : u = v <;> simp [h]
      _ = layerB σ a u u ^ 2 + ∑ v, (if u = v then 0 else layerB σ a u v ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq]; simp
  rw [hsplit]
  linarith

end Layer

/-! ## Parameters, eigenvalues and the count of large eigenvalues -/

/-- The eigenvalue threshold `γ = 10⁻⁵`. -/
def spGamma : ℝ := 1 / 100000

/-- The bits of `J₀`: `2^σ ≥ 8 (W n + 1) n`. -/
def spSigma (n W : ℕ) : ℕ := Nat.clog 2 (W * n + 1) + Nat.clog 2 n + 3

/-- The number of test columns, `(8 ⌈n/k⌉ + 1) · 10¹⁰`. -/
def spCols (n k : ℕ) : ℕ := (8 * ((n + k - 1) / k) + 1) * 10 ^ 10

theorem two_pow_spSigma (n W : ℕ) : 8 * ((W * n + 1) * n) ≤ 2 ^ spSigma n W := by
  unfold spSigma
  have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) (W * n + 1)
  have h2 := Nat.le_pow_clog (by norm_num : 1 < 2) n
  rw [pow_add, pow_add]
  have : 8 * ((W * n + 1) * n) = (W * n + 1) * n * 2 ^ 3 := by ring
  rw [this]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)

theorem four_pow_spSigma (n W : ℕ) : 8 * (W : ℝ) * n ^ 2 ≤ 4 ^ spSigma n W := by
  have h := two_pow_spSigma n W
  have h' : (8 * ((W * n + 1) * n) : ℝ) ≤ 2 ^ spSigma n W := by exact_mod_cast h
  have hsq : (4 : ℝ) ^ spSigma n W = (2 ^ spSigma n W) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hsq]
  have h0 : (0 : ℝ) ≤ 8 * ((W * n + 1) * n) := by positivity
  have hpow := pow_le_pow_left₀ h0 h' 2
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  set A : ℝ := ((W : ℝ) * n + 1) * n with hA
  have hA1 : 1 ≤ A := by
    rw [hA]
    have : (0 : ℝ) ≤ W * n := mul_nonneg hW (by linarith)
    nlinarith
  have hB : (W : ℝ) * n ^ 2 ≤ A := by rw [hA]; nlinarith
  have hC : A ≤ A ^ 2 := by nlinarith
  nlinarith

theorem sqrt_le_two_pow_spSigma {n W : ℕ} {d : ℝ} (hd : 0 ≤ d) (hdW : d ≤ W * n) :
    Real.sqrt d ≤ 2 ^ spSigma n W := by
  have h := two_pow_spSigma n W
  have h' : (8 * ((W * n + 1) * n) : ℝ) ≤ 2 ^ spSigma n W := by exact_mod_cast h
  rw [Real.sqrt_le_left (by positivity)]
  have hle : (W * n : ℝ) + 1 ≤ 2 ^ spSigma n W := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp; exact one_le_pow₀ (by norm_num)
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [(Nat.cast_nonneg W : (0 : ℝ) ≤ W)]
  nlinarith

section Eigen

variable {n : ℕ} (σ : ℕ) (a : Fin n → Fin n → ℝ)

theorem inner_toEuclideanLin (B : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, Matrix.toEuclideanLin B x⟫ = ∑ u, ∑ v, x.ofLp u * B u v * x.ofLp v := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_apply_ofLp]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun v _ => by ring

/-- **The eigenvalues of `B` lie in `[−1, 1]`.** -/
theorem abs_eigenvalue_layerB_le (ha : ∀ u v, a u v = a v u) (hpos : ∀ u v, 0 ≤ a u v)
    (hT : (Matrix.toEuclideanLin (layerB σ a)).IsSymmetric)
    (hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) (i : Fin n) :
    |hT.eigenvalues hd i| ≤ 1 := by
  set x := hT.eigenvectorBasis hd i
  have hx : ‖x‖ = 1 := (hT.eigenvectorBasis hd).orthonormal.1 i
  have hev : hT.eigenvalues hd i = ⟪x, Matrix.toEuclideanLin (layerB σ a) x⟫ := by
    rw [hT.apply_eigenvectorBasis, real_inner_smul_right, real_inner_self_eq_norm_sq, hx]
    simp
  rw [hev, inner_toEuclideanLin]
  refine (abs_qform_layerB_le σ a ha hpos _).trans (le_of_eq ?_)
  rw [← EuclideanSpace.real_norm_sq_eq, hx, one_pow]

end Eigen

section Count

variable {n W : ℕ} {side : Fin n → Bool} {G : CapacityGraph (Fin n) W} {H₀ : Fin n → Fin n → ℕ}

/-- **At most `spCols n k` eigenvalues of `B` exceed `γ` in absolute value**, for a spread
residual. -/
theorem card_midSet_le {k : ℕ} (hk : 1 ≤ k) (hS : Spread side k G H₀)
    (hT : (Matrix.toEuclideanLin (layerB (spSigma n W) (layerW side G H₀))).IsSymmetric)
    (hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) :
    (midSet hT hd spGamma).card ≤ spCols n k := by
  have hfrob := frob_layerB_le hk hS (four_pow_spSigma n W)
  have hsum := sum_eigenvalues_sq hT hd
  have hγ : (0 : ℝ) < spGamma := by norm_num [spGamma]
  have hcount : ((midSet hT hd spGamma).card : ℝ) * spGamma ^ 2 ≤ 8 * n / k + 1 / 2 := by
    calc ((midSet hT hd spGamma).card : ℝ) * spGamma ^ 2
        = ∑ _a ∈ midSet hT hd spGamma, spGamma ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ midSet hT hd spGamma, hT.eigenvalues hd a ^ 2 :=
          Finset.sum_le_sum fun a ha => by
            have : spGamma < |hT.eigenvalues hd a| := by
              simp only [midSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha; exact ha
            rw [← sq_abs (hT.eigenvalues hd a)]
            exact pow_le_pow_left₀ hγ.le this.le 2
      _ ≤ ∑ a, hT.eigenvalues hd a ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
      _ = _ := hsum
      _ ≤ 8 * n / k + 1 / 2 := hfrob
  have hceil : (n : ℝ) / k ≤ ((n + k - 1) / k : ℕ) := by
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    rw [div_le_iff₀ hk']
    have : n ≤ k * ((n + k - 1) / k) := by
      have h1 := Nat.div_add_mod (n + k - 1) k
      have h2 := Nat.mod_lt (n + k - 1) (show 0 < k by omega)
      omega
    have : (n : ℝ) ≤ ((n + k - 1) / k : ℕ) * k := by
      rw [mul_comm]; exact_mod_cast this
    exact this
  have hreal : ((midSet hT hd spGamma).card : ℝ) ≤ spCols n k := by
    have h1 : ((midSet hT hd spGamma).card : ℝ) ≤ (8 * n / k + 1 / 2) / spGamma ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; exact hcount
    refine h1.trans ?_
    unfold spCols spGamma
    push_cast
    rw [div_le_iff₀ (by positivity)]
    have : 8 * (n : ℝ) / k ≤ 8 * ((n + k - 1) / k : ℕ) := by
      have := mul_le_mul_of_nonneg_left hceil (by norm_num : (0 : ℝ) ≤ 8)
      linarith [show 8 * (n : ℝ) / k = 8 * ((n : ℝ) / k) by ring]
    nlinarith
  exact_mod_cast hreal

end Count

/-! ## The test vector of a shore -/

section Shore

variable {n : ℕ} (σ : ℕ) (a : Fin n → Fin n → ℝ)

/-- `z = J₀^{-1} 1_X` on the active vertices, for a degree vector `d`. -/
def zvec (d : Fin n → ℝ) (X : Finset (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun v => if v ∈ X ∧ 0 < d v then 1 / jz σ (d v) else 0

/-- **`‖z‖² − zᵀ B z` is the cut of the weight matrix.** -/
theorem qform_zvec (ha : ∀ u v, a u v = a v u) (hpos : ∀ u v, 0 ≤ a u v)
    (hjz : ∀ v, 0 < degOf a v → 0 < jz σ (degOf a v)) (X : Finset (Fin n)) :
    ‖zvec σ (degOf a) X‖ ^ 2 - ⟪zvec σ (degOf a) X, Matrix.toEuclideanLin (layerB σ a) (zvec σ (degOf a) X)⟫ =
      (1 / 2) * ∑ u, ∑ v, a u v * (ind X u - ind X v) ^ 2 := by
  set z := zvec σ (degOf a) X
  set y : Fin n → ℝ := fun v => jz σ (degOf a v) * z.ofLp v
  have hy : ∀ v, y v = if v ∈ X ∧ 0 < degOf a v then 1 else 0 := by
    intro v
    simp only [y, z, zvec]
    split_ifs with h
    · rw [mul_one_div_cancel (hjz v h.2).ne']
    · simp
  rw [inner_toEuclideanLin, qform_layerB, EuclideanSpace.real_norm_sq_eq]
  have hz2 : ∑ u, z.ofLp u ^ 2 = ∑ u, (if 0 < degOf a u then z.ofLp u ^ 2 else 0) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : 0 < degOf a u
    · rw [ite_eq_left hu]
    · rw [ite_eq_right hu]; simp [z, zvec, hu]
  rw [hz2, sub_sub_cancel]
  change ∑ u, ∑ v, y u * lap a u v * y v = _
  rw [lap_form a ha]
  congr 1
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases ha0 : a u v = 0
  · simp [ha0]
  have hapos : 0 < a u v := lt_of_le_of_ne (hpos u v) (Ne.symm ha0)
  have hdu : 0 < degOf a u :=
    lt_of_lt_of_le hapos (Finset.single_le_sum (fun w _ => hpos u w) (Finset.mem_univ v))
  have hdv : 0 < degOf a v := by
    have := Finset.single_le_sum (fun w _ => hpos v w) (Finset.mem_univ u)
    rw [ha v u] at this
    exact lt_of_lt_of_le hapos this
  rw [hy u, hy v]
  simp only [ind, hdu, hdv, and_true]

theorem norm_zvec_sq_le (hσ : ∀ v, Real.sqrt (degOf a v) ≤ 2 ^ σ) (X : Finset (Fin n)) :
    ‖zvec σ (degOf a) X‖ ^ 2 ≤ n * 4 ^ σ := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hsq : (4 : ℝ) ^ σ = (2 ^ σ) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc ∑ u, (zvec σ (degOf a) X).ofLp u ^ 2 ≤ ∑ _u : Fin n, (4 : ℝ) ^ σ := Finset.sum_le_sum fun u _ => by
        simp only [zvec]
        split_ifs with h
        · have hj := jz_ge h.2 (hσ u)
          have hjpos : 0 < jz σ (degOf a u) := lt_of_lt_of_le (by positivity) hj
          rw [hsq, div_pow, one_pow]
          rw [div_le_iff₀ (by positivity)]
          have : (1 / 2 ^ σ : ℝ) ^ 2 ≤ jz σ (degOf a u) ^ 2 := pow_le_pow_left₀ (by positivity) hj 2
          rw [div_pow, one_pow] at this
          have h2 : (0 : ℝ) < (2 ^ σ) ^ 2 := by positivity
          rw [div_le_iff₀ h2] at this
          linarith
        · simp
    _ = n * 4 ^ σ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Shore

end

end CutQueryComplexity.Quantum.WeightedGlobalMinCut
