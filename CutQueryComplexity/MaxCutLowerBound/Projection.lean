import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Rational projections onto the row space of a masked matrix

For a rational matrix `B : Matrix ι E ℚ` and a set `J` of retained columns, `mask J B` sets
the other columns to zero, `gram J B = B_J B_Jᵀ`, and `proj J B = B_Jᵀ (B_J B_Jᵀ)⁻¹ B_J`.
When `gram J B` is invertible, `proj J B` is the orthogonal projection onto the row space of
`B_J`: it is symmetric and idempotent, fixes `B_J` (`mask_mul_proj`), has trace `|ι|`, and its
diagonal entries `ℓ_e = P_ee = ∑_a P_ea²` lie in `[0, 1]`; at most `|ι|` of them equal `1`,
and the corresponding rows are coordinate rows. Rows and columns outside `J` vanish.

Deleting a retained column `e` changes the Gram determinant by the factor `1 - ℓ_e`
(`det_gram_erase`, the matrix determinant lemma). For a `0/1` matrix the Gram determinant is an
integer, and the full one is at most `|ι|! |E|^|ι|` in absolute value.

These are the identities behind manuscript Lemma 2 (`Trimming.lean`).
-/

set_option autoImplicit false

namespace CutQueryComplexity.MaxCutLowerBound

open Matrix Finset

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]

/-- `B` with the columns outside `J` set to zero. -/
def mask (J : Finset E) (B : Matrix ι E ℚ) : Matrix ι E ℚ :=
  Matrix.of fun i e => if e ∈ J then B i e else 0

omit [Fintype ι] [DecidableEq ι] [Fintype E] in
@[simp] theorem mask_apply (J : Finset E) (B : Matrix ι E ℚ) (i : ι) (e : E) :
    mask J B i e = if e ∈ J then B i e else 0 := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem mask_univ (B : Matrix ι E ℚ) : mask Finset.univ B = B := by
  ext i e; simp

/-- The Gram matrix `B_J B_Jᵀ` of the retained columns. -/
def gram (J : Finset E) (B : Matrix ι E ℚ) : Matrix ι ι ℚ := mask J B * (mask J B)ᵀ

/-- `B_Jᵀ (B_J B_Jᵀ)⁻¹ B_J`. When `IsUnit (gram J B).det`, this is the orthogonal projection onto
the row space of `B_J`. Otherwise `(gram J B)⁻¹ = 0` in Mathlib's convention, and `proj J B = 0`. -/
noncomputable def proj (J : Finset E) (B : Matrix ι E ℚ) : Matrix E E ℚ :=
  (mask J B)ᵀ * (gram J B)⁻¹ * mask J B

variable {J : Finset E} {B : Matrix ι E ℚ}

omit [Fintype ι] [DecidableEq ι] in
theorem gram_transpose (J : Finset E) (B : Matrix ι E ℚ) : (gram J B)ᵀ = gram J B := by
  simp [gram, Matrix.transpose_mul]

theorem gram_inv_transpose (J : Finset E) (B : Matrix ι E ℚ) :
    ((gram J B)⁻¹)ᵀ = (gram J B)⁻¹ := by
  rw [transpose_nonsing_inv, gram_transpose]

theorem proj_transpose (J : Finset E) (B : Matrix ι E ℚ) : (proj J B)ᵀ = proj J B := by
  simp only [proj, Matrix.transpose_mul, transpose_transpose, gram_inv_transpose,
    Matrix.mul_assoc]

theorem proj_symm (J : Finset E) (B : Matrix ι E ℚ) (e a : E) : proj J B a e = proj J B e a := by
  rw [← transpose_apply (proj J B) e a, proj_transpose]

theorem mask_mul_proj (hH : IsUnit (gram J B).det) : mask J B * proj J B = mask J B := by
  have hg : mask J B * (mask J B)ᵀ = gram J B := rfl
  rw [proj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hg, mul_nonsing_inv _ hH, Matrix.one_mul]

theorem proj_mul_proj (hH : IsUnit (gram J B).det) : proj J B * proj J B = proj J B := by
  show (mask J B)ᵀ * (gram J B)⁻¹ * mask J B * proj J B = proj J B
  rw [Matrix.mul_assoc ((mask J B)ᵀ * (gram J B)⁻¹), mask_mul_proj hH]
  rfl

theorem trace_proj (hH : IsUnit (gram J B).det) :
    Matrix.trace (proj J B) = Fintype.card ι := by
  have hg : mask J B * (mask J B)ᵀ = gram J B := rfl
  rw [proj, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hg, mul_nonsing_inv _ hH,
    Matrix.trace_one]

/-- Rows outside `J` vanish. -/
theorem proj_apply_of_not_mem_left {e : E} (he : e ∉ J) (a : E) : proj J B e a = 0 := by
  simp [proj, mul_apply, he]

/-- Columns outside `J` vanish. -/
theorem proj_apply_of_not_mem_right {a : E} (ha : a ∉ J) (e : E) : proj J B e a = 0 := by
  simp [proj, mul_apply, ha]

/-- `B P = B_J P = B_J`. -/
theorem mul_proj (hH : IsUnit (gram J B).det) : B * proj J B = mask J B := by
  rw [← mask_mul_proj hH]
  ext i a
  simp only [mul_apply, mask_apply]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : e ∈ J
  · simp [he]
  · simp [he, proj_apply_of_not_mem_left he]

/-- `ℓ_e = P_ee = ∑_a P_ea²`. -/
theorem proj_diag_eq_sum_sq (hH : IsUnit (gram J B).det) (e : E) :
    proj J B e e = ∑ a, proj J B e a ^ 2 := by
  conv_lhs => rw [← proj_mul_proj hH]
  rw [mul_apply]
  exact sum_congr rfl fun a _ => by rw [proj_symm J B a e, sq]

theorem proj_diag_nonneg (hH : IsUnit (gram J B).det) (e : E) : 0 ≤ proj J B e e := by
  rw [proj_diag_eq_sum_sq hH]
  exact sum_nonneg fun a _ => sq_nonneg _

theorem proj_diag_le_one (hH : IsUnit (gram J B).det) (e : E) : proj J B e e ≤ 1 := by
  have h0 := proj_diag_nonneg hH e
  have hsq : proj J B e e ^ 2 ≤ proj J B e e := by
    conv_rhs => rw [proj_diag_eq_sum_sq hH]
    exact single_le_sum (f := fun a => proj J B e a ^ 2) (fun a _ => sq_nonneg _) (mem_univ e)
  nlinarith

/-- A unit diagonal entry forces a coordinate row. -/
theorem proj_row_of_diag_one (hH : IsUnit (gram J B).det) {e : E} (h1 : proj J B e e = 1)
    {a : E} (ha : a ≠ e) : proj J B e a = 0 := by
  have hs := proj_diag_eq_sum_sq hH e
  rw [← add_sum_erase _ _ (mem_univ e), h1] at hs
  have hz : ∑ x ∈ univ.erase e, proj J B e x ^ 2 = 0 := by linarith
  have := (sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg (proj J B e x))).mp hz a
    (mem_erase.mpr ⟨ha, mem_univ a⟩)
  exact pow_eq_zero_iff (two_ne_zero) |>.mp this

theorem proj_mulVec_of_diag_one (hH : IsUnit (gram J B).det) {e : E} (h1 : proj J B e e = 1)
    (x : E → ℚ) : (proj J B *ᵥ x) e = x e := by
  rw [mulVec, dotProduct, sum_eq_single e (fun a _ ha => by rw [proj_row_of_diag_one hH h1 ha,
    zero_mul]) (fun h => absurd (mem_univ e) h), h1, one_mul]

/-- At most `|ι|` diagonal entries equal one, since the trace is `|ι|`. -/
theorem card_diag_one_le (hH : IsUnit (gram J B).det) :
    (univ.filter fun e => proj J B e e = 1).card ≤ Fintype.card ι := by
  have h : ((univ.filter fun e => proj J B e e = 1).card : ℚ) ≤ Fintype.card ι := by
    calc ((univ.filter fun e => proj J B e e = 1).card : ℚ)
        = ∑ e ∈ univ.filter (fun e => proj J B e e = 1), proj J B e e := by
          rw [card_eq_sum_ones, Nat.cast_sum]
          exact sum_congr rfl fun e he => by rw [(mem_filter.mp he).2]; simp
      _ ≤ ∑ e, proj J B e e :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun e _ _ => proj_diag_nonneg hH e
      _ = Fintype.card ι := by rw [← trace_proj hH]; rfl
  exact_mod_cast h

/-! ## Deleting one column -/

omit [Fintype ι] [DecidableEq ι] in
/-- Deleting a retained column subtracts a rank-one term from the Gram matrix. -/
theorem gram_erase {e : E} (he : e ∈ J) :
    gram (J.erase e) B =
      gram J B - replicateCol Unit (fun i => B i e) * replicateRow Unit (fun i => B i e) := by
  ext i j
  rw [Matrix.sub_apply]
  simp only [gram, mul_apply, transpose_apply, mask_apply, replicateCol_apply,
    replicateRow_apply, Fintype.sum_unique]
  have hsplit : ∀ K : Finset E, (∑ a, (if a ∈ K then B i a else 0) * (if a ∈ K then B j a else 0))
      = ∑ a ∈ K, B i a * B j a := by
    intro K
    rw [← sum_filter_add_sum_filter_not univ (· ∈ K)]
    have h1 : ∑ a ∈ univ.filter (· ∈ K), (if a ∈ K then B i a else 0) *
        (if a ∈ K then B j a else 0) = ∑ a ∈ univ.filter (· ∈ K), B i a * B j a :=
      sum_congr rfl fun a ha => by simp [(mem_filter.mp ha).2]
    have h2 : ∑ a ∈ univ.filter (fun a => ¬ a ∈ K), (if a ∈ K then B i a else 0) *
        (if a ∈ K then B j a else 0) = 0 :=
      sum_eq_zero fun a ha => by simp [(mem_filter.mp ha).2]
    rw [h1, h2, add_zero]
    congr 1
    ext a; simp
  rw [hsplit, hsplit, ← sum_erase_add _ _ he]
  ring

/-- `ℓ_e = bᵀ H⁻¹ b` for a retained column `b`. -/
theorem proj_diag_eq_quadForm {e : E} (he : e ∈ J) :
    proj J B e e = (replicateRow Unit (fun i => B i e) * (gram J B)⁻¹ *
      replicateCol Unit (fun i => B i e)) () () := by
  simp [proj, mul_apply, he, replicateRow_apply, replicateCol_apply]

/-- The matrix determinant lemma for a rank-one downdate. -/
theorem det_sub_column {κ : Type*} [Fintype κ] [DecidableEq κ]
    (H : Matrix κ κ ℚ) (hH : IsUnit H.det) (b : κ → ℚ) :
    (H - replicateCol Unit b * replicateRow Unit b).det =
      H.det * (1 - (replicateRow Unit b * H⁻¹ * replicateCol Unit b) () ()) := by
  have h := Matrix.det_add_mul (-(replicateCol Unit b)) (replicateRow Unit b) hH
  simpa only [Matrix.neg_mul, Matrix.mul_neg, ← sub_eq_add_neg,
    Matrix.det_unique, Matrix.sub_apply, Matrix.one_apply_eq] using h

/-- Deleting a retained column `e` multiplies the Gram determinant by `1 - ℓ_e`. -/
theorem det_gram_erase (hH : IsUnit (gram J B).det) {e : E} (he : e ∈ J) :
    (gram (J.erase e) B).det = (gram J B).det * (1 - proj J B e e) := by
  rw [gram_erase he, det_sub_column _ hH, proj_diag_eq_quadForm he]

/-! ## Integrality and the initial determinant -/

/-- A matrix with integer entries has an integer determinant. -/
theorem det_isInt {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℚ)
    (hM : ∀ i j, ∃ z : ℤ, M i j = z) : ∃ z : ℤ, M.det = z := by
  choose Z hZ using hM
  refine ⟨(Matrix.of Z).det, ?_⟩
  have hMZ : M = (Int.castRingHom ℚ).mapMatrix (Matrix.of Z) := by
    ext i j; simp [hZ]
  rw [hMZ, ← RingHom.map_det]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem gram_isInt (hB : ∀ i e, B i e = 0 ∨ B i e = 1) (J : Finset E) (i j : ι) :
    ∃ z : ℤ, gram J B i j = z := by
  have hBz : ∀ i e, ∃ z : ℤ, B i e = z := fun i e => by
    rcases hB i e with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
  choose Bz hBz using hBz
  refine ⟨∑ a, (if a ∈ J then Bz i a else 0) * (if a ∈ J then Bz j a else 0), ?_⟩
  simp only [gram, mul_apply, transpose_apply, mask_apply, hBz]
  push_cast
  rfl

/-- The Gram determinant of a `0/1` matrix is a nonzero integer whenever it is nonzero, so its
absolute value is at least one. -/
theorem one_le_abs_det_gram (hB : ∀ i e, B i e = 0 ∨ B i e = 1) (hH : IsUnit (gram J B).det) :
    1 ≤ |(gram J B).det| := by
  obtain ⟨z, hz⟩ := det_isInt (gram J B) (gram_isInt hB J)
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hH.ne_zero (by simpa using hz)
  rw [hz]
  exact_mod_cast Int.one_le_abs hz0

omit [Fintype ι] [DecidableEq ι] in
theorem abs_gram_univ_le (hB : ∀ i e, B i e = 0 ∨ B i e = 1) (i j : ι) :
    |gram Finset.univ B i j| ≤ Fintype.card E := by
  simp only [gram, mask_univ, mul_apply, transpose_apply]
  calc |∑ a, B i a * B j a| ≤ ∑ a, |B i a * B j a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : E, (1 : ℚ) := sum_le_sum fun a _ => by
        rcases hB i a with h | h <;> rcases hB j a with h' | h' <;> simp [h, h']
    _ = Fintype.card E := by simp

/-- `|det (B Bᵀ)| ≤ |ι|! |E|^|ι|` for a `0/1` matrix. -/
theorem abs_det_gram_univ_le (hB : ∀ i e, B i e = 0 ∨ B i e = 1) :
    |(gram Finset.univ B).det| ≤
      ((Fintype.card ι).factorial : ℚ) * (Fintype.card E : ℚ) ^ Fintype.card ι := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs) (A := gram Finset.univ B)
    (x := (Fintype.card E : ℚ)) (fun i j => abs_gram_univ_le hB i j)
  simpa [nsmul_eq_mul] using h

/-- An invertible Gram matrix has at most as many rows as columns. -/
theorem card_le_of_isUnit_gram (hH : IsUnit (gram J B).det) :
    Fintype.card ι ≤ Fintype.card E := by
  have h1 : (gram J B).rank = Fintype.card ι :=
    Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr hH)
  have h2 : (gram J B).rank ≤ (mask J B).rank := Matrix.rank_mul_le_left _ _
  have h3 : (mask J B).rank ≤ Fintype.card E := Matrix.rank_le_card_width _
  omega

/-- Linearly independent rows give an invertible Gram matrix. -/
theorem isUnit_det_gram_univ (hli : LinearIndependent ℚ B) :
    IsUnit (gram Finset.univ B).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hBv⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr h0
  have hdot : (Bᵀ *ᵥ v) ⬝ᵥ (Bᵀ *ᵥ v) = 0 := by
    have : v ⬝ᵥ ((B * Bᵀ) *ᵥ v) = 0 := by
      simp only [gram, mask_univ] at hBv
      rw [hBv, dotProduct_zero]
    rwa [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose] at this
  have hz : v ᵥ* B = 0 := by
    rw [← mulVec_transpose]; exact dotProduct_self_eq_zero.mp hdot
  rw [vecMul_eq_sum] at hz
  exact hv (funext (Fintype.linearIndependent_iff.mp hli v hz))

end CutQueryComplexity.MaxCutLowerBound
