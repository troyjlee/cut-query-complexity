import CutQueryComplexity.MaxCutLowerBound.Projection
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Column trimming (manuscript Lemma 2)

Let `B : Matrix ι E ℚ` have `0/1` entries and linearly independent rows, `r = |ι|`,
`N = |E|`, and `0 < τ < 1`. Starting from all columns, repeatedly delete a retained column `e`
whose leverage `ℓ_e = P_ee` satisfies `τ < ℓ_e < 1`. Each deletion multiplies the Gram
determinant by `1 - ℓ_e < 1 - τ` and keeps it nonzero (`det_gram_erase`). The determinant is a
nonzero integer throughout, so at least one in absolute value, and initially at most
`r! N^r ≤ N^(2r)`. Hence after `d` deletions `1 ≤ (1 - τ)^d N^(2r)`, which gives
`d τ ≤ 2 r ln N` (`exists_trim`). The manuscript's bound `r ln N / τ` uses Hadamard's inequality;
the cruder permutation-expansion bound costs only the factor two.

On the final set `J` every retained column has `ℓ_e ≤ τ` or `ℓ_e = 1` (`Settled`).
-/

set_option autoImplicit false

namespace CutQueryComplexity.MaxCutLowerBound

open Matrix Finset

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]

/-- Every retained column has leverage at most `τ` or exactly one. -/
def Settled (J : Finset E) (B : Matrix ι E ℚ) (τ : ℝ) : Prop :=
  ∀ e ∈ J, ((proj J B e e : ℚ) : ℝ) ≤ τ ∨ proj J B e e = 1

/-- The deletion process, by induction on the number of retained columns. -/
theorem trim_aux (B : Matrix ι E ℚ) (τ : ℝ) :
    ∀ (m : ℕ) (J : Finset E), J.card = m → IsUnit (gram J B).det →
      ∃ J' ⊆ J, IsUnit (gram J' B).det ∧ Settled J' B τ ∧
        |((gram J' B).det : ℝ)| ≤ (1 - τ) ^ (J.card - J'.card) * |((gram J B).det : ℝ)| := by
  intro m
  induction m with
  | zero =>
    intro J hJ hH
    refine ⟨J, subset_refl _, hH, ?_, by simp⟩
    intro e he
    rw [card_eq_zero.mp hJ] at he
    simp at he
  | succ m ih =>
    intro J hJ hH
    by_cases hall : Settled J B τ
    · exact ⟨J, subset_refl _, hH, hall, by simp⟩
    · simp only [Settled, not_forall, not_or, not_le] at hall
      obtain ⟨e, he, hgt, hne⟩ := hall
      have hlt1 : proj J B e e < 1 := lt_of_le_of_ne (proj_diag_le_one hH e) hne
      have hdet := det_gram_erase hH he
      have hfac : (1 : ℚ) - proj J B e e ≠ 0 := by linarith
      have hH' : IsUnit (gram (J.erase e) B).det := by
        rw [hdet]
        exact hH.mul (isUnit_iff_ne_zero.mpr hfac)
      have hcard : (J.erase e).card = m := by rw [card_erase_of_mem he, hJ]; rfl
      obtain ⟨J', hJ'sub, hH'', hset, hbound⟩ := ih (J.erase e) hcard hH'
      refine ⟨J', hJ'sub.trans (erase_subset _ _), hH'', hset, ?_⟩
      have hJ'card : J'.card ≤ m := hcard ▸ card_le_card hJ'sub
      have hlt1' : ((proj J B e e : ℚ) : ℝ) < 1 := by exact_mod_cast hlt1
      have habs : |((gram (J.erase e) B).det : ℝ)| =
          |((gram J B).det : ℝ)| * (1 - ((proj J B e e : ℚ) : ℝ)) := by
        rw [hdet]
        push_cast
        rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 - ((proj J B e e : ℚ) : ℝ))]
      rw [habs, hcard] at hbound
      rw [hJ, show m + 1 - J'.card = (m - J'.card) + 1 by omega, pow_succ]
      have hA : 0 ≤ |((gram J B).det : ℝ)| := abs_nonneg _
      have hP : 0 ≤ (1 - τ) ^ (m - J'.card) := pow_nonneg (by linarith) _
      calc |((gram J' B).det : ℝ)|
          ≤ (1 - τ) ^ (m - J'.card) * (|((gram J B).det : ℝ)| *
              (1 - ((proj J B e e : ℚ) : ℝ))) := hbound
        _ ≤ (1 - τ) ^ (m - J'.card) * (|((gram J B).det : ℝ)| * (1 - τ)) := by
            gcongr
        _ = (1 - τ) ^ (m - J'.card) * (1 - τ) * |((gram J B).det : ℝ)| := by ring

/-- **Manuscript Lemma 2.** For a `0/1` matrix with invertible Gram matrix there is a set `J` of
retained columns with invertible Gram matrix, every retained leverage in `[0, τ] ∪ {1}`, and at
most `2 r ln N / τ` deleted columns. -/
theorem exists_trim (B : Matrix ι E ℚ) (hB : ∀ i e, B i e = 0 ∨ B i e = 1)
    (hH : IsUnit (gram univ B).det) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∃ J : Finset E, IsUnit (gram J B).det ∧ Settled J B τ ∧
      (Jᶜ.card : ℝ) * τ ≤ 2 * Fintype.card ι * Real.log (Fintype.card E) := by
  obtain ⟨J, -, hHJ, hset, hbound⟩ := trim_aux B τ _ (univ : Finset E) rfl hH
  refine ⟨J, hHJ, hset, ?_⟩
  set r := Fintype.card ι
  set N := Fintype.card E
  set d := Jᶜ.card
  have hd : (univ : Finset E).card - J.card = d := by simp only [d, card_compl, card_univ]
  rw [hd] at hbound
  have hrN : r ≤ N := card_le_of_isUnit_gram hH
  -- `1 ≤ |det H_J| ≤ (1-τ)^d |det H| ≤ (1-τ)^d N^(2r)`.
  have hone : (1 : ℝ) ≤ |((gram J B).det : ℝ)| := by
    have := one_le_abs_det_gram hB hHJ
    exact_mod_cast this
  have hinit : |((gram univ B).det : ℝ)| ≤ (N : ℝ) ^ (2 * r) := by
    have h := abs_det_gram_univ_le hB (ι := ι) (E := E) (B := B)
    have h' : |((gram univ B).det : ℝ)| ≤ (r.factorial : ℝ) * (N : ℝ) ^ r := by
      exact_mod_cast h
    have hfac : (r.factorial : ℝ) ≤ (N : ℝ) ^ r := by
      have h1 : r.factorial ≤ N ^ r :=
        (Nat.factorial_le_pow r).trans (Nat.pow_le_pow_left hrN r)
      exact_mod_cast h1
    calc |((gram univ B).det : ℝ)| ≤ (r.factorial : ℝ) * (N : ℝ) ^ r := h'
      _ ≤ (N : ℝ) ^ r * (N : ℝ) ^ r := by gcongr
      _ = (N : ℝ) ^ (2 * r) := by rw [← pow_add]; ring_nf
  have hτ' : 0 < 1 - τ := by linarith
  have hpow : 0 < (1 - τ) ^ d := pow_pos hτ' d
  have h1 : (1 : ℝ) ≤ (1 - τ) ^ d * (N : ℝ) ^ (2 * r) :=
    hone.trans (hbound.trans (mul_le_mul_of_nonneg_left hinit hpow.le))
  have hNpos : 0 < (N : ℝ) ^ (2 * r) := by
    by_contra hle
    push Not at hle
    have := mul_nonpos_of_nonneg_of_nonpos hpow.le hle
    linarith
  have hlog := Real.log_le_log zero_lt_one h1
  rw [Real.log_one, Real.log_mul hpow.ne' hNpos.ne', Real.log_pow, Real.log_pow] at hlog
  have hl : Real.log (1 - τ) ≤ -τ := by
    have := Real.log_le_sub_one_of_pos hτ'
    linarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have : (d : ℝ) * Real.log (1 - τ) ≤ (d : ℝ) * (-τ) := mul_le_mul_of_nonneg_left hl hd0
  push_cast at hlog
  nlinarith

end CutQueryComplexity.MaxCutLowerBound
