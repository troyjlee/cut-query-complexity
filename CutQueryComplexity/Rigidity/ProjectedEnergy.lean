import CutQueryComplexity.Rigidity.Packing

/-! # A bound on the missing rank

At a site, project away the row space contributed by discarded columns.
The retained error pays for the other directions. The squared operator
norm of the diagonal signal bounds the cost of each discarded direction.
-/

set_option autoImplicit false
noncomputable section
namespace CutQueryComplexity.Rigidity
open Finset Matrix
variable {E : Type} [Fintype E]

def sqEnergy (M : Matrix E E ℝ) := ∑ i, ∑ j, M i j ^ 2

theorem sqEnergy_trace (M : Matrix E E ℝ) : sqEnergy M = (M * Mᵀ).trace := by
  simp only [sqEnergy, trace, diag_apply, mul_apply, transpose_apply, sq]

theorem sqEnergy_nonneg (M : Matrix E E ℝ) : 0 ≤ sqEnergy M :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem sqEnergy_transpose (M : Matrix E E ℝ) : sqEnergy Mᵀ = sqEnergy M := by
  rw [sqEnergy_trace, sqEnergy_trace, transpose_transpose, trace_mul_comm]

variable [DecidableEq E]

theorem complement_projection {P : Matrix E E ℝ} (hs : Pᵀ = P) (hp : P * P = P) :
    (1 - P)ᵀ = 1 - P ∧ (1 - P) * (1 - P) = 1 - P := by
  simp only [transpose_sub, transpose_one, hs, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, Matrix.one_mul, hp, sub_self, sub_zero, and_self]

theorem sqEnergy_split (M : Matrix E E ℝ) {P : Matrix E E ℝ} (hs : Pᵀ = P)
    (hp : P * P = P) :
    sqEnergy (M * P) + sqEnergy (M * (1 - P)) = sqEnergy M := by
  have h (Q : Matrix E E ℝ) (h1 : Qᵀ = Q) (h2 : Q * Q = Q) :
      sqEnergy (M * Q) = (M * Q * Mᵀ).trace := by
    rw [sqEnergy_trace, transpose_mul, h1, ← Matrix.mul_assoc, Matrix.mul_assoc M Q Q, h2]
  obtain ⟨hc, hd⟩ := complement_projection hs hp
  rw [h P hs hp, h _ hc hd, ← trace_add, ← Matrix.add_mul, ← Matrix.mul_add,
    add_sub_cancel, Matrix.mul_one, sqEnergy_trace]

theorem sqEnergy_contract (M : Matrix E E ℝ) {P : Matrix E E ℝ} (hs : Pᵀ = P)
    (hp : P * P = P) : sqEnergy (M * P) ≤ sqEnergy M :=
  (le_add_of_nonneg_right (sqEnergy_nonneg _)).trans_eq (sqEnergy_split M hs hp)

private theorem sqEnergy_cap (d : E → ℝ) (hd : ∀ i, |d i| ≤ 1/2) (M : Matrix E E ℝ) :
    sqEnergy (diagonal d * M) ≤ (1/4) * sqEnergy M := by
  simp only [sqEnergy, diagonal_mul, mul_pow, mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h := pow_le_pow_left₀ (abs_nonneg _) (hd i) 2
  rw [sq_abs] at h
  linarith

private theorem mask_rank (k : E → ℝ) (hk : ∀ i, k i = 0 ∨ k i = 1) :
    ((diagonal (fun i => 1-k i)).rank : ℝ) = ∑ i, (1-k i) := by
  classical
  rw [rank_diagonal, Fintype.card_subtype, ← sum_boole]
  apply sum_congr rfl
  intro i _
  rcases hk i with h|h <;> simp [h]

theorem projected_energy (d : E → ℝ) (hd : ∀ i, |d i| ≤ 1/2)
    (H Q : Matrix E E ℝ) (hs : Qᵀ = Q) (hp : Q*Q = Q)
    (h : diagonal d * Q = H * Q) (k : E → ℝ) (hk : ∀ i, k i = 0 ∨ k i = 1) :
    sqEnergy (diagonal d * Q) ≤ sqEnergy (H * diagonal k) + 1/4 * ∑ i, (1-k i) := by
  let B := diagonal (fun i => 1 - k i)
  obtain ⟨R,hr,hi,hb,ht⟩ := row_projection (B * Q)
  obtain ⟨hc,he⟩ := complement_projection hr hi
  have hl : sqEnergy (diagonal d * Q * R) ≤ 1/4 * ∑ i, (1-k i) := by
    have hq : sqEnergy (Q * R) ≤ sqEnergy R := by
      rw [← sqEnergy_transpose (Q * R), transpose_mul, hs, hr]
      exact sqEnergy_contract R hs hp
    rw [Matrix.mul_assoc]
    refine (sqEnergy_cap d hd _).trans (mul_le_mul_of_nonneg_left (hq.trans ?_) (by norm_num))
    rw [sqEnergy_trace, hr, hi, ht, ← mask_rank k hk]
    exact Nat.cast_le.mpr (rank_mul_le_left _ _)
  have hu : sqEnergy (diagonal d * Q * (1-R)) ≤ sqEnergy (H * diagonal k) := by
    have hK : diagonal k = 1 - B := by
      ext i j
      by_cases hij : i = j
      · subst j; simp [B]
      · simp [B, hij]
    have hm : H * diagonal k * Q * (1-R) = diagonal d * Q * (1-R) := by
      rw [h, hK, Matrix.mul_sub H, Matrix.mul_one, Matrix.sub_mul, Matrix.sub_mul,
        Matrix.mul_assoc H B Q, Matrix.mul_assoc H (B*Q), Matrix.mul_sub (B*Q), hb,
        Matrix.mul_one, sub_self, Matrix.mul_zero, sub_zero]
    rw [← hm]
    exact (sqEnergy_contract _ hc he).trans (sqEnergy_contract _ hs hp)
  rw [← sqEnergy_split (diagonal d * Q) hr hi, add_comm]
  exact add_le_add hu hl

end CutQueryComplexity.Rigidity
