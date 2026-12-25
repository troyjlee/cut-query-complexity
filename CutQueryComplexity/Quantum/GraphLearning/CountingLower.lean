import CutQueryComplexity.Quantum.Model
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Counting lower bound for graph learning

A query depending on J effective addresses and L possible answers has a
linear decomposition into 1+|J||L| input-dependent scalar coefficients.
After q queries the state has an expansion with at most that many to the
power q terms. The output-probability matrix factors through pairs of these
terms. If all distinct inputs are recovered with probability >1/2 its
diagonal dominance forces full rank. This holds for arbitrary workspace and
interleaved unitaries in the native answer-swap model.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace CutQueryComplexity.Quantum.GraphLearning
noncomputable section
open QuantumQueryComplexity
open Finset Matrix
open scoped Matrix Classical

variable {I A W O X J L : Type}
  [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
  [Fintype O] [DecidableEq O] [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]

abbrev Piece (J L : Type) := Option (J × L)

def pieceCoeff (read : X → J → L) (x : X) : Piece J L → ℝ
  | none => 1
  | some (j,l) => if read x j = l then 1 else 0

def pieceApply (sel : I → J) (enc : L → A) (z : Piece J L)
    (ψ : QBasis I A W → ℂ) (p : QBasis I A W) : ℂ :=
  match z, p with
  | none, (none,t,w) => ψ (none,t,w)
  | some (j,l), (some i,t,w) =>
      if sel i = j then ψ (some i, Equiv.swap none (some (enc l)) t,w) else 0
  | _, _ => 0

theorem pieceApply_sum_smul (sel : I → J) (enc : L → A)
    (z : Piece J L) {H : Type} [Fintype H] (c : H → ℂ)
    (v : H → QBasis I A W → ℂ) :
    pieceApply sel enc z (∑ h, c h • v h) =
      ∑ h, c h • pieceApply sel enc z (v h) := by
  funext p
  rcases p with ⟨_ | i,t,w⟩ <;> cases z with
  | none => simp [pieceApply, Pi.smul_apply]
  | some jl =>
    rcases jl with ⟨j,l⟩
    simp only [pieceApply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    try split_ifs
    all_goals simp

theorem oracle_expand (sel : I → J) (enc : L → A) (read : X → J → L)
    (x : X) (ψ : QBasis I A W → ℂ) :
    oracleMat (enc ∘ read x ∘ sel) *ᵥ ψ =
      ∑ z : Piece J L, (pieceCoeff read x z : ℂ) • pieceApply sel enc z ψ := by
  funext p
  rw [oracleMat_mulVec_apply]
  rcases p with ⟨_ | i,t,w⟩
  · simp [Fintype.sum_option, pieceCoeff, pieceApply, Pi.smul_apply]
  · simp [Fintype.sum_option, Fintype.sum_prod_type, pieceCoeff, pieceApply, Pi.smul_apply,
      Function.comp_def, mul_ite]
    rw [Finset.sum_eq_single (read x (sel i))]
    · simp
    · intro l _ hl
      simp [Ne.symm hl]
    · simp


theorem state_expansion (Alg : QAlg I A O W) (sel : I → J) (enc : L → A)
    (read : X → J → L) (q : ℕ) :
    ∃ (H : Type) (_ : Fintype H) (c : X → H → ℝ) (v : H → QBasis I A W → ℂ),
      Fintype.card H = (Fintype.card (Piece J L))^q ∧
      ∀ x, Alg.state (enc ∘ read x ∘ sel) q = ∑ h, (c x h : ℂ) • v h := by
  induction q with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ _ => 1, fun _ => Alg.step 0 *ᵥ Alg.init, ?_, ?_⟩
    · simp
    · intro x; simp
  | succ q ih =>
    obtain ⟨H,hH,c,v,hcard,hrun⟩ := ih
    refine ⟨Piece J L × H, inferInstance,
      (fun x zh => pieceCoeff read x zh.1 * c x zh.2),
      (fun zh => Alg.step (q+1) *ᵥ pieceApply sel enc zh.1 (v zh.2)), ?_, ?_⟩
    · simp [hcard, pow_succ, Nat.mul_comm]
    · intro x
      rw [QAlg.state_succ, hrun, oracle_expand]
      simp_rw [pieceApply_sum_smul, Finset.smul_sum, Matrix.mulVec_sum, Matrix.mulVec_smul,
        ← mul_smul, ← Complex.ofReal_mul]
      rw [Fintype.sum_prod_type]

private theorem normSq_expansion {H : Type} [Fintype H] (c : H → ℝ) (v : H → ℂ) :
    Complex.normSq (∑ h, (c h : ℂ) * v h) =
      ∑ h : H, ∑ j : H, (c h * c j) * (v h * star (v j)).re := by
  have h : Complex.normSq (∑ h, (c h : ℂ) * v h) =
      ((∑ h, (c h : ℂ) * v h) * star (∑ h, (c h : ℂ) * v h)).re := by
    rw [Complex.star_def, Complex.mul_conj]
    simp
  rw [h]
  simp only [star_sum, star_mul, Complex.star_def, Complex.conj_ofReal, Finset.sum_mul,
    Finset.mul_sum, Complex.re_sum]
  apply sum_congr rfl
  intro h _
  apply sum_congr rfl
  intro j _
  simp [Complex.mul_re]
  ring

/-- Abstract cardinality lower bound, including duplicated addresses and
irrelevant answer-register letters. -/
theorem reconstruction_counting_lower (Alg : QAlg I A O W)
    (sel : I → J) (enc : L → A) (read : X → J → L)
    (target : X → O) (hinj : Function.Injective target) (q : ℕ)
    (hs : ∀ x, (2/3 : ℝ) ≤ Alg.prob (enc ∘ read x ∘ sel) q (target x)) :
    Fintype.card X ≤ (1 + Fintype.card J * Fintype.card L)^(2*q) := by
  obtain ⟨H,hH,c,v,hcard,hrun⟩ := state_expansion Alg sel enc read q
  let P : Matrix X X ℝ := fun x y => Alg.prob (enc ∘ read x ∘ sel) q (target y)
  let C : Matrix X (H × H) ℝ := fun x ij => c x ij.1 * c x ij.2
  let V : Matrix (H × H) X ℝ := fun ij y =>
      ∑ p : QBasis I A W, if Alg.readout p = target y then
        (v ij.1 p * star (v ij.2 p)).re else 0
  have hfactor : P = C*V := by
    ext x y
    change Alg.prob (enc ∘ read x ∘ sel) q (target y) = (C*V) x y
    rw [Matrix.mul_apply, QAlg.prob, hrun]
    simp only [qProb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, normSq_expansion, C, V,
      Finset.mul_sum]
    rw [sum_comm (s := (univ : Finset (H × H))) (t := (univ : Finset (QBasis I A W)))]
    apply sum_congr rfl
    intro p _
    rw [Fintype.sum_prod_type]
    split_ifs <;> simp
  have hrows : ∀ x, ∑ y, P x y ≤ 1 := by
    intro x
    have hr : ∑ y, P x y = ∑ o ∈ univ.image target, Alg.prob (enc ∘ read x ∘ sel) q o := by
      rw [sum_image (fun a _ b _ h => hinj h)]
    rw [hr]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun o _ _ => Alg.prob_nonneg _ _ _)).trans (show ∑ o, Alg.prob (enc ∘ read x ∘ sel) q o = 1 from
        sum_qProb_eq_one (Alg.state_isQState _ _) _).le
  have hdet : P.det ≠ 0 := by
    apply det_ne_zero_of_sum_row_lt_diag
    intro x
    have hn : ∀ y, 0 ≤ P x y := fun y => Alg.prob_nonneg _ _ _
    simp only [Real.norm_eq_abs, abs_of_nonneg (hn _)]
    have htotal := hrows x
    have hd : (2/3 : ℝ) ≤ P x x := hs x
    rw [sum_erase_eq_sub (mem_univ x)]
    linarith
  have hrank := Matrix.rank_of_det_ne_zero hdet
  rw [hfactor] at hrank
  have hle := (rank_mul_le_left C V).trans (rank_le_card_width C)
  rw [hrank, Fintype.card_prod, hcard, ← pow_add, show q+q=2*q by omega,
    Fintype.card_option, Fintype.card_prod, Nat.add_comm] at hle
  exact hle

#print axioms reconstruction_counting_lower

end
end CutQueryComplexity.Quantum.GraphLearning
