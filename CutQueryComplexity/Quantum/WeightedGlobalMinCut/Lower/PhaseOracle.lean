import CutQueryComplexity.Quantum.Model
import CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower.PhaseDiameter
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

set_option autoImplicit false

/-! # The native cut oracle as two phase queries

The native oracle swaps the blank answer with the value `a i`. Write `τ_a` for the map adding `a i`
to a non-blank answer. Then `O_a = τ_a X τ_a⁻¹`, where `X` swaps blank and `0`, and the Fourier
transform `F` of the answer register (fixing the blank) turns `τ_a` into a diagonal phase:
`τ_a = Fᴴ D_a F`. So one native query is two phase queries, `D_{-a}` and `D_a`, around
input-independent gates (`regF_oracle`). No extra workspace is needed.
-/

open scoped Matrix Kronecker
open QuantumQueryComplexity

namespace CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower

noncomputable section

section Answer

variable {q : ℕ} [NeZero q]

/-- An answer as a residue. -/
def toZ (a : Fin q) : ZMod q := (a.val : ZMod q)

omit [NeZero q] in
theorem toZ_add (a b : Fin q) : toZ (a + b) = toZ a + toZ b := by
  simp only [toZ, Fin.val_add]
  rw [ZMod.natCast_mod]
  push_cast
  rfl

/-- Answers and residues. -/
def finZ : Fin q ≃ ZMod q where
  toFun := toZ
  invFun x := ⟨x.val, ZMod.val_lt x⟩
  left_inv a := by
    apply Fin.ext
    simp [toZ, ZMod.val_natCast_of_lt a.isLt]
  right_inv x := by simp [toZ]

/-- Orthogonality of the characters. -/
theorem sum_chi_mul (b : ZMod q) :
    ∑ ℓ : Fin q, (ZMod.stdAddChar (toZ ℓ * b) : ℂ) = if b = 0 then (q : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (R := ZMod q) (ψ := (ZMod.stdAddChar : AddChar (ZMod q) ℂ)) b
    (ZMod.isPrimitive_stdAddChar q)
  rw [ZMod.card] at h
  have e : (if b = 0 then (q : ℂ) else 0) = ((if b = 0 then q else 0 : ℕ) : ℂ) := by
    split_ifs <;> simp
  rw [e, ← h]
  exact Equiv.sum_comp finZ (fun x => (ZMod.stdAddChar (x * b) : ℂ))

/-- The Fourier transform of an answer register, fixing the blank. -/
def ansFourier (q : ℕ) [NeZero q] : Matrix (Option (Fin q)) (Option (Fin q)) ℂ := fun r r' =>
  match r, r' with
  | none, none => 1
  | some ℓ, some c => ((Real.sqrt q)⁻¹ : ℝ) * ZMod.stdAddChar (toZ ℓ * toZ c)
  | _, _ => 0

@[simp] theorem ansFourier_none_none : ansFourier q none none = 1 := rfl
@[simp] theorem ansFourier_none_some (c : Fin q) : ansFourier q none (some c) = 0 := rfl
@[simp] theorem ansFourier_some_none (c : Fin q) : ansFourier q (some c) none = 0 := rfl
@[simp] theorem ansFourier_some_some (ℓ c : Fin q) : ansFourier q (some ℓ) (some c) =
    ((Real.sqrt q)⁻¹ : ℝ) * ZMod.stdAddChar (toZ ℓ * toZ c) := rfl

theorem star_chi (x : ZMod q) : star (ZMod.stdAddChar x : ℂ) = ZMod.stdAddChar (-x) := by
  rw [AddChar.map_neg_eq_inv, Complex.star_def, Complex.inv_def]
  have h := norm_stdAddChar x
  simp [Complex.normSq_eq_norm_sq, h]

theorem ansFourier_mem_unitaryGroup : ansFourier q ∈ Matrix.unitaryGroup (Option (Fin q)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  ext r r'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_option]
  cases r with
  | none =>
      cases r' with
      | none => simp
      | some c => simp
  | some c =>
      cases r' with
      | none => simp
      | some c' =>
          have hterm : ∀ ℓ : Fin q,
              star (((Real.sqrt q)⁻¹ : ℝ) * (ZMod.stdAddChar (toZ ℓ * toZ c) : ℂ)) *
                (((Real.sqrt q)⁻¹ : ℝ) * ZMod.stdAddChar (toZ ℓ * toZ c')) =
              ((q : ℂ))⁻¹ * ZMod.stdAddChar (toZ ℓ * (toZ c' - toZ c)) := by
            intro ℓ
            have hs : ((Real.sqrt q)⁻¹ : ℝ) * ((Real.sqrt q)⁻¹ : ℝ) = (q : ℝ)⁻¹ := by
              rw [← mul_inv, Real.mul_self_sqrt hq.le]
            have hsC : (((Real.sqrt q)⁻¹ : ℝ) : ℂ) * (((Real.sqrt q)⁻¹ : ℝ) : ℂ) = ((q : ℂ))⁻¹ := by
              rw [← Complex.ofReal_mul, hs]
              push_cast
              rfl
            have hch : (ZMod.stdAddChar (toZ ℓ * (toZ c' - toZ c)) : ℂ) =
                ZMod.stdAddChar (-(toZ ℓ * toZ c)) * ZMod.stdAddChar (toZ ℓ * toZ c') := by
              rw [← AddChar.map_add_eq_mul]
              congr 1
              ring
            rw [hch, star_mul', star_chi, ← hsC]
            simp only [Complex.star_def, Complex.conj_ofReal]
            ring
          simp only [ansFourier_none_some, ansFourier_some_some, star_zero, zero_mul, zero_add,
            hterm, ← Finset.mul_sum, sum_chi_mul]
          have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
          by_cases h : c = c'
          · subst h
            simp [hqC]
          · have hne : toZ c' - toZ c ≠ 0 := by
              intro h0
              apply h
              exact (finZ (q := q)).injective (sub_eq_zero.mp h0).symm
            simp [hne, h]

end Answer

section Register

variable {I W : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
  {q : ℕ} [NeZero q]

/-- The Fourier transform of the answer register, on the whole basis. -/
def regF : Matrix (QBasis I (Fin q) W) (QBasis I (Fin q) W) ℂ :=
  (1 : Matrix (Option I) (Option I) ℂ) ⊗ₖ (ansFourier q ⊗ₖ (1 : Matrix W W ℂ))

theorem regF_mem : (regF : Matrix (QBasis I (Fin q) W) _ ℂ) ∈
    Matrix.unitaryGroup (QBasis I (Fin q) W) ℂ :=
  Matrix.kronecker_mem_unitary (one_mem _)
    (Matrix.kronecker_mem_unitary ansFourier_mem_unitaryGroup (one_mem _))

/-- Adding the value `a i` to a non-blank answer at the address `i`. -/
def addPerm (a : I → Fin q) : Equiv.Perm (QBasis I (Fin q) W) where
  toFun p := match p with
    | (some i, some c, w) => (some i, some (c + a i), w)
    | p => p
  invFun p := match p with
    | (some i, some c, w) => (some i, some (c - a i), w)
    | p => p
  left_inv := by rintro ⟨_ | i, _ | c, w⟩ <;> simp
  right_inv := by rintro ⟨_ | i, _ | c, w⟩ <;> simp

/-- Swapping the blank and the answer `0` at every address. -/
def swapPerm : Equiv.Perm (QBasis I (Fin q) W) :=
  Function.Involutive.toPerm (fun p => match p with
    | (none, r, w) => (none, r, w)
    | (some i, r, w) => (some i, Equiv.swap none (some 0) r, w))
    (by rintro ⟨_ | i, r, w⟩ <;> simp)

omit [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W] in
@[simp] theorem addPerm_some_some (a : I → Fin q) (i : I) (c : Fin q) (w : W) :
    addPerm a ((some i, some c, w) : QBasis I (Fin q) W) = (some i, some (c + a i), w) := rfl

omit [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W] in
@[simp] theorem addPerm_some_none (a : I → Fin q) (i : I) (w : W) :
    addPerm a ((some i, none, w) : QBasis I (Fin q) W) = (some i, none, w) := rfl

omit [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W] in
@[simp] theorem addPerm_none (a : I → Fin q) (r : Option (Fin q)) (w : W) :
    addPerm a ((none, r, w) : QBasis I (Fin q) W) = (none, r, w) := rfl

omit [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W] in
@[simp] theorem swapPerm_some (i : I) (r : Option (Fin q)) (w : W) :
    swapPerm ((some i, r, w) : QBasis I (Fin q) W) = (some i, Equiv.swap none (some 0) r, w) := rfl

omit [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W] in
@[simp] theorem swapPerm_none (r : Option (Fin q)) (w : W) :
    swapPerm ((none, r, w) : QBasis I (Fin q) W) = (none, r, w) := rfl

/-- **The native oracle is conjugate to a fixed swap by the addition.** -/
theorem oraclePerm_eq (a : I → Fin q) :
    (oraclePerm a : Equiv.Perm (QBasis I (Fin q) W)) =
      addPerm a * swapPerm * addPerm (fun i => -a i) := by
  ext1 p
  rcases p with ⟨_ | i, _ | c, w⟩
  · rfl
  · rfl
  · simp [Equiv.Perm.mul_apply]
  · by_cases h : c = a i
    · subst h
      simp [Equiv.Perm.mul_apply]
    · have h' : c + -a i ≠ 0 := fun h0 => h (by
        have := eq_neg_of_add_eq_zero_left h0
        simpa using this)
      have hs : Equiv.swap (none : Option (Fin q)) (some 0) (some (c + -a i)) =
          some (c + -a i) :=
        Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using h')
      have hs' : Equiv.swap (none : Option (Fin q)) (some (a i)) (some c) = some c :=
        Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using h)
      simp [Equiv.Perm.mul_apply, hs, hs']

/-- The label of a basis state: its address and the Fourier index of its answer (`0` when the
address is idle or the answer is blank). -/
def labelOf (p : QBasis I (Fin q) W) : Option I × ZMod q :=
  match p with
  | (some i, some ℓ, _) => (some i, toZ ℓ)
  | (i, _, _) => (i, 0)

/-- The phase of a label on the value table `a`. -/
def phaseOf (a : I → Fin q) : Option I × ZMod q → ℂ
  | (none, _) => 1
  | (some i, ℓ) => ZMod.stdAddChar (ℓ * toZ (a i))

/-- The diagonal phase query. -/
def phaseDiag (a : I → Fin q) : Matrix (QBasis I (Fin q) W) (QBasis I (Fin q) W) ℂ :=
  Matrix.diagonal fun p => phaseOf a (labelOf p)

theorem mul_qPerm_apply {H : Type} [Fintype H] [DecidableEq H] (M : Matrix H H ℂ)
    (e : Equiv.Perm H) (p p' : H) : (M * qPerm e) p p' = M p (e p') := by
  have h₁ : (M * qPerm e) *ᵥ qBasis p' = M *ᵥ qBasis (e p') := by
    rw [← Matrix.mulVec_mulVec, qPerm_mulVec_qBasis]
  have hcol : ∀ (A : Matrix H H ℂ) (x : H), (A *ᵥ qBasis x) p = A p x := by
    intro A x
    simp [Matrix.mulVec, dotProduct, qBasis_apply]
  rw [← hcol (M * qPerm e) p', h₁, hcol]

omit [Fintype I] [Fintype W] in
theorem regF_apply (i i' : Option I) (r r' : Option (Fin q)) (w w' : W) :
    (regF : Matrix (QBasis I (Fin q) W) _ ℂ) (i, r, w) (i', r', w') =
      (if i = i' then 1 else 0) * (ansFourier q r r' * (if w = w' then 1 else 0)) := by
  simp [regF, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- **The Fourier transform diagonalizes the addition.** -/
theorem regF_mul_addPerm (a : I → Fin q) :
    regF * qPerm (addPerm a : Equiv.Perm (QBasis I (Fin q) W)) = phaseDiag a * regF := by
  ext ⟨i, r, w⟩ ⟨i', r', w'⟩
  rw [mul_qPerm_apply, phaseDiag, Matrix.diagonal_mul]
  rcases i' with _ | i' <;> rcases r' with _ | c
  · have e : addPerm a ((none, none, w') : QBasis I (Fin q) W) = (none, none, w') := rfl
    rw [e, regF_apply]
    by_cases hi : i = none
    · subst hi
      simp [labelOf, phaseOf]
    · simp [hi]
  · have e : addPerm a ((none, some c, w') : QBasis I (Fin q) W) = (none, some c, w') := rfl
    rw [e, regF_apply]
    by_cases hi : i = none
    · subst hi
      simp [labelOf, phaseOf]
    · simp [hi]
  · have e : addPerm a ((some i', none, w') : QBasis I (Fin q) W) = (some i', none, w') := rfl
    rw [e, regF_apply]
    rcases r with _ | ℓ
    · by_cases hi : i = some i'
      · subst hi
        simp [labelOf, phaseOf]
      · simp [hi]
    · simp
  · have e : addPerm a ((some i', some c, w') : QBasis I (Fin q) W) =
        (some i', some (c + a i'), w') := rfl
    rw [e, regF_apply, regF_apply]
    rcases r with _ | ℓ
    · simp
    · by_cases hi : i = some i'
      · subst hi
        have hchar : (ZMod.stdAddChar (toZ ℓ * toZ (c + a i')) : ℂ) =
            ZMod.stdAddChar (toZ ℓ * toZ (a i')) * ZMod.stdAddChar (toZ ℓ * toZ c) := by
          rw [← AddChar.map_add_eq_mul, toZ_add]
          congr 1
          ring
        simp only [labelOf, phaseOf, ansFourier_some_some, hchar, ite_true]
        ring
      · simp [hi]

/-- The input-independent gate between the two phase queries of a native query. -/
def midGate : Matrix (QBasis I (Fin q) W) (QBasis I (Fin q) W) ℂ :=
  regF * qPerm swapPerm * regFᴴ

theorem midGate_mem : (midGate : Matrix (QBasis I (Fin q) W) _ ℂ) ∈
    Matrix.unitaryGroup (QBasis I (Fin q) W) ℂ := by
  have hF := regF_mem (I := I) (q := q) (W := W)
  have hFs : (regF : Matrix (QBasis I (Fin q) W) _ ℂ)ᴴ ∈ Matrix.unitaryGroup _ ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem hF
  exact mul_mem (mul_mem hF (qPerm_mem_unitaryGroup _)) hFs

theorem regF_mul_conj : (regF : Matrix (QBasis I (Fin q) W) _ ℂ) * regFᴴ = 1 := by
  have h := regF_mem (I := I) (q := q) (W := W)
  rw [Matrix.mem_unitaryGroup_iff] at h
  simpa [Matrix.star_eq_conjTranspose] using h

theorem conj_mul_regF : (regF : Matrix (QBasis I (Fin q) W) _ ℂ)ᴴ * regF = 1 :=
  conjTranspose_mul_self_of_unitary regF_mem

/-- **One native query is two phase queries** around the fixed gate `midGate`, in the Fourier basis
of the answer register. -/
theorem regF_oracle (a : I → Fin q) (ψ : QBasis I (Fin q) W → ℂ) :
    regF *ᵥ (oracleMat a *ᵥ ψ) =
      phaseDiag a *ᵥ (midGate *ᵥ (phaseDiag (fun i => -a i) *ᵥ (regF *ᵥ ψ))) := by
  have hP : qPerm (addPerm a : Equiv.Perm (QBasis I (Fin q) W)) = regFᴴ * phaseDiag a * regF := by
    rw [Matrix.mul_assoc, ← regF_mul_addPerm, ← Matrix.mul_assoc, conj_mul_regF, Matrix.one_mul]
  have hN : qPerm (addPerm (fun i => -a i) : Equiv.Perm (QBasis I (Fin q) W)) =
      regFᴴ * phaseDiag (fun i => -a i) * regF := by
    rw [Matrix.mul_assoc, ← regF_mul_addPerm, ← Matrix.mul_assoc, conj_mul_regF, Matrix.one_mul]
  have hO : (oracleMat a : Matrix (QBasis I (Fin q) W) _ ℂ) =
      (regFᴴ * phaseDiag a * regF) * qPerm swapPerm *
        (regFᴴ * phaseDiag (fun i => -a i) * regF) := by
    rw [oracleMat, oraclePerm_eq, qPerm_mul, qPerm_mul, hP, hN]
  simp only [Matrix.mulVec_mulVec]
  congr 1
  rw [hO, midGate]
  calc regF * ((regFᴴ * phaseDiag a * regF) * qPerm swapPerm *
        (regFᴴ * phaseDiag (fun i => -a i) * regF))
      = (regF * regFᴴ) * phaseDiag a * regF * qPerm swapPerm * regFᴴ *
          phaseDiag (fun i => -a i) * regF := by
        simp only [Matrix.mul_assoc]
    _ = phaseDiag a * (regF * qPerm swapPerm * regFᴴ * (phaseDiag (fun i => -a i) * regF)) := by
        rw [regF_mul_conj, Matrix.one_mul]
        simp only [Matrix.mul_assoc]

end Register

theorem toZ_neg {q : ℕ} [NeZero q] (a : Fin q) : toZ (-a) = -toZ a := by
  have h := toZ_add a (-a)
  have h0 : toZ (0 : Fin q) = 0 := by simp [toZ]
  rw [add_neg_cancel, h0] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem phaseOf_neg_label {q : ℕ} [NeZero q] {I : Type} (a : I → Fin q) (l : Option I × ZMod q) :
    phaseOf a (l.1, -l.2) = phaseOf (fun i => -a i) l := by
  rcases l with ⟨_ | i, ℓ⟩
  · rfl
  · simp only [phaseOf, toZ_neg]
    congr 1
    ring

theorem phaseDiag_mulVec {q : ℕ} [NeZero q] {I W : Type} [Fintype I] [DecidableEq I] [Fintype W]
    [DecidableEq W] (a : I → Fin q) (φ : QBasis I (Fin q) W → ℂ) :
    phaseDiag a *ᵥ φ = fun p => phaseOf a (labelOf p) * φ p := by
  funext p
  simp [phaseDiag, Matrix.mulVec_diagonal]

end

end CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower
