import CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower.BatchHybrid
import CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower.PhaseOracle
import CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower.TorusFourier

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Batched native queries

A machine with `B` query registers has the basis `(Fin B → QBasis I A Unit) × Work`: each register
is a copy of the library's query register (an address with an idle value and an answer with a blank
value), and all of them may be entangled with each other and with the workspace.

* `batchOracle a w` applies the library's native oracle `oracleMat a` to registers `0, …, w - 1` and
  the identity to the others;
* `BatchAlg` is a machine with an arbitrary initial state, arbitrary unitaries between batches and a
  final readout; `BatchAlg.state a wd r` is its state after `r` batches of widths `wd 0, wd 1, …`;
* `ofQAlg`, `BatchAlg.state_ofQAlg`, `BatchAlg.prob_ofQAlg`: a library `QAlg` **is** the width-one
  schedule, including its initial gate.

`batchF_oracle` lifts `regF_oracle` to a batch: on every state, in the Fourier basis of all answer
registers, a batch is two phase layers around a fixed gate. `physB_even` compiles a batched algorithm
into `2 R` steps of a batched phase model, each of the width of its batch.
-/

open scoped Matrix Kronecker
open QuantumQueryComplexity

namespace CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower

noncomputable section

/-! ### Tensor powers of matrices -/

section Tensor

variable {S : Type} [Fintype S] [DecidableEq S] {B : ℕ}

/-- The tensor product of one matrix per register. -/
def tensMat (F : Fin B → Matrix S S ℂ) : Matrix (Fin B → S) (Fin B → S) ℂ :=
  fun s s' => ∏ j, F j (s j) (s' j)

theorem tensMat_mul (F G : Fin B → Matrix S S ℂ) :
    tensMat F * tensMat G = tensMat fun j => F j * G j := by
  ext s s'
  simp only [Matrix.mul_apply, tensMat, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem tensMat_one : tensMat (fun _ : Fin B => (1 : Matrix S S ℂ)) = 1 := by
  ext s s'
  simp only [tensMat, Matrix.one_apply]
  rw [Finset.prod_ite_zero]
  simp [funext_iff]

theorem tensMat_conjTranspose (F : Fin B → Matrix S S ℂ) :
    (tensMat F)ᴴ = tensMat fun j => (F j)ᴴ := by
  ext s s'
  simp [tensMat, Matrix.conjTranspose_apply]

theorem tensMat_mem {F : Fin B → Matrix S S ℂ} (h : ∀ j, F j ∈ Matrix.unitaryGroup S ℂ) :
    tensMat F ∈ Matrix.unitaryGroup (Fin B → S) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, tensMat_conjTranspose, tensMat_mul]
  have e : (fun j => F j * (F j)ᴴ) = fun _ => (1 : Matrix S S ℂ) := by
    funext j
    have := h j
    rw [Matrix.mem_unitaryGroup_iff] at this
    simpa [Matrix.star_eq_conjTranspose] using this
  rw [e, tensMat_one]

theorem tensMat_diagonal (d : Fin B → S → ℂ) :
    tensMat (fun j => Matrix.diagonal (d j)) = Matrix.diagonal fun s => ∏ j, d j (s j) := by
  ext s s'
  simp only [tensMat, Matrix.diagonal_apply]
  rw [Finset.prod_ite_zero]
  simp [funext_iff]

end Tensor

/-! ### The machine -/

section Machine

variable {I A O Work : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Fintype Work] [DecidableEq Work] {B : ℕ}

/-- One query register: the library's address and answer registers. -/
abbrev Slot (I A : Type) := QBasis I A Unit

/-- The basis of a machine with `B` query registers and a workspace. -/
abbrev BBasis (I A Work : Type) (B : ℕ) := (Fin B → Slot I A) × Work

/-- A matrix on the query registers, register by register, and the identity on the workspace. -/
def liftB (F : Fin B → Matrix (Slot I A) (Slot I A) ℂ) :
    Matrix (BBasis I A Work B) (BBasis I A Work B) ℂ :=
  tensMat F ⊗ₖ (1 : Matrix Work Work ℂ)

theorem liftB_mul (F G : Fin B → Matrix (Slot I A) (Slot I A) ℂ) :
    (liftB F : Matrix (BBasis I A Work B) _ ℂ) * liftB G = liftB fun j => F j * G j := by
  simp only [liftB]
  rw [← Matrix.mul_kronecker_mul, tensMat_mul, Matrix.one_mul]

theorem liftB_conjTranspose (F : Fin B → Matrix (Slot I A) (Slot I A) ℂ) :
    (liftB F : Matrix (BBasis I A Work B) _ ℂ)ᴴ = liftB fun j => (F j)ᴴ := by
  simp only [liftB]
  rw [Matrix.conjTranspose_kronecker, tensMat_conjTranspose, Matrix.conjTranspose_one]

theorem liftB_mem {F : Fin B → Matrix (Slot I A) (Slot I A) ℂ}
    (h : ∀ j, F j ∈ Matrix.unitaryGroup (Slot I A) ℂ) :
    (liftB F : Matrix (BBasis I A Work B) _ ℂ) ∈
      Matrix.unitaryGroup (BBasis I A Work B) ℂ :=
  Matrix.kronecker_mem_unitary (tensMat_mem h) (one_mem _)

/-- **The batch oracle of width `w`**: the library's native oracle on the registers of index below
`w`, and the identity on the other registers and on the workspace. -/
def batchOracle (a : I → A) (w : ℕ) : Matrix (BBasis I A Work B) (BBasis I A Work B) ℂ :=
  liftB fun j => if j.val < w then oracleMat a else 1

/-- The batch oracle is unitary. -/
theorem batchOracle_mem (a : I → A) (w : ℕ) :
    (batchOracle a w : Matrix (BBasis I A Work B) _ ℂ) ∈
      Matrix.unitaryGroup (BBasis I A Work B) ℂ := by
  refine liftB_mem fun j => ?_
  split_ifs
  · exact oracleMat_mem_unitaryGroup a
  · exact one_mem _

variable (I A O Work B) in
/-- **A batched quantum query algorithm** with `B` query registers: an initial state, arbitrary
unitaries applied between the batches (`step r` after the `r`-th batch, `step 0` before the first),
and a readout of the final basis state. -/
structure BatchAlg where
  /-- The initial state. -/
  init : BBasis I A Work B → ℂ
  /-- The initial state is a unit vector. -/
  init_isQState : IsQState init
  /-- The input-independent unitaries. -/
  step : ℕ → Matrix (BBasis I A Work B) (BBasis I A Work B) ℂ
  /-- Each one is unitary. -/
  step_unitary : ∀ r, step r ∈ Matrix.unitaryGroup (BBasis I A Work B) ℂ
  /-- The readout of the final measurement. -/
  readout : BBasis I A Work B → O

namespace BatchAlg

/-- The state on the value table `a` after `r` batches of widths `wd 0, wd 1, …`. -/
def state (M : BatchAlg I A O Work B) (a : I → A) (wd : ℕ → ℕ) :
    ℕ → BBasis I A Work B → ℂ
  | 0 => M.step 0 *ᵥ M.init
  | r + 1 => M.step (r + 1) *ᵥ (batchOracle a (wd r) *ᵥ state M a wd r)

/-- The probability of the output `o` after `r` batches. -/
def prob [DecidableEq O] (M : BatchAlg I A O Work B) (a : I → A) (wd : ℕ → ℕ) (r : ℕ) (o : O) : ℝ :=
  qProb M.readout (M.state a wd r) o

/-- The state of a batched algorithm is a unit vector. -/
theorem state_isQState (M : BatchAlg I A O Work B) (a : I → A) (wd : ℕ → ℕ) (r : ℕ) :
    IsQState (M.state a wd r) := by
  induction r with
  | zero => exact IsQState.mulVec (M.step_unitary 0) M.init_isQState
  | succ r ih =>
      exact IsQState.mulVec (M.step_unitary _) (IsQState.mulVec (batchOracle_mem a _) ih)

end BatchAlg

/-! ### The width-one schedule is the library's model -/

/-- A library basis state as a state of a machine with one query register. -/
def oneEquiv (I A Work : Type) : QBasis I A Work ≃ BBasis I A Work 1 where
  toFun p := (fun _ => (p.1, p.2.1, ()), p.2.2)
  invFun p := ((p.1 0).1, (p.1 0).2.1, p.2)
  left_inv := by rintro ⟨i, t, w⟩; rfl
  right_inv := by
    rintro ⟨s, w⟩
    refine Prod.ext ?_ rfl
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    rfl

theorem oracleMat_apply' {W : Type} [Fintype W] [DecidableEq W] (a : I → A)
    (p p' : QBasis I A W) :
    (oracleMat a : Matrix (QBasis I A W) _ ℂ) p p' = if p' = oracleMap a p then 1 else 0 := by
  have h : (oracleMat a : Matrix (QBasis I A W) _ ℂ) *ᵥ qBasis p' = qBasis (oraclePerm a p') := by
    rw [oracleMat, qPerm_mulVec_qBasis]
  have hcol : ((oracleMat a : Matrix (QBasis I A W) _ ℂ) *ᵥ qBasis p') p =
      (oracleMat a : Matrix (QBasis I A W) _ ℂ) p p' := by
    simp [Matrix.mulVec, dotProduct, qBasis_apply]
  rw [← hcol, h, qBasis_apply, oraclePerm_apply]
  have hiff : p = oracleMap a p' ↔ p' = oracleMap a p := by
    constructor
    · intro h'
      rw [h', oracleMap_involutive a p']
    · intro h'
      rw [h', oracleMap_involutive a p]
  simp only [hiff]

/-- The width-one batch oracle is the library's oracle. -/
theorem batchOracle_one (a : I → A) :
    (batchOracle a 1 : Matrix (BBasis I A Work 1) _ ℂ) =
      (oracleMat a : Matrix (QBasis I A Work) _ ℂ).submatrix (oneEquiv I A Work).symm
        (oneEquiv I A Work).symm := by
  ext ⟨s, w⟩ ⟨s', w'⟩
  have hs : s = fun _ => s 0 := by
    funext j
    rw [Subsingleton.elim j 0]
  have hs' : s' = fun _ => s' 0 := by
    funext j
    rw [Subsingleton.elim j 0]
  rcases hx : s 0 with ⟨i, t, ⟨⟩⟩
  rcases hx' : s' 0 with ⟨i', t', ⟨⟩⟩
  simp only [batchOracle, liftB, Matrix.kroneckerMap_apply, tensMat, Fin.prod_univ_one,
    Fin.val_zero, zero_lt_one, ite_true, Matrix.submatrix_apply, oneEquiv, Equiv.coe_fn_symm_mk,
    oracleMat_apply', Matrix.one_apply, hx, hx']
  rcases i with _ | i <;> by_cases hw : w = w' <;> simp [oracleMap, hw, eq_comm]

/-- A reindexed unitary is unitary. -/
theorem submatrix_equiv_mem {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : Y ≃ X) {M : Matrix X X ℂ} (h : M ∈ Matrix.unitaryGroup X ℂ) :
    M.submatrix e e ∈ Matrix.unitaryGroup Y ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at h ⊢
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    ← Matrix.star_eq_conjTranspose, h, Matrix.submatrix_one_equiv]

/-- **A library algorithm as a batched algorithm** with one query register. -/
def ofQAlg (M : QAlg I A O Work) : BatchAlg I A O Work 1 where
  init := M.init ∘ (oneEquiv I A Work).symm
  init_isQState := by
    change qNormSq _ = 1
    have h : qNormSq M.init = 1 := M.init_isQState
    rw [← h]
    exact Equiv.sum_comp (oneEquiv I A Work).symm fun p => Complex.normSq (M.init p)
  step r := (M.step r).submatrix (oneEquiv I A Work).symm (oneEquiv I A Work).symm
  step_unitary r := submatrix_equiv_mem _ (M.step_unitary r)
  readout := M.readout ∘ (oneEquiv I A Work).symm

/-- `(N.submatrix e e) *ᵥ (φ ∘ e) = (N *ᵥ φ) ∘ e`. -/
theorem submatrix_mulVec_comp {X Y : Type} [Fintype X] [Fintype Y] (e : Y ≃ X)
    (N : Matrix X X ℂ) (φ : X → ℂ) :
    N.submatrix e e *ᵥ (φ ∘ e) = (N *ᵥ φ) ∘ e := by
  funext y
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
  exact Equiv.sum_comp e fun x => N (e y) x * φ x

/-- **The width-one schedule is the library's execution**, from the initial gate on. -/
theorem BatchAlg.state_ofQAlg (M : QAlg I A O Work) (a : I → A) (r : ℕ) :
    (ofQAlg M).state a (fun _ => 1) r = M.state a r ∘ (oneEquiv I A Work).symm := by
  induction r with
  | zero =>
      simp only [BatchAlg.state, QAlg.state_zero]
      exact submatrix_mulVec_comp _ _ _
  | succ r ih =>
      simp only [BatchAlg.state, QAlg.state_succ, ih, batchOracle_one]
      change (M.step (r + 1)).submatrix _ _ *ᵥ _ = _
      rw [submatrix_mulVec_comp, submatrix_mulVec_comp]

/-- A library algorithm and its width-one schedule have the same output law. -/
theorem BatchAlg.prob_ofQAlg [DecidableEq O] (M : QAlg I A O Work) (a : I → A) (r : ℕ) (o : O) :
    (ofQAlg M).prob a (fun _ => 1) r o = M.prob a r o := by
  simp only [BatchAlg.prob, QAlg.prob, qProb, BatchAlg.state_ofQAlg]
  exact Equiv.sum_comp (oneEquiv I A Work).symm fun p =>
    if M.readout p = o then Complex.normSq (M.state a r p) else 0

end Machine

/-! ### A batch as two phase layers -/

section Phase

variable {I O Work : Type} [Fintype I] [DecidableEq I] [Fintype Work] [DecidableEq Work]
  {q B : ℕ} [NeZero q]

/-- The Fourier transform of all answer registers. -/
def bF : Matrix (BBasis I (Fin q) Work B) (BBasis I (Fin q) Work B) ℂ := liftB fun _ => regF

/-- The fixed gate between the two phase layers of a batch of width `w`. -/
def bMid (w : ℕ) : Matrix (BBasis I (Fin q) Work B) (BBasis I (Fin q) Work B) ℂ :=
  liftB fun j => if j.val < w then midGate else 1

/-- The phase layer of width `w` on the value table `a`. -/
def bPhaseDiag (a : I → Fin q) (w : ℕ) :
    Matrix (BBasis I (Fin q) Work B) (BBasis I (Fin q) Work B) ℂ :=
  liftB fun j => if j.val < w then phaseDiag a else 1

/-- The label of the register `j` (idle with index `0` beyond the last register). -/
def bLabel (p : BBasis I (Fin q) Work B) (j : ℕ) : Option I × ZMod q :=
  if h : j < B then labelOf (p.1 ⟨j, h⟩) else (none, 0)

theorem bF_mem : (bF : Matrix (BBasis I (Fin q) Work B) _ ℂ) ∈
    Matrix.unitaryGroup (BBasis I (Fin q) Work B) ℂ :=
  liftB_mem fun _ => regF_mem

theorem bF_conj_mem : (bF : Matrix (BBasis I (Fin q) Work B) _ ℂ)ᴴ ∈
    Matrix.unitaryGroup (BBasis I (Fin q) Work B) ℂ := by
  rw [bF, liftB_conjTranspose]
  refine liftB_mem fun _ => ?_
  rw [← Matrix.star_eq_conjTranspose]
  exact Unitary.star_mem regF_mem

theorem bMid_mem (w : ℕ) : (bMid w : Matrix (BBasis I (Fin q) Work B) _ ℂ) ∈
    Matrix.unitaryGroup (BBasis I (Fin q) Work B) ℂ := by
  refine liftB_mem fun j => ?_
  split_ifs
  · exact midGate_mem
  · exact one_mem _

theorem conj_mul_bF : (bF : Matrix (BBasis I (Fin q) Work B) _ ℂ)ᴴ * bF = 1 :=
  conjTranspose_mul_self_of_unitary bF_mem

/-- One register: the native oracle is two phase layers around the fixed gate. -/
theorem slot_factor (a : I → Fin q) :
    (regF : Matrix (Slot I (Fin q)) _ ℂ) * oracleMat a =
      phaseDiag a * midGate * phaseDiag (fun i => -a i) * regF := by
  refine Matrix.toLin'.injective (LinearMap.ext fun ψ => ?_)
  simp only [Matrix.toLin'_apply]
  rw [← Matrix.mulVec_mulVec, regF_oracle]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- **A batch of native queries is two phase layers** around a fixed gate, on every state, in the
Fourier basis of all the answer registers. -/
theorem batchF_oracle (a : I → Fin q) (w : ℕ) (ψ : BBasis I (Fin q) Work B → ℂ) :
    bF *ᵥ (batchOracle a w *ᵥ ψ) =
      bPhaseDiag a w *ᵥ (bMid w *ᵥ (bPhaseDiag (fun i => -a i) w *ᵥ (bF *ᵥ ψ))) := by
  simp only [Matrix.mulVec_mulVec]
  congr 1
  simp only [bF, batchOracle, bPhaseDiag, bMid, liftB_mul]
  congr 1
  funext j
  by_cases hj : j.val < w
  · simp only [hj, ite_true]
    rw [slot_factor]
    simp only [Matrix.mul_assoc]
  · simp [hj]

/-- A product over the registers below `w` is a product over `Fin w`. -/
theorem prod_fin_active {w : ℕ} (hw : w ≤ B) (f : ℕ → ℂ) :
    ∏ j : Fin B, (if j.val < w then f j.val else 1) = ∏ j : Fin w, f j.val := by
  rw [Fin.prod_univ_eq_prod_range (fun j => if j < w then f j else 1) B,
    Fin.prod_univ_eq_prod_range f w]
  have hsub : Finset.range w ⊆ Finset.range B := Finset.range_subset_range.mpr hw
  rw [← Finset.prod_subset hsub]
  · refine Finset.prod_congr rfl fun j hj => ?_
    simp [Finset.mem_range.mp hj]
  · intro j _ hj
    simp [Finset.mem_range] at hj
    simp [Nat.not_lt.mpr hj]

/-- The phase layer of width `w ≤ B` multiplies each basis state by the product of the phases of
its first `w` labels. -/
theorem bPhaseDiag_mulVec (a : I → Fin q) {w : ℕ} (hw : w ≤ B)
    (φ : BBasis I (Fin q) Work B → ℂ) :
    bPhaseDiag a w *ᵥ φ = fun p => (∏ j : Fin w, phaseOf a (bLabel p j.val)) * φ p := by
  have hdiag : (fun j : Fin B => if j.val < w then phaseDiag (W := Unit) a else 1) =
      fun j : Fin B => Matrix.diagonal fun s : Slot I (Fin q) =>
        if j.val < w then phaseOf a (labelOf s) else 1 := by
    funext j
    by_cases hj : j.val < w
    · simp [hj, phaseDiag]
    · simp [hj]
  have hmat : (bPhaseDiag a w : Matrix (BBasis I (Fin q) Work B) _ ℂ) =
      Matrix.diagonal fun p => ∏ j : Fin w, phaseOf a (bLabel p j.val) := by
    simp only [bPhaseDiag, liftB]
    rw [hdiag, tensMat_diagonal, ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
    congr 1
    funext ⟨s, x⟩
    simp only [mul_one]
    have h := prod_fin_active hw (fun j => phaseOf a (bLabel ((s, x) : BBasis I (Fin q) Work B) j))
    rw [← h]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [bLabel]
  rw [hmat]
  funext p
  simp [Matrix.mulVec_diagonal]

end Phase

/-! ### The compiled batched circuit -/

section Compile

variable {I O Work : Type} [Fintype I] [DecidableEq I] [Fintype Work] [DecidableEq Work]
  {q B : ℕ} [NeZero q]

/-- The widths of the compiled circuit: each batch twice. -/
def compW (wd : ℕ → ℕ) (k : ℕ) : ℕ := wd (k / 2)

/-- The gates of the compiled circuit: the fixed gate of a batch, then the algorithm's gate in the
Fourier basis of the answer registers. -/
def compGateB (M : BatchAlg I (Fin q) O Work B) (wd : ℕ → ℕ) (k : ℕ) :
    Matrix (BBasis I (Fin q) Work B) (BBasis I (Fin q) Work B) ℂ :=
  if k % 2 = 0 then bMid (wd (k / 2)) else bF * M.step ((k + 1) / 2) * bFᴴ

/-- The labels of the compiled circuit: the inverse phase layer, then the forward one. -/
def compLabB (wd : ℕ → ℕ) (k : ℕ) (p : BBasis I (Fin q) Work B) (j : Fin (compW wd k)) :
    Option I × ZMod q :=
  if k % 2 = 0 then ((bLabel p j.val).1, -(bLabel p j.val).2) else bLabel p j.val

/-- The initial vector of the compiled circuit. -/
def compInitB (M : BatchAlg I (Fin q) O Work B) : BBasis I (Fin q) Work B → ℂ :=
  bF *ᵥ (M.step 0 *ᵥ M.init)

theorem compGateB_mem (M : BatchAlg I (Fin q) O Work B) (wd : ℕ → ℕ) (k : ℕ) :
    compGateB M wd k ∈ Matrix.unitaryGroup (BBasis I (Fin q) Work B) ℂ := by
  unfold compGateB
  split_ifs
  · exact bMid_mem _
  · exact mul_mem (mul_mem bF_mem (M.step_unitary _)) bF_conj_mem

theorem isQState_compInitB (M : BatchAlg I (Fin q) O Work B) : IsQState (compInitB M) :=
  IsQState.mulVec bF_mem (IsQState.mulVec (M.step_unitary 0) M.init_isQState)

theorem cumW_compW (wd : ℕ → ℕ) (R : ℕ) : cumW (compW wd) (2 * R) = 2 * cumW wd R := by
  induction R with
  | zero => rfl
  | succ R ih =>
      have h2 : 2 * (R + 1) = 2 * R + 1 + 1 := by ring
      rw [h2, cumW_succ, cumW_succ, ih, cumW_succ]
      have h₁ : compW wd (2 * R) = wd R := by simp [compW]
      have h₂ : compW wd (2 * R + 1) = wd R := by
        simp only [compW]
        congr 1
        omega
      rw [h₁, h₂]
      ring

variable {κ ι : Type} [Fintype κ] [DecidableEq κ]

/-- The circuit on one input of the torus: phase layers, no translation. -/
def physB {Lab X : Type} [Fintype X] (D : PhaseModel (κ → ZMod q) Lab ι)
    (gate : ℕ → Matrix X X ℂ) (wd : ℕ → ℕ) (lab : ∀ k, X → Fin (wd k) → Lab)
    (φ₀ : X → ℂ) (U : κ → ZMod q) (c : Option ι) : ℕ → X → ℂ
  | 0 => φ₀
  | k + 1 => gate k *ᵥ fun p => (∏ j, inPhase D U c (lab k p j)) * physB D gate wd lab φ₀ U c k p

/-- **Compilation of a batched algorithm.** If on the input `U` every label's phase is the phase of
the value table `a`, then `2 t` compiled steps hold the Fourier transform of the state after `t`
batches on `a`. -/
theorem physB_even (D : PhaseModel (κ → ZMod q) (Option I × ZMod q) ι)
    (M : BatchAlg I (Fin q) O Work B) (wd : ℕ → ℕ) (U : κ → ZMod q) (c : Option ι)
    (a : I → Fin q) (hphase : ∀ l, inPhase D U c l = phaseOf a l) (t : ℕ)
    (hw : ∀ r < t, wd r ≤ B) :
    physB D (compGateB M wd) (compW wd) (compLabB wd) (compInitB M) U c (2 * t) =
      bF *ᵥ M.state a wd t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have ih' := ih fun r hr => hw r (by omega)
      have hwt : wd t ≤ B := hw t (by omega)
      have h2 : 2 * (t + 1) = 2 * t + 1 + 1 := by ring
      rw [h2]
      have heven : (2 * t) % 2 = 0 := by omega
      have hodd : ¬ (2 * t + 1) % 2 = 0 := by omega
      have hstep : (2 * t + 1 + 1) / 2 = t + 1 := by omega
      have hhalf : (2 * t) / 2 = t := by omega
      have hhalf' : (2 * t + 1) / 2 = t := by omega
      have hgodd : compGateB M wd (2 * t + 1) = bF * M.step (t + 1) * bFᴴ := by
        simp only [compGateB, hodd, ite_false, hstep]
      have hgeven : compGateB M wd (2 * t) = bMid (wd t) := by
        simp only [compGateB, heven, ite_true, hhalf]
      -- the two phase layers
      have hprod₁ : ∀ p : BBasis I (Fin q) Work B,
          ∏ j, inPhase D U c (compLabB wd (2 * t) p j) =
            ∏ j : Fin (wd t), phaseOf (fun i => -a i) (bLabel p j.val) := by
        intro p
        have hw₁ : compW wd (2 * t) = wd t := by simp only [compW, hhalf]
        have key : ∀ (m : ℕ) (hm : m = wd t), (∏ j : Fin m,
            phaseOf (fun i => -a i) (bLabel p j.val)) =
              ∏ j : Fin (wd t), phaseOf (fun i => -a i) (bLabel p j.val) := by
          intro m hm
          subst hm
          rfl
        rw [← key _ hw₁]
        refine Finset.prod_congr rfl fun j _ => ?_
        simp only [compLabB, heven, ite_true]
        rw [hphase, phaseOf_neg_label]
      have hprod₂ : ∀ p : BBasis I (Fin q) Work B,
          ∏ j, inPhase D U c (compLabB wd (2 * t + 1) p j) =
            ∏ j : Fin (wd t), phaseOf a (bLabel p j.val) := by
        intro p
        have hw₂ : compW wd (2 * t + 1) = wd t := by simp only [compW, hhalf']
        have key : ∀ (m : ℕ) (hm : m = wd t), (∏ j : Fin m, phaseOf a (bLabel p j.val)) =
            ∏ j : Fin (wd t), phaseOf a (bLabel p j.val) := by
          intro m hm
          subst hm
          rfl
        rw [← key _ hw₂]
        refine Finset.prod_congr rfl fun j _ => ?_
        simp only [compLabB, hodd, ite_false]
        rw [hphase]
      have hl₁ : (fun p => (∏ j, inPhase D U c (compLabB wd (2 * t) p j)) *
            physB D (compGateB M wd) (compW wd) (compLabB wd) (compInitB M) U c (2 * t) p) =
          bPhaseDiag (fun i => -a i) (wd t) *ᵥ (bF *ᵥ M.state a wd t) := by
        rw [ih', bPhaseDiag_mulVec _ hwt]
        funext p
        rw [hprod₁]
      have hl₂ : ∀ φ : BBasis I (Fin q) Work B → ℂ,
          (fun p => (∏ j, inPhase D U c (compLabB wd (2 * t + 1) p j)) * φ p) =
            bPhaseDiag a (wd t) *ᵥ φ := by
        intro φ
        rw [bPhaseDiag_mulVec _ hwt]
        funext p
        rw [hprod₂]
      simp only [physB]
      rw [hl₁, hgeven, hl₂, ← batchF_oracle, hgodd, BatchAlg.state]
      simp only [Matrix.mulVec_mulVec]
      congr 1
      calc bF * M.step (t + 1) * bFᴴ * (bF * batchOracle a (wd t))
          = bF * M.step (t + 1) * (bFᴴ * bF) * batchOracle a (wd t) := by
            simp only [Matrix.mul_assoc]
        _ = bF * (M.step (t + 1) * batchOracle a (wd t)) := by
            rw [conj_mul_bF, Matrix.mul_one, Matrix.mul_assoc]

/-- The phase of a batch on the input `U` is the product of the phases of its labels. -/
theorem inPhase_batchOf {Lab : Type} (D : PhaseModel (κ → ZMod q) Lab ι) (U : κ → ZMod q)
    (c : Option ι) {w : ℕ} (l : Fin w → Lab) :
    inPhase (D.batchOf w) U c l = ∏ j, inPhase D U c (l j) := by
  simp only [inPhase, Finset.prod_mul_distrib, PhaseModel.batchOf_phase]
  congr 1
  have hsum : pair ((D.batchOf w).shift l) U = ∑ j, pair (D.shift (l j)) U := by
    simp only [pair, PhaseModel.batchOf, Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hsum, stdAddChar_sum]

/-- **Transfer for batches.** The transform of the input-weighted runs is the batched run of the
phase model from the transformed amplitude. -/
theorem batch_transfer {Lab X : Type} [Fintype X] (D : PhaseModel (κ → ZMod q) Lab ι)
    (gate : ℕ → Matrix X X ℂ) (wd : ℕ → ℕ) (lab : ∀ k, X → Fin (wd k) → Lab)
    (φ₀ : X → ℂ) (g : (κ → ZMod q) → ℂ) (c : Option ι) (k : ℕ) (η : κ → ZMod q) (p : X) :
    torusF (fun U => g U * physB D gate wd lab φ₀ U c k p) η =
      D.bRun gate wd lab c (fun ξ x => torusF g ξ * φ₀ x) k η p := by
  induction k generalizing η p with
  | zero => exact torusF_mul_const _ _ _
  | succ k ih =>
      simp only [physB, PhaseModel.bRun, Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [torusF_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have e : (fun U => g U * (gate k p r * ((∏ j, inPhase D U c (lab k r j)) *
          physB D gate wd lab φ₀ U c k r))) =
          fun U => gate k p r * ((D.batchOf (wd k)).phase (lab k r) c *
            ((ZMod.stdAddChar (pair ((D.batchOf (wd k)).shift (lab k r)) U) : ℂ) *
              (g U * physB D gate wd lab φ₀ U c k r))) := by
        funext U
        rw [← inPhase_batchOf]
        simp only [inPhase]
        ring
      rw [e, torusF_const_mul, torusF_const_mul, torusF_chi_mul, ih]
      rfl

end Compile

end

end CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower
