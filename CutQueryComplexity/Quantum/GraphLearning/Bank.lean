import CutQueryComplexity.Quantum.GraphLearning.ParitySketch

/-! # Fixed public banks of parity sketches

Each mask uses six native cut queries; the whole table is read without
conditioning any query on a previous answer. The decoder can be arbitrary
finite classical postprocessing, and its correctness is not presumed.
-/

set_option autoImplicit false

namespace CutQueryComplexity.Quantum.GraphLearning
noncomputable section
open QuantumQueryComplexity
open CutQueryComplexity.StarContraction2022.Quantum
open CutQueryComplexity.Quantum.LinearReconstruction
open scoped Matrix
open Matrix

abbrev BankAnswer (n k : ℕ) := Fin k → ParityAnswer n
abbrev BankWork (n k : ℕ) := BankAnswer n k × ParityAnswer n

local instance bankAnswerDecidableEq (n k : ℕ) : DecidableEq (BankAnswer n k) :=
  inferInstanceAs (DecidableEq (Fin k → ParityAnswer n))
local instance basisDecidableEq {I A D : Type} [DecidableEq I] [DecidableEq A]
    [DecidableEq D] : DecidableEq (QBasis I A D) :=
  inferInstanceAs (DecidableEq (Option I × Option A × D))

def bankZero (n k : ℕ) : BankAnswer n k := fun _ => rowZero n 1

def bankRead {n k : ℕ} (G : CapacityGraph (Fin n) 1)
    (masks : Fin k → Finset (Fin n)) : BankAnswer n k :=
  fun i => parityRead G (masks i)

def swapSlot {n k : ℕ} (i : Fin k) : Equiv.Perm (BankWork n k) :=
  Function.Involutive.toPerm
    (fun p => (Function.update p.1 i p.2, p.1 i)) (by
      rintro ⟨a, b⟩
      simp only [Function.update_self]
      congr 1
      funext j
      by_cases h : j = i
      · subst j; simp
      · simp [Function.update_of_ne h])

@[simp] theorem swapSlot_apply {n k : ℕ} (i : Fin k) (p : BankWork n k) :
    swapSlot i p = (Function.update p.1 i p.2, p.1 i) := rfl

def recoverSlot {n k : ℕ} (masks : Fin k → Finset (Fin n)) (i : Fin k) :
    QRoutine (Finset (Fin n)) (CutAnswer n 1) (BankWork n k) :=
  (recoverParity n (fun _ : BankAnswer n k => masks i)).comp
    (workGate (qPerm (swapSlot i)) (qPerm_mem_unitaryGroup _))

@[simp] theorem recoverSlot_len {n k : ℕ} (masks : Fin k → Finset (Fin n)) (i : Fin k) :
    (recoverSlot masks i).len = 6 := by simp [recoverSlot]

theorem recoverSlot_run {n k : ℕ} (masks : Fin k → Finset (Fin n))
    (G : CapacityGraph (Fin n) 1) (i : Fin k)
    (a : BankAnswer n k) (ha : a i = rowZero n 1) :
    (recoverSlot masks i).run (capacityRead G) *ᵥ
      qBasis (none, none, a, rowZero n 1) =
      qBasis (none, none, Function.update a i (parityRead G (masks i)), rowZero n 1) := by
  rw [recoverSlot, QRoutine.comp_run, ← Matrix.mulVec_mulVec, recoverParity_run_basis]
  change (workGate (qPerm (swapSlot i)) (qPerm_mem_unitaryGroup _)).run
    (capacityRead G) *ᵥ qBasis (workEncode (a, parityRead G (masks i))) = _
  rw [workGate_perm_run]
  simp [workEncode, ha]

def bankPrefix {n k : ℕ} (G : CapacityGraph (Fin n) 1)
    (masks : Fin k → Finset (Fin n)) (t : ℕ) : BankAnswer n k :=
  fun i => if i.val < t then parityRead G (masks i) else rowZero n 1

@[simp] theorem bankPrefix_zero {n k : ℕ} (G : CapacityGraph (Fin n) 1)
    (masks : Fin k → Finset (Fin n)) : bankPrefix G masks 0 = bankZero n k := by
  funext i; simp [bankPrefix, bankZero]

@[simp] theorem bankPrefix_full {n k : ℕ} (G : CapacityGraph (Fin n) 1)
    (masks : Fin k → Finset (Fin n)) : bankPrefix G masks k = bankRead G masks := by
  funext i; simp [bankPrefix, bankRead, i.isLt]

theorem bankPrefix_next {n k t : ℕ} (G : CapacityGraph (Fin n) 1)
    (masks : Fin k → Finset (Fin n)) (ht : t < k) :
    Function.update (bankPrefix G masks t) ⟨t, ht⟩ (parityRead G (masks ⟨t, ht⟩)) =
      bankPrefix G masks (t + 1) := by
  funext i
  by_cases h : i = ⟨t, ht⟩
  · subst i; simp [bankPrefix]
  · have hv : i.val ≠ t := fun he => h (Fin.ext he)
    rw [Function.update_of_ne h]
    simp only [bankPrefix]
    have he : i.val < t ↔ i.val < t + 1 := by omega
    simp only [he]

def recoverBankUpto {n k : ℕ} (masks : Fin k → Finset (Fin n)) : ℕ →
    QRoutine (Finset (Fin n)) (CutAnswer n 1) (BankWork n k)
  | 0 => QRoutine.identity
  | t + 1 => if ht : t < k then
      (recoverBankUpto masks t).comp (recoverSlot masks ⟨t, ht⟩)
    else recoverBankUpto masks t

theorem recoverBankUpto_len {n k : ℕ} (masks : Fin k → Finset (Fin n)) (t : ℕ)
    (ht : t ≤ k) : (recoverBankUpto masks t).len = 6 * t := by
  induction t with
  | zero => simp [recoverBankUpto]
  | succ t ih =>
    have hlt : t < k := by omega
    simp [recoverBankUpto, hlt, ih (by omega), Nat.mul_succ]

theorem recoverBankUpto_run {n k : ℕ} (masks : Fin k → Finset (Fin n))
    (G : CapacityGraph (Fin n) 1) (t : ℕ) (ht : t ≤ k) :
    (recoverBankUpto masks t).run (capacityRead G) *ᵥ
      qBasis (none, none, bankZero n k, rowZero n 1) =
      qBasis (none, none, bankPrefix G masks t, rowZero n 1) := by
  induction t with
  | zero => simp [recoverBankUpto]
  | succ t ih =>
    have hlt : t < k := by omega
    rw [recoverBankUpto, dite_eq_left hlt, QRoutine.comp_run, ← Matrix.mulVec_mulVec,
      ih (by omega), recoverSlot_run masks G ⟨t, hlt⟩ _ (by simp [bankPrefix]),
      bankPrefix_next G masks hlt]

def recoverBank {n k : ℕ} (masks : Fin k → Finset (Fin n)) :
    QRoutine (Finset (Fin n)) (CutAnswer n 1) (BankWork n k) :=
  recoverBankUpto masks k

@[simp] theorem recoverBank_len {n k : ℕ} (masks : Fin k → Finset (Fin n)) :
    (recoverBank masks).len = 6 * k := recoverBankUpto_len masks k le_rfl

theorem recoverBank_run {n k : ℕ} (masks : Fin k → Finset (Fin n))
    (G : CapacityGraph (Fin n) 1) :
    (recoverBank masks).run (capacityRead G) *ᵥ
      qBasis (none, none, bankZero n k, rowZero n 1) =
      qBasis (none, none, bankRead G masks, rowZero n 1) := by
  simpa [recoverBank] using recoverBankUpto_run masks G k le_rfl

/-- Compile any total offline decoder into the readout, without extra queries. -/
def recoverBankAlg {n k : ℕ} {O : Type} (masks : Fin k → Finset (Fin n))
    (decode : BankAnswer n k → O) : CutQAlg n 1 O (BankWork n k) :=
  (recoverBank masks).toAlg
    (qBasis (none, none, bankZero n k, rowZero n 1)) (isQState_qBasis _)
    (fun p => decode p.2.2.1)

theorem recoverBankAlg_state {n k : ℕ} {O : Type} (masks : Fin k → Finset (Fin n))
    (decode : BankAnswer n k → O) (G : CapacityGraph (Fin n) 1) :
    (recoverBankAlg masks decode).state (capacityRead G) (6 * k) =
      qBasis (none, none, bankRead G masks, rowZero n 1) := by
  unfold recoverBankAlg
  rw [← recoverBank_len masks, QRoutine.toAlg_state_len, recoverBank_run]

theorem recoverBankAlg_born {n k : ℕ} {O : Type} [DecidableEq O]
    (masks : Fin k → Finset (Fin n)) (decode : BankAnswer n k → O)
    (G : CapacityGraph (Fin n) 1) (o : O) :
    (recoverBankAlg masks decode).prob (capacityRead G) (6 * k) o =
      if decode (bankRead G masks) = o then 1 else 0 := by
  rw [QAlg.prob, recoverBankAlg_state, qProb_qBasis]
  rfl

#print axioms recoverBank_run
#print axioms recoverBankAlg_born

end
end CutQueryComplexity.Quantum.GraphLearning
