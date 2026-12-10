import CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower.PhaseOracle
import CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower.TorusFourier
import CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower.BatchDecision

set_option autoImplicit false

/-! # From a native algorithm to a phase model, generically

Both quantum lower bounds compile one native query to two phase queries and run a hybrid on their
hard family. This file states the two steps for **any** `PhaseModel` on a torus `κ → ℤ/q`, with the
graph family abstracted to one hypothesis: on an input `U`, the phase of every label is the phase
of a value table `a`. The weighted `physRun_even` and `linear_core` are instances.

* `physRun_even_of`: then `2t` compiled phase steps hold `regF` applied to `A.state a t`;
* `phase_decision_lower`: for a unit amplitude `g` on the torus and a set `G` missing at most
  `10⁻⁴` of the squared mass of its transform, a Boolean algorithm that succeeds on the value
  tables of all inputs in the support of `g`, with squared diagonal diameter at most `K` at time
  `2T`, has `|ι| / 25 ≤ 2T K`.

The success guarantee is used only on the support of `g`; the truncated start is compared to the
legal purification in norm.
-/

open scoped Matrix
open QuantumQueryComplexity
open CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower

namespace CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower

noncomputable section
open scoped Classical

variable {I W O : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]
  {q : ℕ} [NeZero q]

/-- The gates of the compiled circuit: the fixed gate of a native query, then the algorithm's gate
in the Fourier basis of the answer register. -/
def compGate (A : QAlg I (Fin q) O W) (k : ℕ) :
    Matrix (QBasis I (Fin q) W) (QBasis I (Fin q) W) ℂ :=
  if k % 2 = 0 then midGate else regF * A.step ((k + 1) / 2) * regFᴴ

/-- The labels of the compiled circuit: the inverse phase query, then the forward one. -/
def compLab (k : ℕ) (p : QBasis I (Fin q) W) : Option I × ZMod q :=
  if k % 2 = 0 then ((labelOf p).1, -(labelOf p).2) else labelOf p

/-- The initial vector of the compiled circuit. -/
def compInit (A : QAlg I (Fin q) O W) : QBasis I (Fin q) W → ℂ :=
  regF *ᵥ (A.step 0 *ᵥ A.init)

theorem regF_conj_mem : (regF : Matrix (QBasis I (Fin q) W) _ ℂ)ᴴ ∈
    Matrix.unitaryGroup (QBasis I (Fin q) W) ℂ := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Unitary.star_mem regF_mem

theorem compGate_mem (A : QAlg I (Fin q) O W) (k : ℕ) :
    compGate A k ∈ Matrix.unitaryGroup (QBasis I (Fin q) W) ℂ := by
  unfold compGate
  split_ifs
  · exact midGate_mem
  · exact mul_mem (mul_mem regF_mem (A.step_unitary _)) regF_conj_mem

theorem isQState_compInit (A : QAlg I (Fin q) O W) : IsQState (compInit A) :=
  IsQState.mulVec regF_mem (IsQState.mulVec (A.step_unitary 0) A.init_isQState)

section Compile

variable {κ ι : Type} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
/-- **The generic compiler.** If on the input `U` every label's phase is the phase of the value
table `a`, then `2 t` compiled steps hold the Fourier transform of the algorithm's state after `t`
native queries on `a`. -/
theorem physRun_even_of (D : PhaseModel (κ → ZMod q) (Option I × ZMod q) ι)
    (A : QAlg I (Fin q) O W) (U : κ → ZMod q) (c : Option ι) (a : I → Fin q)
    (hphase : ∀ l, inPhase D U c l = phaseOf a l) (t : ℕ) :
    physRun D (compGate A) compLab (compInit A) U c (2 * t) = regF *ᵥ A.state a t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have h2 : 2 * (t + 1) = 2 * t + 1 + 1 := by ring
      rw [h2]
      have heven : (2 * t) % 2 = 0 := by omega
      have hodd : ¬ (2 * t + 1) % 2 = 0 := by omega
      have hstep : (2 * t + 1 + 1) / 2 = t + 1 := by omega
      have hgodd : compGate A (2 * t + 1) = regF * A.step (t + 1) * regFᴴ := by
        simp only [compGate, hodd, ite_false, hstep]
      have hgeven : compGate A (2 * t) = midGate := by
        simp only [compGate, heven, ite_true]
      have hl₁ : (fun p => inPhase D U c (compLab (W := W) (2 * t) p) *
            physRun D (compGate A) compLab (compInit A) U c (2 * t) p) =
          phaseDiag (fun i => -a i) *ᵥ (regF *ᵥ A.state a t) := by
        rw [ih, phaseDiag_mulVec]
        funext p
        simp only [compLab, heven, ite_true]
        rw [hphase, phaseOf_neg_label]
      have hl₂ : ∀ φ : QBasis I (Fin q) W → ℂ, (fun p => inPhase D U c
          (compLab (W := W) (2 * t + 1) p) * φ p) = phaseDiag a *ᵥ φ := by
        intro φ
        rw [phaseDiag_mulVec]
        funext p
        simp only [compLab, hodd, ite_false]
        rw [hphase]
      simp only [physRun]
      rw [hl₁, hgeven, hl₂, ← regF_oracle, hgodd, QAlg.state_succ]
      simp only [Matrix.mulVec_mulVec]
      congr 1
      calc regF * A.step (t + 1) * regFᴴ * (regF * oracleMat a)
          = regF * A.step (t + 1) * (regFᴴ * regF) * oracleMat a := by
            simp only [Matrix.mul_assoc]
        _ = regF * (A.step (t + 1) * oracleMat a) := by
            rw [conj_mul_regF, Matrix.mul_one, Matrix.mul_assoc]

omit [DecidableEq κ] in
/-- The algorithm's state, read back from the compiled circuit. -/
theorem conj_physRun_of (D : PhaseModel (κ → ZMod q) (Option I × ZMod q) ι)
    (A : QAlg I (Fin q) O W) (U : κ → ZMod q) (c : Option ι) (a : I → Fin q)
    (hphase : ∀ l, inPhase D U c l = phaseOf a l) (t : ℕ) :
    regFᴴ *ᵥ physRun D (compGate A) compLab (compInit A) U c (2 * t) = A.state a t := by
  rw [physRun_even_of D A U c a hphase, Matrix.mulVec_mulVec, conj_mul_regF, Matrix.one_mulVec]

end Compile

section Measure

variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
  (A : QAlg I (Fin q) Bool W)

/-- The part of a state on the torus and the basis that the measurement announces as `true`. -/
def measPart (Φ : (κ → ZMod q) → QBasis I (Fin q) W → ℂ) :
    (κ → ZMod q) × QBasis I (Fin q) W → ℂ :=
  fun x => if A.readout x.2 = true then (regFᴴ *ᵥ Φ x.1) x.2 else 0

theorem qNormSq_measPart (Φ : (κ → ZMod q) → QBasis I (Fin q) W → ℂ) :
    qNormSq (measPart A Φ) = ∑ η, qProb A.readout (regFᴴ *ᵥ Φ η) true := by
  rw [qNormSq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [qProb]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [measPart]
  split_ifs <;> simp

omit [Fintype κ] [DecidableEq κ] in
theorem measPart_add (Φ Φ' : (κ → ZMod q) → QBasis I (Fin q) W → ℂ) :
    measPart A (Φ + Φ') = measPart A Φ + measPart A Φ' := by
  funext x
  simp only [measPart, Pi.add_apply, Matrix.mulVec_add]
  split_ifs <;> simp

theorem qNormSq_measPart_le (Φ : (κ → ZMod q) → QBasis I (Fin q) W → ℂ) :
    qNormSq (measPart A Φ) ≤ ∑ η, qNormSq (Φ η) := by
  rw [qNormSq_measPart]
  refine Finset.sum_le_sum fun η _ => ?_
  rw [← qNormSq_mulVec regF_conj_mem (Φ η)]
  refine Finset.sum_le_sum fun p _ => ?_
  split_ifs
  · exact le_rfl
  · exact Complex.normSq_nonneg _

theorem measPart_contract (c : (κ → ZMod q) → ℂ) (hc : ∀ η, ‖c η‖ ≤ 1)
    (Φ : (κ → ZMod q) → QBasis I (Fin q) W → ℂ) :
    qNormSq (measPart A fun η => c η • Φ η) ≤ qNormSq (measPart A Φ) := by
  refine Finset.sum_le_sum fun x _ => ?_
  have e : measPart A (fun η => c η • Φ η) x = c x.1 * measPart A Φ x := by
    simp only [measPart, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [e, Complex.normSq_mul]
  have h₁ : Complex.normSq (c x.1) ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    have := hc x.1
    have h0 := norm_nonneg (c x.1)
    nlinarith
  have h₂ := Complex.normSq_nonneg (measPart A Φ x)
  nlinarith

omit [Fintype ι] in
/-- The measured mass of the abstract run is the average of the measured mass on each input. -/
theorem meas_run_of (D : PhaseModel (κ → ZMod q) (Option I × ZMod q) ι)
    (g : (κ → ZMod q) → ℂ) (φ₀ : QBasis I (Fin q) W → ℂ) (c : Option ι) (k : ℕ) :
    ∑ η, qProb A.readout (regFᴴ *ᵥ D.run (compGate A) compLab c
        (fun ξ x => torusF g ξ * φ₀ x) k η) true =
      ∑ U, Complex.normSq (g U) * qProb A.readout
        (regFᴴ *ᵥ physRun D (compGate A) compLab φ₀ U c k) true := by
  set Y : (κ → ZMod q) → QBasis I (Fin q) W → ℂ := fun U =>
    regFᴴ *ᵥ physRun D (compGate A) compLab φ₀ U c k with hY
  have hpt : ∀ η p, (regFᴴ *ᵥ D.run (compGate A) compLab c
      (fun ξ x => torusF g ξ * φ₀ x) k η) p = torusF (fun U => g U * Y U p) η := by
    intro η p
    have hrun : D.run (compGate A) compLab c (fun ξ x => torusF g ξ * φ₀ x) k η =
        fun r => torusF (fun U => g U * physRun D (compGate A) compLab φ₀ U c k r) η := by
      funext r
      exact (torus_transfer _ _ _ φ₀ g c k η r).symm
    rw [hrun, torusF_mulVec]
    congr 1
    funext U
    have e : (fun r => g U * physRun D (compGate A) compLab φ₀ U c k r) =
        g U • physRun D (compGate A) compLab φ₀ U c k := rfl
    rw [e, Matrix.mulVec_smul]
    rfl
  simp only [qProb, hpt, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun U p => Complex.normSq (g U) *
      (if A.readout p = true then Complex.normSq (Y U p) else 0))]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : A.readout p = true
  · simp only [hp, ite_true]
    rw [torusF_parseval]
    exact Finset.sum_congr rfl fun U _ => Complex.normSq_mul _ _
  · simp [hp]

end Measure

/-- **The generic decision bound.** Let `g` be a unit amplitude on the torus and let `G` miss at
most `10⁻⁴` of the squared mass of its transform. If on every input in the support of `g` and for
every mark `c`, the phases are those of a value table on which the Boolean algorithm outputs
`c.isSome` with probability at least `2/3` after `T` queries, and the mark-phase vectors of all
length-`2T` histories compatible with one point have squared diameter at most `K`, then
`|ι| / 25 ≤ 2T K`. This is the width-one case of `batch_phase_decision_lower`. -/
theorem phase_decision_lower {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    (D : PhaseModel (κ → ZMod q) (Option I × ZMod q) ι)
    (g : (κ → ZMod q) → ℂ) (hg : ∑ U, Complex.normSq (g U) = 1) (G : Set (κ → ZMod q))
    (hbad : ∑ η ∈ Finset.univ.filter (fun η => η ∉ G), Complex.normSq (torusF g η) ≤ 1 / 10000)
    (A : QAlg I (Fin q) Bool W) (T : ℕ)
    (htbl : ∀ U, g U ≠ 0 → ∀ c : Option ι, ∃ a : I → Fin q,
      (∀ l, inPhase D U c l = phaseOf a l) ∧ (2 / 3 : ℝ) ≤ A.prob a T c.isSome)
    {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ η, ∀ z ∈ D.reach G (2 * T) η, ∀ z' ∈ D.reach G (2 * T) η, qNormSq (z - z') ≤ K) :
    (Fintype.card ι : ℝ) / 25 ≤ ((2 * T : ℕ) : ℝ) * K := by
  apply batch_phase_decision_lower D g hg G hbad (ofQAlg A) (fun _ => 1) T (fun _ _ => le_rfl)
  · simpa only [BatchAlg.prob_ofQAlg] using htbl
  · exact hK0
  · simpa [cumW] using hK

end

end CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower
