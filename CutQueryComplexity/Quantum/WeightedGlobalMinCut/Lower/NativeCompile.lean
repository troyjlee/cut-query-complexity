import CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower.HardModel
import CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower.Oracle

set_option autoImplicit false

/-! # Compiling a native cut-query algorithm into the phase model

Every native query is two phase queries (`regF_oracle`), so a `T`-query algorithm is a `2T`-step run
of `hardModel`: the odd steps are the gates of the algorithm conjugated by the Fourier transform of
the answer register, and the even steps are the fixed `midGate`. `physRun_even` identifies the run
on a legal input with the algorithm's actual state on the corresponding hard graph.

These declarations are stated for **Boolean-output** algorithms. The state of an algorithm does not
depend on its readout, so a solver with another output type is compiled by first replacing its
readout: `decideAlg` and `decideAlg_state` in `LinearWeightLower.lean` do this for the
shore-and-value solvers.
-/

open scoped Matrix
open QuantumQueryComplexity

namespace CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower

noncomputable section

variable {n M : ℕ} {Work : Type} [Fintype Work] [DecidableEq Work]

/-- The basis of an algorithm at capacity `13 M`. -/
abbrev HB (n M : ℕ) (Work : Type) := QBasis (Finset (Fin n)) (Fin (Qm n M)) Work

/-- The gates of the compiled circuit. -/
def nativeGate (A : CutQAlg n (13 * M) Bool Work) (k : ℕ) :
    Matrix (HB n M Work) (HB n M Work) ℂ :=
  if k % 2 = 0 then midGate else regF * A.step ((k + 1) / 2) * regFᴴ

/-- The labels of the compiled circuit: the inverse phase query, then the forward one. -/
def nativeLab (k : ℕ) (p : HB n M Work) : HLab n M :=
  if k % 2 = 0 then ((labelOf p).1, -(labelOf p).2) else labelOf p

/-- The initial vector of the compiled circuit. -/
def nativeInit (A : CutQAlg n (13 * M) Bool Work) : HB n M Work → ℂ :=
  regF *ᵥ (A.step 0 *ᵥ A.init)

theorem nativeGate_mem (A : CutQAlg n (13 * M) Bool Work) (k : ℕ) :
    nativeGate A k ∈ Matrix.unitaryGroup (HB n M Work) ℂ := by
  unfold nativeGate
  split_ifs
  · exact midGate_mem
  · have hF := regF_mem (I := Finset (Fin n)) (q := Qm n M) (W := Work)
    have hFs : (regF : Matrix (HB n M Work) _ ℂ)ᴴ ∈ Matrix.unitaryGroup _ ℂ := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Unitary.star_mem hF
    exact mul_mem (mul_mem hF (A.step_unitary _)) hFs

theorem isQState_nativeInit (A : CutQAlg n (13 * M) Bool Work) : IsQState (nativeInit A) :=
  IsQState.mulVec regF_mem (IsQState.mulVec (A.step_unitary 0) A.init_isQState)

/-- On a legal input the phase of any label is the phase of the true value table. -/
theorem inPhase_eq_phaseOf (hM : 1 ≤ M) (u : Pairs (n / 4) → Fin (M + 1))
    (c : Option (Fin (n / 4))) (l : HLab n M) :
    inPhase (hardModel n M) (castT u) c l = phaseOf (capacityRead (hardGraph hM u c)) l := by
  rcases l with ⟨_ | S, ℓ⟩
  · simpa [phaseOf] using inPhase_none (castT u) c ℓ
  · simpa [phaseOf] using inPhase_some hM u c S ℓ

/-- **The compiled circuit computes the algorithm.** On a legal input, after `2 t` phase steps, the
compiled circuit holds the Fourier transform of the algorithm's state after `t` native queries on
the corresponding hard graph. -/
theorem physRun_even (hM : 1 ≤ M) (A : CutQAlg n (13 * M) Bool Work)
    (u : Pairs (n / 4) → Fin (M + 1)) (c : Option (Fin (n / 4))) (t : ℕ) :
    physRun (hardModel n M) (nativeGate A) nativeLab (nativeInit A) (castT u) c (2 * t) =
      regF *ᵥ A.state (capacityRead (hardGraph hM u c)) t :=
  Quantum.SimpleGlobalMinCut.Lower.physRun_even_of (hardModel n M) A (castT u) c _
    (inPhase_eq_phaseOf hM u c) t

/-- The algorithm's final state, read back from the compiled circuit. -/
theorem conj_physRun (hM : 1 ≤ M) (A : CutQAlg n (13 * M) Bool Work)
    (u : Pairs (n / 4) → Fin (M + 1)) (c : Option (Fin (n / 4))) (t : ℕ) :
    regFᴴ *ᵥ physRun (hardModel n M) (nativeGate A) nativeLab (nativeInit A) (castT u) c (2 * t) =
      A.state (capacityRead (hardGraph hM u c)) t := by
  rw [physRun_even hM, Matrix.mulVec_mulVec, conj_mul_regF, Matrix.one_mulVec]

end

end CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower
