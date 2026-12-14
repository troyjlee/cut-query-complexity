import CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower.Basic

set_option autoImplicit false

/-! # Zero-error lower bound for simple minimum cut: statements

The inputs are connected simple graphs on `Fin N` with the full native cut oracle `read N`
(`Lower/Basic.lean`). A family `F` of inputs is indexed by a random part `h : Noise`, with the
uniform law, and by a set `S` of switches.

* `highAvg F A T S`: the probability that the Boolean algorithm `A` outputs `true` after `T` native
  queries on `F h S`, averaged over `h`;
* `CertifiesHigh F A T`: this is at least `1/2` without switches and **zero** for every set of odd
  size. Nothing is assumed about nonempty sets of even size;
* `squareCost C N T`: `N ≤ C T² log(2N)`.

Plan: `docs/QUANTUM_SIMPLE_GLOBAL_MINCUT_ZERO_ERROR_PLAN.md`.
-/

open CutQueryComplexity QuantumQueryComplexity

namespace CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower.ZeroError

noncomputable section

section Family

variable {N m : ℕ} {Noise W : Type} [Fintype Noise] [Fintype W] [DecidableEq W]

/-- The probability of reporting the high value, averaged over the random part of the input. -/
def highAvg (F : Noise → Finset (Fin m) → ConnectedInput N)
    (A : CutQAlg N 1 Bool W) (T : ℕ) (S : Finset (Fin m)) : ℝ :=
  (∑ h : Noise, A.prob (read N (F h S)) T true) / (Fintype.card Noise : ℝ)

/-- Completeness `a` on the inputs without switches, and exact soundness on every odd set of
switches, both averaged over the random part of the input. -/
def CertifiesHighWith (a : ℝ) (F : Noise → Finset (Fin m) → ConnectedInput N)
    (A : CutQAlg N 1 Bool W) (T : ℕ) : Prop :=
  a ≤ highAvg F A T ∅ ∧ ∀ S : Finset (Fin m), Odd S.card → highAvg F A T S = 0

/-- **One-sided certification of the high value**: completeness `1/2`, exact soundness on every odd
set of switches. -/
def CertifiesHigh (F : Noise → Finset (Fin m) → ConnectedInput N)
    (A : CutQAlg N 1 Bool W) (T : ℕ) : Prop :=
  (1 / 2 : ℝ) ≤ highAvg F A T ∅ ∧
    ∀ S : Finset (Fin m), Odd S.card → highAvg F A T S = 0

end Family

/-- The cost inequality `N ≤ C T² log(2N)`. -/
def squareCost (C : ℝ) (N T : ℕ) : Prop :=
  (N : ℝ) ≤ C * (T : ℝ) ^ 2 * Real.log (2 * (N : ℝ))

end

end CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower.ZeroError
