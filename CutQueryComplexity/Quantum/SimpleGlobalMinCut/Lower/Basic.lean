import CutQueryComplexity.Quantum.Model
import CutQueryComplexity.Problem.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

set_option autoImplicit false

/-! # Quantum lower bound for simple global minimum cut: statements

The statements of `docs/QUANTUM_SIMPLE_GLOBAL_MINCUT_LOWER_PLAN.md` (Theorem 3 of
[QGMC], in preparation). The inputs are the **connected** simple graphs on `Fin N`, read through the full
native cut oracle `simpleRead`. `Target` says that, for all large `N`, an algorithm with any finite
workspace that finds the exact minimum-cut value, or a minimum-cut shore, with error at most `1/3`
in `T` queries has `N ≤ C T³ log(2N)`, for one universal `C`.
-/

open CutQueryComplexity QuantumQueryComplexity

namespace CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower

noncomputable section
open scoped Classical

/-- The inputs: connected simple graphs on `Fin N`. -/
abbrev ConnectedInput (N : ℕ) :=
  {G : SimpleGraph (Fin N) // G.Connected}

/-- The native cut oracle of an input. -/
def read (N : ℕ) (G : ConnectedInput N) (S : Finset (Fin N)) :=
  simpleRead G.val S

/-- A correct output for the value problem: the exact minimum-cut value. -/
def valueGood (N : ℕ) (G : ConnectedInput N) (y : CutAnswer N 1) : Prop :=
  (y.val : ℝ) = mincutValue (CutQueryComplexity.SimpleGraph.toWeighted G.val)

/-- A correct output for the shore problem: a minimum-cut shore. -/
def shoreGood (N : ℕ) (G : ConnectedInput N) (S : Finset (Fin N)) : Prop :=
  IsMinCut (CutQueryComplexity.SimpleGraph.toWeighted G.val) S

/-- The cost inequality `N ≤ C T³ log(2N)`. -/
def cubicCost (C : ℝ) (N T : ℕ) : Prop :=
  (N : ℝ) ≤ C * (T : ℝ) ^ 3 * Real.log (2 * (N : ℝ))

/-- Every algorithm solving the relation `good` with error `1/3` pays `cubicCost`. -/
def relBound (C : ℝ) (N : ℕ) {O : Type}
    (good : ConnectedInput N → O → Prop) : Prop :=
  ∀ (T : ℕ) (Work : Type) [Fintype Work] [DecidableEq Work]
    (A : CutQAlg N 1 O Work),
    SolvesWithErrorOn A T (read N) good (1 / 3 : ℝ) → cubicCost C N T

/-- **The target of the plan**: one universal constant for the value and the shore problem. -/
def Target : Prop :=
  ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ N ≥ N₀,
    relBound C N (valueGood N) ∧ relBound C N (shoreGood N)

end

end CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower
