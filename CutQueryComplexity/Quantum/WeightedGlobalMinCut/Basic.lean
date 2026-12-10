import CutQueryComplexity.Quantum.Model
import CutQueryComplexity.Problem.Basic
import CutQueryComplexity.TwoRespecting.TreeCover

set_option autoImplicit false

/-! # Weighted global minimum cut with quantum cut queries: statements

The target statement of the plan `docs/QUANTUM_WEIGHTED_GLOBAL_MINCUT_PLAN.md` (Theorem 1 of
[QGMC], in preparation): for a public vertex count `n ≥ 2` and a public capacity bound `W`, one bounded-error
quantum algorithm returns a minimum-cut shore and its exact value with at most
`C √n (logP n W)^d` native cut queries, with universal constants `C, d`.

`Target` is only *defined* here. It is proved in `Endpoint.lean` (`weightedGlobalMinCut_upper`)
from the plan's two deliverables: exact search given an explicit graph `H` that approximates
every cut of the hidden graph (`ApproximatesCuts`; `exactFromApprox_upper` in
`ExactFromApprox.lean`), and the construction of such an `H` (`approxCuts_upper` in
`ApproxNative.lean`).

This file also collects the elementary consequences of `ApproximatesCuts` used by the search:
zero cuts agree, every minimum cut of `G` is a near-minimum cut of `H` (`103/97 < 5/4`), and
a two-edge minimum cut of `G` satisfies the weakened interest inequality in `H`.
-/

open CutQueryComplexity QuantumQueryComplexity

namespace CutQueryComplexity.Quantum.WeightedGlobalMinCut

noncomputable section
open scoped Classical

/-- The logarithmic parameter `1 + ⌈log₂ (2 n (W + 1))⌉`. -/
def logP (n W : ℕ) : ℕ := 1 + Nat.clog 2 (2 * n * (W + 1))

/-- A valid output: a minimum proper shore of `G` and its exact cut value. -/
def Good {n W : ℕ} (G : CapacityGraph (Fin n) W)
    (out : Finset (Fin n) × CutAnswer n W) : Prop :=
  IsMinCut G.toWeighted out.1 ∧ out.2.val = G.cut out.1

/-- **The target statement of the plan** (Theorem 1), proved by `weightedGlobalMinCut_upper` in
`Endpoint.lean`. -/
def Target : Prop :=
  ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ (n W : ℕ), 2 ≤ n →
    ∃ (q : ℕ) (Work : Type) (_ : Fintype Work) (_ : DecidableEq Work)
      (T : CutQAlg n W (Finset (Fin n) × CutAnswer n W) Work),
      (q : ℝ) ≤ C * Real.sqrt n * (logP n W : ℝ) ^ d ∧
      SolvesWithErrorOn T q capacityRead Good (1 / 3)

end

section Approx

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `H` approximates every cut of `G`: `97 c_G(S) ≤ 100 c_H(S) ≤ 103 c_G(S)` for every shore.
Unlike `IsCutSparsifier`, the support of `H` is not required to lie in that of `G`. -/
def ApproximatesCuts (G H : WeightedGraph V) : Prop :=
  ∀ S : Finset V, 97 * G.cut S ≤ 100 * H.cut S ∧ 100 * H.cut S ≤ 103 * G.cut S

variable {G H : WeightedGraph V}

/-- Zero cuts of `H` are zero cuts of `G`. -/
theorem ApproximatesCuts.cut_eq_zero (h : ApproximatesCuts G H) {S : Finset V}
    (hS : H.cut S = 0) : G.cut S = 0 := by
  have h1 := (h S).1
  have h2 := G.cut_nonneg S
  rw [hS] at h1
  linarith

/-- The `H`-weight of a cut is at most `103/97` times the `H`-weight of any cut that is
`G`-heavier. -/
theorem ApproximatesCuts.cut_le_of_le (h : ApproximatesCuts G H) {S T : Finset V}
    (hST : G.cut S ≤ G.cut T) : 97 * H.cut S ≤ 103 * H.cut T := by
  have h1 := (h S).2
  have h2 := (h T).1
  nlinarith

/-- **Every minimum cut of `G` is a near-minimum cut of `H`**, since `103/97 < 5/4`. -/
theorem ApproximatesCuts.mem_nearMin [LinearOrder V] (h : ApproximatesCuts G H) {S : Finset V}
    (hS : IsMinCut G S) : S ∈ TwoRespecting.nearMin H := by
  rw [TwoRespecting.mem_nearMin]
  refine ⟨hS.1.1, hS.1.2, ?_⟩
  obtain ⟨T, hT, hTval⟩ := exists_isMinCut H ⟨S, (mem_properShores S).mpr hS.1⟩
  have hle := h.cut_le_of_le (hS.2 T hT.1)
  have hnn := H.cut_nonneg T
  rw [← hTval]
  linarith

/-- **The weakened interest inequality.** If a shore `S` is no `G`-heavier than the shores `A`
and `B`, then `2 c_H(A) ≤ 3 (c_H(A) + c_H(B) − c_H(S))`. For `S = A ∆ B` the right side is
`6 I^H_{AB}`, where `I` is the weight crossing both cuts: this is `3 I^H ≥ c^H_A`. -/
theorem ApproximatesCuts.interest (h : ApproximatesCuts G H) {S A B : Finset V}
    (hA : G.cut S ≤ G.cut A) (hB : G.cut S ≤ G.cut B) :
    2 * H.cut A ≤ 3 * (H.cut A + H.cut B - H.cut S) := by
  have h1 := h.cut_le_of_le hA
  have h2 := h.cut_le_of_le hB
  have h3 := H.cut_nonneg A
  have h4 := H.cut_nonneg B
  linarith

end Approx

end CutQueryComplexity.Quantum.WeightedGlobalMinCut
