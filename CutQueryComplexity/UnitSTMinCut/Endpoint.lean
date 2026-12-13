import CutQueryComplexity.CanonicalST.Main
import CutQueryComplexity.UnitAllPairsMinCut.Endpoint
import CutQueryComplexity.UnitSTMinCut.Budget
import CutQueryComplexity.UnitSTMinCut.Core
import CutQueryComplexity.TwoRespecting.ProgInterface
import CutQueryComplexity.UnitSTMinCut.Guard
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # A minimum `s`–`t` cut with an integral maximum flow (det-sparsifier.tex, Theorem 2(c))

`deterministic_st_three_halves`: for a simple graph on `n ≥ 2` vertices and two given distinct
vertices `s, t`, one public deterministic cut-query tree with at most `C n^{3/2} L` queries on
every answer function, `L = ⌈log₂(2n)⌉`, returns a minimum `s`–`t` shore, its value, and an
integral feasible `s`–`t` flow of that value on edges of the graph (`CanonicalST.OutputSpec`).
The target value comes from Theorem 2(b) (`UnitAllPairsMinCut`); Remark 35 gives a second
program without it (`UnitSTMinCut/Direct.lean`).
-/

set_option autoImplicit false

namespace CutQueryComplexity.UnitSTMinCut

/-! ## The program of the proof of Theorem 2(c)

`ViaAllPairs.stProgram n s t` follows the proof of Theorem 2(c) (`thm:exact`(c)) in
det-sparsifier.tex, Section 8:

1. **Target value and a minimum cut** from Theorem 2(b): the public all-pairs tree
   `UnitAllPairsMinCut.program n` (a Gomory–Hu tree, `O(n^{3/2} √L)` queries) and its zero-query
   answer table `UnitAllPairsMinCut.answersOf` give a shore `S₀` and a value `v₀` for the pair
   `(s, t)`. The target `f` is `v₀` read as a natural number in `[0, n − 1]` (`decodeTarget`); a
   malformed answer maps to the public default `0`. On a simple graph `v₀ = λ_G(s, t)` is such an
   integer, so `f = λ_G(s, t)`.
2. **Candidate shores** (`Core.prepProgram` at `D = ⌈√n L⌉`, `Core.stDegree`): degree peeling
   and seed rows, `≤ 12295 n D` queries.
3. **Halving the deficit** (`Budget.deficitProgram`, the loop of phases of Lemma 34 from the
   explicit learned graph `J = K + J₀`): on honest runs it ends with `λ_{J'} = f = λ_G`
   (`Budget.deficitProgram_learned_eq`), with `≤ 2^22 n^{3/2} L` queries
   (`Budget.deficitProgram_cost_three_halves`).
4. **Output** (no query): the shore `S₀` and value `v₀` from the table, and the integral maximum
   flow of the explicit final graph `J'` (`Augmentation.maximumFlow`), feasible in `G` since
   `J' ⊆ G` (`FlowSpec.mono`), of value `λ_{J'} = λ_G = v₀`.

The whole run is wrapped in the raw-reply guard `Guard.guard` (every raw reply must be an
integer in `[0, |X| |Xᶜ|]` for the queried set `X`, else the public default output; no change of
output or cost on simple graphs, `Guard.guard_eval_honest`, `Guard.guard_cost_honest`). The
program is converted to a `Prog` (`Search.Comp.toProg`, same output and cost on every
oracle) and compiled once with `Prog.toDTree` to a budgeted tree at the public budget
`stBudget n = budget n + 12295 n D + ⌊2^22 n^{3/2} L⌋₊ ≤ stConst · n^{3/2} L`
(`stBudget_le`), with `stConst = UnitAllPairsMinCut.budgetConst + 2 · 12295 + 2^22`; the budget
caps every answer function (`DTree.cost_le`), and on every simple graph the honest cost fits
(`stProgram_correct`). -/

namespace ViaAllPairs

open Finset WeightedGraph Search CanonicalST
open scoped Classical
noncomputable section

/-- The target value read from the answer table: accepted only as an integer in `[0, n − 1]`,
otherwise the public default `0`. -/
def decodeTarget (n : ℕ) (a : ℝ) : ℕ :=
  if (⌊a⌋₊ : ℝ) = a ∧ ⌊a⌋₊ ≤ n - 1 then ⌊a⌋₊ else 0

theorem decodeTarget_natCast {n k : ℕ} (hk : k ≤ n - 1) : decodeTarget n k = k := by
  simp [decodeTarget, hk]

/-- Every decoded target lies in `[0, n − 1]`, whatever the answer. -/
theorem decodeTarget_le (n : ℕ) (a : ℝ) : decodeTarget n a ≤ n - 1 := by
  unfold decodeTarget
  split_ifs with h
  · exact h.2
  · exact Nat.zero_le _

/-- The program of Theorem 2(c) before the raw-reply guard, for labelled vertices `Fin n` and
terminals `s, t`: the all-pairs tree of Theorem 2(b) for the target and a minimum shore, the
candidate-shore preprocessing, the deficit-halving phases, and the maximum flow of the final
explicit graph. Only answers and the public `n, s, t` select continuations. -/
def stBody (n : ℕ) (s t : Fin n) : Comp (Finset (Fin n)) ℝ (CanonicalST.Output (Fin n)) :=
  (WeightedPhase.ofDTree _ (UnitAllPairsMinCut.program n)).bind fun T =>
    (Core.prepProgram (Core.stDegree n)).bind fun A =>
      (Budget.deficitProgram A s t (Core.stDegree n)
          (decodeTarget n (UnitAllPairsMinCut.answersOf T s t).value)
          (Phase.State.initial A)).map fun r =>
        ⟨(UnitAllPairsMinCut.answersOf T s t).shore, (UnitAllPairsMinCut.answersOf T s t).value,
          Augmentation.maximumFlow (r.state.graph A) s t⟩

/-- **The program of Theorem 2(c)** (det-sparsifier.tex, `thm:exact`(c)): `stBody` under the
raw-reply guard (`Guard.guard`): the first impossible raw reply anywhere in the run (a
non-integer, or an integer outside `[0, |X| |Xᶜ|]` for the queried set `X`), including inside the
reused all-pairs tree, gives the public default `⟨∅, 0, 0⟩`. -/
def stProgram (n : ℕ) (s t : Fin n) : Comp (Finset (Fin n)) ℝ (CanonicalST.Output (Fin n)) :=
  Guard.guard ⟨∅, 0, fun _ _ => 0⟩ (stBody n s t)

/-- **The public budget**: the all-pairs tree, the preprocessing at `D = ⌈√n L⌉`, and the
phases. -/
def stBudget (n : ℕ) : ℕ :=
  UnitAllPairsMinCut.budget n + Core.prepConst * n * Core.stDegree n +
    ⌊(2 : ℝ) ^ 22 * (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.clog 2 (2 * n) : ℝ)⌋₊

/-- **The constant of Theorem 2(c)**: `C = budgetConst + 2 · 12295 + 2^22`, where `budgetConst`
is the constant of Theorem 2(b) (`UnitAllPairsMinCut.budgetConst`). -/
def stConst : ℝ := UnitAllPairsMinCut.budgetConst + 2 * Core.prepConst + 2 ^ 22

theorem stConst_pos : 0 < stConst := by
  have := UnitAllPairsMinCut.budgetConst_pos
  unfold stConst
  positivity

/-- **The budget is `O(n^{3/2} L)`**: `stBudget n ≤ stConst · n^{3/2} L` for `n ≥ 2`. -/
theorem stBudget_le {n : ℕ} (hn : 2 ≤ n) :
    (stBudget n : ℝ) ≤ stConst * (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.clog 2 (2 * n) : ℝ) := by
  have hL1 : (1 : ℝ) ≤ (Nat.clog 2 (2 * n) : ℝ) := by
    exact_mod_cast Core.one_le_logLen (by omega : 1 ≤ n)
  have hN0 : (0 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by positivity
  have hsq : Real.sqrt (Nat.clog 2 (2 * n) : ℝ) ≤ (Nat.clog 2 (2 * n) : ℝ) := by
    calc Real.sqrt (Nat.clog 2 (2 * n) : ℝ) ≤ Real.sqrt ((Nat.clog 2 (2 * n) : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = (Nat.clog 2 (2 * n) : ℝ) := Real.sqrt_sq (by linarith)
  have h1 := UnitAllPairsMinCut.budget_le_real hn
  have h1' : (UnitAllPairsMinCut.budget n : ℝ) ≤
      UnitAllPairsMinCut.budgetConst * (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.clog 2 (2 * n) : ℝ) := by
    have hc := UnitAllPairsMinCut.budgetConst_pos
    calc (UnitAllPairsMinCut.budget n : ℝ)
        ≤ UnitAllPairsMinCut.budgetConst * (n : ℝ) ^ (3 / 2 : ℝ) *
            Real.sqrt (Nat.clog 2 (2 * n) : ℝ) := h1
      _ ≤ UnitAllPairsMinCut.budgetConst * (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.clog 2 (2 * n) : ℝ) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
  have h2 := Core.card_mul_stDegree_le (n := n) (by omega)
  have h3 : ((⌊(2 : ℝ) ^ 22 * (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.clog 2 (2 * n) : ℝ)⌋₊ : ℕ) : ℝ) ≤
      (2 : ℝ) ^ 22 * (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.clog 2 (2 * n) : ℝ) :=
    Nat.floor_le (by positivity)
  have hc0 : (0 : ℝ) ≤ Core.prepConst := Nat.cast_nonneg _
  have h2' : ((Core.prepConst * n * Core.stDegree n : ℕ) : ℝ) ≤
      2 * Core.prepConst * (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.clog 2 (2 * n) : ℝ) := by
    push_cast
    calc (Core.prepConst : ℝ) * n * Core.stDegree n
        = (Core.prepConst : ℝ) * ((n : ℝ) * Core.stDegree n) := by ring
      _ ≤ (Core.prepConst : ℝ) * (2 * (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.clog 2 (2 * n) : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 hc0
      _ = 2 * Core.prepConst * (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.clog 2 (2 * n) : ℝ) := by ring
  unfold stBudget stConst
  push_cast at h2' ⊢
  nlinarith

/-- **Correctness and honest cost of the program of Theorem 2(c)** (det-sparsifier.tex,
`thm:exact`(c)): on every simple graph on `n ≥ 2` labelled vertices and distinct terminals
`s, t`, the output is a minimum `s`–`t` shore, its exact value, and an integral feasible `s`–`t`
flow of that value in `G` (`CanonicalST.OutputSpec`), and the program asks at most
`stBudget n` queries. -/
theorem stProgram_correct {n : ℕ} (hn : 2 ≤ n) {s t : Fin n} (hst : s ≠ t)
    (G : WeightedGraph (Fin n)) (hG : AllPairsAudit.Unweighted G) :
    CanonicalST.OutputSpec G s t ((stProgram n s t).eval G.cut) ∧
      (stProgram n s t).cost G.cut ≤ stBudget n := by
  rw [stProgram, Guard.guard_eval_honest _ hG, Guard.guard_cost_honest _ hG]
  -- Theorem 2(b): a Gomory–Hu tree, and the table entry of `(s, t)`
  obtain ⟨T, hT, hGH⟩ := UnitAllPairsMinCut.program_correct n hn G hG
  have hTeval : (WeightedPhase.ofDTree _ (UnitAllPairsMinCut.program n)).eval G.cut = some T := by
    rw [WeightedPhase.eval_ofDTree]
    exact hT
  obtain ⟨hmin, hval⟩ := GHReduction.cutTreeAnswer_correct G T hGH hst
  have hlam : (GHReduction.cutTreeAnswer T s t).2 = Augmentation.terminalValue G s t := by
    have hts := Augmentation.terminalShore_spec G hst
    rw [← hval]
    exact le_antisymm (hmin.2.2 _ hts.1 hts.2.1)
      (Augmentation.terminalValue_le_cut G hst hmin.1 hmin.2.1)
  -- the target is the natural number `λ_G(s, t) ≤ n − 1`
  obtain ⟨m, hm⟩ := (Augmentation.terminalValue_integer hG s t).exists_nat
    (Augmentation.terminalValue_nonneg G s t)
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hmn : m ≤ n - 1 := by
    have h := CanonicalST.terminalValue_lt_card hG hst
    rw [hm, hcard] at h
    have : m < n := by exact_mod_cast h
    omega
  have hf : ((decodeTarget n (GHReduction.cutTreeAnswer T s t).2 : ℕ) : ℝ) =
      Augmentation.terminalValue G s t := by
    rw [hlam, hm, decodeTarget_natCast hmn]
  -- preprocessing and phases
  have hn1 : 1 ≤ Fintype.card (Fin n) := by rw [hcard]; omega
  have hn2 : 2 ≤ Fintype.card (Fin n) := by rw [hcard]; exact hn
  have hD1 : 1 ≤ Core.stDegree n := Core.one_le_stDegree (by omega)
  have hD : 2 ≤ Core.stDegree n := Core.two_le_stDegree hn
  have hA := Core.prep_spec hG hD1 hn1
  have hP := Phase.initial_invariant hA
  obtain ⟨-, hinv, -, -⟩ := Budget.deficitProgram_correct hG hA hD hP hst hf.le
  have hlearn := Budget.deficitProgram_learned_eq hG hA hD hP hst hf
  have hflow := (Augmentation.maximumFlow_spec _ hinv.unit hst).mono hinv.subgraph
  rw [hlearn, ← hlam] at hflow
  constructor
  · simp only [stBody, Comp.eval_bind, Comp.eval_map, hTeval]
    exact ⟨hmin.1, hmin.2.1, hval.symm, hmin.2.2, hflow⟩
  · have h1 := UnitAllPairsMinCut.program_cost n G.cut
    have h2 := Core.prep_cost_stDegree (V := Fin n) G.cut hn1
    rw [hcard] at h2
    have hDge : Real.sqrt (Fintype.card (Fin n)) *
        (Nat.clog 2 (2 * Fintype.card (Fin n)) : ℝ) ≤ Core.stDegree n := by
      rw [hcard]
      exact Nat.le_ceil _
    have h3 := Budget.deficitProgram_cost_three_halves hG hA hD hDge hP hst hf.le hn2
    rw [hcard] at h3
    have h3' := Nat.le_floor h3
    have hentry : (UnitAllPairsMinCut.answersOf (some T) s t).value =
        (GHReduction.cutTreeAnswer T s t).2 := rfl
    simp only [stBody, Comp.cost_bind, Comp.cost_map, hTeval, WeightedPhase.cost_ofDTree,
      hentry]
    unfold stBudget
    omega

end

end ViaAllPairs

/-- **Theorem 2(c)** of det-sparsifier.tex (`thm:exact`(c)). -/
theorem deterministic_st_three_halves :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ s t : Fin n, s ≠ t →
      ∃ q : ℕ, (q : ℝ) ≤ C * (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.clog 2 (2 * n) : ℝ) ∧
        ∃ D : DTree (Finset (Fin n)) ℝ (Option (CanonicalST.Output (Fin n))) q,
          (∀ read, D.cost read ≤ q) ∧
          ∀ G : WeightedGraph (Fin n), AllPairsAudit.Unweighted G →
            ∃ out, D.eval G.cut = some out ∧ CanonicalST.OutputSpec G s t out := by
  refine ⟨ViaAllPairs.stConst, ViaAllPairs.stConst_pos, fun n hn s t hst =>
    ⟨ViaAllPairs.stBudget n, ViaAllPairs.stBudget_le hn,
      (ViaAllPairs.stProgram n s t).toProg.toDTree (ViaAllPairs.stBudget n),
      fun read => DTree.cost_le _ _, fun G hG => ?_⟩⟩
  obtain ⟨hspec, hcost⟩ := ViaAllPairs.stProgram_correct hn hst G hG
  have hq : Prog.cost G.cut (ViaAllPairs.stProgram n s t).toProg ≤ ViaAllPairs.stBudget n := by
    rw [Search.Comp.cost_toProg]
    exact hcost
  refine ⟨(ViaAllPairs.stProgram n s t).eval G.cut, ?_, hspec⟩
  rw [Prog.toDTree_eval G.cut _ _ hq, Search.Comp.eval_toProg]

end CutQueryComplexity.UnitSTMinCut
