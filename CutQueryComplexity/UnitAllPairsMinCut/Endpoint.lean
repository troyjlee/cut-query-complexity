import CutQueryComplexity.UnitAllPairsMinCut.Budget

/-! # Deterministic all-pairs minimum cuts in `O(n^{3/2} √L)` queries (endpoint)

`deterministic_gomoryHu_three_halves` is the plan's `DeterministicAllPairsTarget`: one public
deterministic cut-query tree per `n`, with at most `C n^{3/2} √⌈log₂ 2n⌉` queries on every answer
function, returns a Gomory–Hu tree on the original vertex set of every simple graph on `n ≥ 2`
vertices. The tree is `program n` (`program_correct`, `program_cost`, `budget_le_real`).

`deterministic_allPairs_three_halves`: the answer-table corollary, by the zero-query map
`cutTreeAnswer` (`AllPairs.allPairsGood`: for every ordered pair a minimum separating shore with
its exact value; any least-weight edge of the tree path is used).
-/

set_option autoImplicit false

namespace CutQueryComplexity.UnitAllPairsMinCut

open CutQueryComplexity GHReduction AllPairs

/-- **The plan's target.** -/
def DeterministicAllPairsTarget : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    ∃ q : ℕ, (q : ℝ) ≤ C * (n : ℝ) ^ (3 / 2 : ℝ) *
        Real.sqrt (Nat.clog 2 (2 * n) : ℝ) ∧
      ∃ D : DTree (Finset (Fin n)) ℝ (Option (GHReduction.CutTree (Fin n))) q,
        (∀ read, D.cost read ≤ q) ∧
        ∀ G : WeightedGraph (Fin n), AllPairsAudit.Unweighted G →
          ∃ T, D.eval G.cut = some T ∧ GHReduction.IsGomoryHuTree G T

/-- **Deterministic Gomory–Hu trees of simple graphs in `O(n^{3/2} √L)` cut queries.** -/
theorem deterministic_gomoryHu_three_halves :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ q : ℕ, (q : ℝ) ≤ C * (n : ℝ) ^ (3 / 2 : ℝ) *
          Real.sqrt (Nat.clog 2 (2 * n) : ℝ) ∧
        ∃ D : DTree (Finset (Fin n)) ℝ (Option (GHReduction.CutTree (Fin n))) q,
          (∀ read, D.cost read ≤ q) ∧
          ∀ G : WeightedGraph (Fin n), AllPairsAudit.Unweighted G →
            ∃ T, D.eval G.cut = some T ∧ GHReduction.IsGomoryHuTree G T :=
  ⟨budgetConst, budgetConst_pos, fun n hn => ⟨budget n, budget_le_real hn, program n,
    program_cost n, fun G hG => program_correct n hn G hG⟩⟩

theorem deterministicAllPairsTarget : DeterministicAllPairsTarget :=
  deterministic_gomoryHu_three_halves

noncomputable section

/-- The answer table of a returned tree (zero queries). -/
def answersOf {n : ℕ} : Option (CutTree (Fin n)) → Answers (Fin n)
  | some T => fun s t => ⟨(cutTreeAnswer T s t).1, (cutTreeAnswer T s t).2⟩
  | none => fun _ _ => ⟨∅, 0⟩

/-- **The answer-table corollary**: every ordered pair gets a minimum separating shore with its
exact value, from the same public tree. -/
theorem deterministic_allPairs_three_halves :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ q : ℕ, (q : ℝ) ≤ C * (n : ℝ) ^ (3 / 2 : ℝ) *
          Real.sqrt (Nat.clog 2 (2 * n) : ℝ) ∧
        ∃ D : DTree (Finset (Fin n)) ℝ (Answers (Fin n)) q,
          (∀ read, D.cost read ≤ q) ∧
          ∀ G : WeightedGraph (Fin n), AllPairsAudit.Unweighted G →
            allPairsGood G (D.eval G.cut) := by
  refine ⟨budgetConst, budgetConst_pos, fun n hn => ⟨budget n, budget_le_real hn,
    (program n).map answersOf, fun read => DTree.cost_le _ _, fun G hG => ?_⟩⟩
  obtain ⟨T, hT, hGH⟩ := program_correct n hn G hG
  intro s t hst
  rw [DTree.eval_map, hT]
  obtain ⟨h1, h2⟩ := cutTreeAnswer_correct G T hGH hst
  exact ⟨h1, h2.symm⟩

end

end CutQueryComplexity.UnitAllPairsMinCut

#print axioms CutQueryComplexity.UnitAllPairsMinCut.program_correct
#print axioms CutQueryComplexity.UnitAllPairsMinCut.deterministic_gomoryHu_three_halves
#print axioms CutQueryComplexity.UnitAllPairsMinCut.deterministic_allPairs_three_halves
