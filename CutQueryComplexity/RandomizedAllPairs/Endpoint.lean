import CutQueryComplexity.RandomizedAllPairs.Budget
import CutQueryComplexity.UnitAllPairsMinCut.Endpoint

/-! # Randomized Gomory–Hu trees of simple graphs in `O(n^{3/2})` cut queries

[RAP] Theorem 1 (*Randomized all-pairs minimum cut: an exact Gomory–Hu tree in `O(n^{3/2})` cut
queries*), milestone M1 of `docs/RANDOMIZED_GOMORY_HU_PLAN.md`.

`program n σ`: run the randomized star program `starProgram σ` on the triangle-padded graph
(`Padded (Fin n)`, `N = 3n`, every degree at least two), take the offline terminal tree
`treeOfStar n` of the returned explicit star on the original vertices, and replace each padded
query by one original query (`paddedQuery`). The only randomness is the initial sparsifier.

* `program_cost`: every supported run on every oracle makes at most `budget n σ` queries, and
  `budget n σ ≤ 2^100 (σ + 1) n^{3/2}` (`starBudget_padded_le`).
* `program_failure`: on every simple graph the output is a Gomory–Hu tree
  (`GHReduction.IsGomoryHuTree`) except with probability at most `(6n + 2)^{-σ}`, the failure
  bound of the KK26 endpoint `AllPairs.allPairsProgram_spec`. On a good sparsifier the core
  returns the star of a map preserving friendly cuts (`starProgram_failure`), and
  `UnitAllPairsMinCut.terminalTree_transfer` turns its terminal tree into a Gomory–Hu tree, exactly
  as in `UnitAllPairsMinCut.program_correct`.

`randomized_gomoryHu_three_halves` is the unfolded statement of `RandomizedGomoryHuTarget`.
`IsGomoryHuTree` with `GHReduction.pathShore_minimum_of_bottleneck` gives a minimum cut for every
pair by deleting any lightest edge of its tree path, including ties and zero cut values.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CutQueryComplexity.RandomizedAllPairs

open WeightedGraph Finset AllPairsAudit AllPairs UnitAllPairsMinCut GHReduction Probability
open scoped Classical
noncomputable section

/-- **[RAP] Theorem 1, the plan's target.** -/
def RandomizedGomoryHuTarget : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ σ : ℝ, 0 ≤ σ →
    ∃ q : ℕ, (q : ℝ) ≤ C * (σ + 1) * (n : ℝ) ^ (3 / 2 : ℝ) ∧
      ∃ R : RTree (Finset (Fin n)) ℝ (Option (GHReduction.CutTree (Fin n))) q,
        (∀ (oracle : Finset (Fin n) → ℝ) (out : Option (GHReduction.CutTree (Fin n)) × ℕ),
          out ∈ (RTree.run oracle R).support → out.2 ≤ q) ∧
        ∀ G : WeightedGraph (Fin n), AllPairsAudit.Unweighted G →
          Probability.mass (R.eval G.cut)
              (fun o => ¬∃ T, o = some T ∧ GHReduction.IsGomoryHuTree G T) ≤
            ENNReal.ofReal ((6 * (n : ℝ) + 2) ^ (-σ))

/-- The public budget on `Fin n`. Irreducible, so that concrete instances such as
`(program 2 1).eval` elaborate without evaluating the index; its value is `budget_eq`. -/
@[irreducible] def budget (n : ℕ) (σ : ℝ) : ℕ := starBudget (Padded (Fin n)) σ

theorem budget_eq (n : ℕ) (σ : ℝ) : budget n σ = starBudget (Padded (Fin n)) σ := by
  unfold budget; rfl

/-- **The public randomized program on `Fin n`.** -/
def program (n : ℕ) (σ : ℝ) :
    RTree (Finset (Fin n)) ℝ (Option (CutTree (Fin n))) (budget n σ) :=
  (((starProgram (V := Padded (Fin n)) σ).map (fun o => o.bind (treeOfStar n))).substitute
    paddedQuery).cast ((Nat.mul_one _).trans (budget_eq n σ).symm)

/-- The law of the public program: its definition, with the budget index forgotten. -/
theorem program_eval (n : ℕ) (σ : ℝ) (read : Finset (Fin n) → ℝ) :
    (program n σ).eval read =
      (((starProgram (V := Padded (Fin n)) σ).map (fun o => o.bind (treeOfStar n))).substitute
        paddedQuery).eval read := by
  rw [program, RTree.eval_cast]

/-- Every supported run on every oracle respects the public budget. -/
theorem program_cost (n : ℕ) (σ : ℝ) (oracle : Finset (Fin n) → ℝ)
    {out : Option (CutTree (Fin n)) × ℕ}
    (ho : out ∈ (RTree.run oracle (program n σ)).support) : out.2 ≤ budget n σ :=
  RTree.cost_le _ _ ho

/-- The budget is `O((σ + 1) n^{3/2})`. -/
theorem budget_le {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ : 0 ≤ σ) :
    (budget n σ : ℝ) ≤ 2 ^ 100 * (σ + 1) * (n : ℝ) ^ (3 / 2 : ℝ) := by
  have h := starBudget_padded_le (Fin n) (by rw [Fintype.card_fin]; exact hn) hσ
  rwa [Fintype.card_fin, ← budget_eq] at h

/-- A good star on the padded graph yields a Gomory–Hu tree on the original vertices. -/
theorem treeOfStar_good {n : ℕ} (hn : 2 ≤ n) (G : WeightedGraph (Fin n)) (hG : Unweighted G)
    {o : Option (WeightedGraph (Padded (Fin n) ⊕ Padded (Fin n)))}
    (ho : GoodStar (paddedGraph G) o) :
    ∃ T, o.bind (treeOfStar n) = some T ∧ IsGomoryHuTree G T := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨p, hp, rfl⟩ := ho
  have hi : Function.Injective
      (fun v : Fin n => (Sum.inl (Sum.inl v) : Padded (Fin n) ⊕ Padded (Fin n))) := by
    intro u v h; simpa using h
  obtain ⟨T, hT, hTt, hTs⟩ := terminalTree_spec (star (paddedGraph G) p) hi
  refine ⟨T.tree, ?_, terminalTree_transfer G hG p hp T (fun u => congrFun hTt u) hTs⟩
  simp only [Option.bind_some, treeOfStar, hT, Option.map_some]

/-- **Failure**: on every simple graph the output is a Gomory–Hu tree except with probability at
most `(6n + 2)^{-σ}`. No minimum-degree or connectivity promise. -/
theorem program_failure {n : ℕ} (hn : 2 ≤ n) {σ : ℝ} (hσ : 0 ≤ σ)
    (G : WeightedGraph (Fin n)) (hG : Unweighted G) :
    mass ((program n σ).eval G.cut) (fun o => ¬∃ T, o = some T ∧ IsGomoryHuTree G T) ≤
      ENNReal.ofReal ((6 * (n : ℝ) + 2) ^ (-σ)) := by
  have hcard : Fintype.card (Padded (Fin n)) = 3 * n := by
    rw [padded_card, Fintype.card_fin]
  have hb : baseB (Padded (Fin n)) = 6 * (n : ℝ) + 2 := by
    simp only [baseB, hcard, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [program_eval, padded_substitute_eval, RTree.eval_map, mass_map, ← hb]
  refine (Probability.mass_mono _ ?_).trans
    (starProgram_failure (paddedGraph G) (padded_unweighted hG) (by rw [hcard]; omega) hσ)
  intro o hbad hgood
  exact hbad (treeOfStar_good hn G hG hgood)

/-- **[RAP] Theorem 1**: an exact Gomory–Hu tree of every simple graph in `O_σ(n^{3/2})`
randomized cut queries, with failure probability at most `(6n + 2)^{-σ}`. -/
theorem randomized_gomoryHu_three_halves :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ σ : ℝ, 0 ≤ σ →
      ∃ q : ℕ, (q : ℝ) ≤ C * (σ + 1) * (n : ℝ) ^ (3 / 2 : ℝ) ∧
        ∃ R : RTree (Finset (Fin n)) ℝ (Option (GHReduction.CutTree (Fin n))) q,
          (∀ (oracle : Finset (Fin n) → ℝ) (out : Option (GHReduction.CutTree (Fin n)) × ℕ),
            out ∈ (RTree.run oracle R).support → out.2 ≤ q) ∧
          ∀ G : WeightedGraph (Fin n), AllPairsAudit.Unweighted G →
            Probability.mass (R.eval G.cut)
                (fun o => ¬∃ T, o = some T ∧ GHReduction.IsGomoryHuTree G T) ≤
              ENNReal.ofReal ((6 * (n : ℝ) + 2) ^ (-σ)) :=
  ⟨2 ^ 100, by positivity, fun n hn σ hσ => ⟨budget n σ, budget_le (by omega) hσ, program n σ,
    fun oracle _ ho => program_cost n σ oracle ho, fun G hG => program_failure hn hσ G hG⟩⟩

theorem randomizedGomoryHuTarget : RandomizedGomoryHuTarget :=
  randomized_gomoryHu_three_halves

/-- **The answer-table corollary**: every ordered pair of distinct vertices gets a minimum
separating shore with its exact value, read off the same tree with no further queries, except
with probability at most `(6n + 2)^{-σ}`. This is the form of the KK26 endpoint
`AllPairs.allPairsProgram_spec`, with `O(n^{3/2})` in place of `O(n^{3/2} log² n)` queries. -/
theorem randomized_allPairs_three_halves :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ σ : ℝ, 0 ≤ σ →
      ∃ q : ℕ, (q : ℝ) ≤ C * (σ + 1) * (n : ℝ) ^ (3 / 2 : ℝ) ∧
        ∃ R : RTree (Finset (Fin n)) ℝ (Answers (Fin n)) q,
          (∀ (oracle : Finset (Fin n) → ℝ) (out : Answers (Fin n) × ℕ),
            out ∈ (RTree.run oracle R).support → out.2 ≤ q) ∧
          ∀ G : WeightedGraph (Fin n), AllPairsAudit.Unweighted G →
            Probability.mass (R.eval G.cut) (fun o => ¬allPairsGood G o) ≤
              ENNReal.ofReal ((6 * (n : ℝ) + 2) ^ (-σ)) := by
  refine ⟨2 ^ 100, by positivity, fun n hn σ hσ => ⟨budget n σ, budget_le (by omega) hσ,
    (program n σ).map answersOf, fun oracle _ ho => RTree.cost_le _ _ ho, fun G hG => ?_⟩⟩
  rw [RTree.eval_map, mass_map]
  refine (Probability.mass_mono _ ?_).trans (program_failure hn hσ G hG)
  rintro o hbad ⟨T, rfl, hGH⟩
  apply hbad
  intro s t hst
  obtain ⟨h1, h2⟩ := cutTreeAnswer_correct G T hGH hst
  exact ⟨h1, h2.symm⟩

end

end CutQueryComplexity.RandomizedAllPairs
