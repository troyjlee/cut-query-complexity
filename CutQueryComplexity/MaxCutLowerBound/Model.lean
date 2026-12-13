import CutQueryComplexity.MaxCutLowerBound.Spec

/-! # Decision-tree reductions for the Max-Cut lower bound

* `fails_of_family`: if for every family `Q` of at most `q` shores and every shore `S` there is a
  promised graph `G` answering every shore of `Q` as the reference graph `K` does and on which
  `S` is not `c`-approximate, then no tree of budget `q` is correct. The tree is replayed on
  `K`; `K` itself need not be promised.
* `capAt`, `exists_long_run`, `exists_run_above_threshold`: a correct tree of any budget whose
  promised runs all cost at most `b` can be cut to budget `b` without changing its outputs on
  those runs, so if no budget-`b` tree is correct some promised run costs more than `b`.
-/

set_option autoImplicit false

namespace CutQueryComplexity.MaxCutLowerBound

theorem fails_of_family {n q : ℕ} (K : WeightedGraph (Fin n)) (T : Tree n q) (c ρ : ℝ)
    (h : ∀ (Q : Finset (Finset (Fin n))) (S : Finset (Fin n)), Q.card ≤ q →
      ∃ (G : WeightedGraph (Fin n)) (U : Finset (Fin n)),
        Hard ρ G ∧ Certificate.Consistent K G Q ∧ G.cut S < c * G.cut U) :
    ¬ Correct T c ρ := by
  intro hT
  obtain ⟨G, U, hG, ha, hbad⟩ := h (Certificate.queriedShores T K) (T.eval K.cut)
    ((Certificate.queriedShores_card_le T K).trans (T.cost_le K.cut))
  have hg := hT G hG U
  rw [Certificate.eval_eq_of_consistent T ha] at hg
  exact (not_lt_of_ge hg) hbad

/-- Run `T` for at most `b` queries, answering `∅` if the budget runs out. -/
def capAt {n q : ℕ} (T : Tree n q) (b : ℕ) : Tree n b :=
  DTree.map (fun o : Option (Finset (Fin n)) => o.getD ∅)
    (Prog.toDTree (GHReduction.liftDTree T) b)

theorem capAt_eval {n q b : ℕ} (T : Tree n q) (read : Finset (Fin n) → ℝ)
    (h : T.cost read ≤ b) : (capAt T b).eval read = T.eval read := by
  have hp : Prog.cost read (GHReduction.liftDTree T) ≤ b := by simpa using h
  simp [capAt, Prog.toDTree_eval read _ b hp]

theorem exists_long_run {n q b : ℕ} (T : Tree n q) {c ρ : ℝ} (hT : Correct T c ρ)
    (hb : ∀ T' : Tree n b, ¬ Correct T' c ρ) :
    ∃ G : WeightedGraph (Fin n), Hard ρ G ∧ b < T.cost G.cut := by
  classical
  by_contra! h
  apply hb (capAt T b)
  intro G hG
  rw [capAt_eval T G.cut (h G hG)]
  exact hT G hG

theorem exists_run_above_threshold {n q : ℕ} (T : Tree n q) {c ρ x : ℝ}
    (hx : 0 ≤ x) (hT : Correct T c ρ)
    (hb : ∀ (b : ℕ), (b : ℝ) ≤ x → ∀ T' : Tree n b, ¬ Correct T' c ρ) :
    ∃ G : WeightedGraph (Fin n), Hard ρ G ∧ x < (T.cost G.cut : ℝ) := by
  obtain ⟨G, hG, hcost⟩ := exists_long_run T hT (hb ⌊x⌋₊ (Nat.floor_le hx))
  exact ⟨G, hG, (Nat.floor_lt hx).mp hcost⟩

end CutQueryComplexity.MaxCutLowerBound
