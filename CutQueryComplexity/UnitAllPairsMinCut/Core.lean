import CutQueryComplexity.UnitAllPairsMinCut.Recovery
import CutQueryComplexity.UnitAllPairsMinCut.TerminalTree

/-! # The core program and the public tree (plan milestone 6)

`coreProg` (on any simple graph of at least two vertices): the public schedule of routing rounds
from the identity block map at level `j₀`, then the final recovery, then the explicit block star
`publicStar`. `core_spec`: on an unweighted graph the output is the star of a block map that
preserves friendly cuts, with at most `coreCap N` queries.

`program n`: the core program on the triangle-padded graph (`Padded (Fin n)`, `N = 3n`) followed
by the offline terminal tree of the star on the original vertices, compiled once with
`Prog.toDTree` at the public cap `budget n = coreCap (3n)`, with each padded query replaced by one
original query (`paddedQuery`). `program_correct`: for `n ≥ 2` and every unweighted graph on
`Fin n` it returns a Gomory–Hu tree (`terminalTree_transfer`); `program_cost`: at most
`budget n` queries on every answer function.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CutQueryComplexity.UnitAllPairsMinCut

open WeightedGraph Finset AllPairsAudit AllPairs UnitGlobalMinCut Search GHReduction
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The core cap. -/
def coreCap (N : ℕ) : ℕ := schedCost N (level0 N + 1) (level0 N) + finalCap N

/-- **The core program.** -/
def coreProg : Prog (Finset V) ℝ (WeightedGraph (V ⊕ V)) :=
  (roundsProg (level0 (Fintype.card V) + 1) (level0 (Fintype.card V)) id).bind fun p =>
    (recoverProg p (sqB (Fintype.card V))).toProg.map fun Rd => publicStar p Rd.1 Rd.2

theorem rInv_id {G : WeightedGraph V} (hG : Unweighted G) :
    RInv G id (level0 (Fintype.card V)) := by
  refine ⟨fun S _ _ u v h => by rw [show u = v from h], ?_, ?_⟩
  · have : pinned (id : V → V) = ∅ := by
      ext x; simp [pinned]
    simp [pinnedLabels, this]
  · set N := Fintype.card V
    have hcut : ∀ b, G.cut (fiber id b) ≤ N := by
      intro b
      have : fiber (id : V → V) b = {b} := by ext x; simp
      rw [this, G.cut_singleton]
      unfold degree
      calc ∑ u, G.w b u ≤ ∑ _u : V, (1 : ℝ) := sum_le_sum fun u _ => by
            rcases hG b u with h | h <;> simp [h]
        _ = N := by simp [N]
    have h1 : (∑ b, G.cut (fiber id b)) ≤ (N : ℝ) * N := by
      calc (∑ b, G.cut (fiber id b)) ≤ ∑ _b : V, (N : ℝ) := sum_le_sum fun b _ => hcut b
        _ = N * N := by simp [N]
    have h2 : N * N ≤ KK N * 2 ^ level0 N := by
      have hB := lt_sqB_sq N
      have hl := sqB_le_two_pow_level0 N
      unfold KK
      calc N * N ≤ N * sqB N ^ 2 := Nat.mul_le_mul_left _ hB.le
        _ = N * sqB N * sqB N := by ring
        _ ≤ N * sqB N * 2 ^ level0 N := Nat.mul_le_mul_left _ hl
    have h2R : (N : ℝ) * N ≤ (KK N : ℝ) * 2 ^ level0 N := by exact_mod_cast h2
    have hK : (0 : ℝ) ≤ KK N * 2 ^ level0 N := by positivity
    linarith

/-- **The core program**: on an unweighted graph, the exact star of a block map preserving
friendly cuts, within the core cap. -/
theorem core_spec {G : WeightedGraph V} (hG : Unweighted G) (hN : 2 ≤ Fintype.card V) :
    ∃ p, PreservesFriendly G p ∧ (coreProg (V := V)).eval G.cut = star G p ∧
      (coreProg (V := V)).cost G.cut ≤ coreCap (Fintype.card V) := by
  obtain ⟨hI, hc⟩ := rounds_spec hG hN (level0 (Fintype.card V) + 1) (level0 (Fintype.card V))
    id (rInv_id hG) le_rfl
  set p := (roundsProg (level0 (Fintype.card V) + 1) (level0 (Fintype.card V)) id).eval G.cut
  have hfl : finalLevel (level0 (Fintype.card V) + 1) (level0 (Fintype.card V)) ≤ 80 :=
    finalLevel_le (by omega)
  have hbd : (∑ b, G.cut (fiber p b)) ≤ 2 * (KK (Fintype.card V) : ℝ) * 2 ^ 80 := by
    refine hI.2.2.trans ?_
    have : (2 : ℝ) ^ finalLevel (level0 (Fintype.card V) + 1) (level0 (Fintype.card V)) ≤
        2 ^ 80 := pow_le_pow_right₀ (by norm_num) hfl
    have hK : (0 : ℝ) ≤ 2 * KK (Fintype.card V) := by positivity
    nlinarith
  refine ⟨p, hI.1, ?_, ?_⟩
  · simp only [coreProg, Prog.eval_bind, Prog.eval_map, Comp.eval_toProg]
    rw [recoverProg_eval hG]
    exact publicStar_correct G p
  · simp only [coreProg, Prog.cost_bind, Prog.cost_map, Comp.cost_toProg]
    have := recoverProg_cost hG p hN hbd
    change (roundsProg (level0 (Fintype.card V) + 1) (level0 (Fintype.card V)) id).cost G.cut +
      (recoverProg p (sqB (Fintype.card V))).cost G.cut ≤ _
    unfold coreCap
    omega

/-! ## The public tree on `Fin n` -/

/-- The offline terminal tree of an explicit star on the original vertices. -/
def treeOfStar (n : ℕ) (H : WeightedGraph (Padded (Fin n) ⊕ Padded (Fin n))) :
    Option (CutTree (Fin n)) :=
  (terminalTree H fun v : Fin n => (Sum.inl (Sum.inl v) : Padded (Fin n) ⊕ Padded (Fin n))).map
    SteinerCutTree.tree

/-- **The public cap.** Irreducible, so that concrete instances such as `program 4` elaborate
without evaluating the index; its value is `budget_eq`. -/
@[irreducible] def budget (n : ℕ) : ℕ := coreCap (3 * n)

theorem budget_eq (n : ℕ) : budget n = coreCap (3 * n) := by unfold budget; rfl

/-- **The public tree**: one `Prog` compiled at the public cap, padded queries substituted. -/
def program (n : ℕ) : DTree (Finset (Fin n)) ℝ (Option (CutTree (Fin n))) (budget n) :=
  ((((((coreProg (V := Padded (Fin n))).map (treeOfStar n)).toDTree (budget n)).substitute
    paddedQuery).map Option.join)).cast (Nat.mul_one _)

theorem program_cost (n : ℕ) (read : Finset (Fin n) → ℝ) : (program n).cost read ≤ budget n :=
  DTree.cost_le _ _

/-- **Correctness**: a Gomory–Hu tree on the original vertices, for every unweighted graph. -/
theorem program_correct (n : ℕ) (hn : 2 ≤ n) (G : WeightedGraph (Fin n))
    (hG : AllPairsAudit.Unweighted G) :
    ∃ T, (program n).eval G.cut = some T ∧ IsGomoryHuTree G T := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hcard : Fintype.card (Padded (Fin n)) = 3 * n := by
    rw [padded_card, Fintype.card_fin]
  obtain ⟨p, hp, heval, hcost⟩ := core_spec (padded_unweighted hG)
    (by rw [hcard]; omega : 2 ≤ Fintype.card (Padded (Fin n)))
  rw [hcard, ← budget_eq] at hcost
  have hi : Function.Injective
      (fun v : Fin n => (Sum.inl (Sum.inl v) : Padded (Fin n) ⊕ Padded (Fin n))) := by
    intro u v h; simpa using h
  obtain ⟨T, hT, hTt, hTs⟩ := terminalTree_spec (star (paddedGraph G) p) hi
  have hGH : IsGomoryHuTree G T.tree :=
    terminalTree_transfer G hG p hp T (fun u => congrFun hTt u) hTs
  refine ⟨T.tree, ?_, hGH⟩
  have horacle : (fun A => (paddedQuery A).eval G.cut) = (paddedGraph G).cut :=
    funext fun A => paddedQuery_eval G A
  have hc : ((coreProg (V := Padded (Fin n))).map (treeOfStar n)).cost (paddedGraph G).cut ≤
      budget n := by
    rw [Prog.cost_map]; exact hcost
  simp only [program, DTree.eval_cast, DTree.eval_map, DTree.eval_substitute, horacle,
    Prog.toDTree_eval _ _ _ hc, Prog.eval_map, heval, treeOfStar, hT, Option.map_some,
    Option.join]
  rfl

end

end CutQueryComplexity.UnitAllPairsMinCut
