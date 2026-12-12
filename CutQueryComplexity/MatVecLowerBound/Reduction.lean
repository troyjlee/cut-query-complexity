import CutQueryComplexity.MatVecLowerBound.Averaging
import CutQueryComplexity.MatVecLowerBound.Simulation
import CommunicationComplexity.Randomized.Minimax
import CommunicationComplexity.Examples.Disjointness

/-!
# The reduction from set disjointness

Alice and Bob hold subsets `x` and `y` of `[m] × [m]`, indexed by `Fin (m * m)` through
`finProdFinEquiv`. They read them as `0/1` matrices `Ya = matOf x` and `Yb = matOf y`, and put
`P = Ya Ybᵀ`. Then `P_ii` counts the `k` with `(i, k) ∈ x ∩ y`, so `x` and `y` are disjoint exactly
when the diagonal of `P` is zero (`disjoint_iff_diag`), that is, when the minimum cut of the gadget
of `P` has value `2Δ` (`mincutValue_finGadget_eq_iff`).

The hard family `disjFamily m e` is the set of gadgets of the products `Ya Ybᵀ` of `0/1` matrices.
It is a subfamily of the admissible gadgets, so it satisfies the facts of Theorem 45 (a)
(`familyFacts_disj`).

`exists_cost_publicCoin_of_error` is the reduction, at any error `ε`; `exists_cost_publicCoin` is its
case `ε = 1/3`. Let `T` compute the minimum cut value with error at most `ε` on every graph of the
family, and let `k` be its largest query count of positive probability over the family
(`RTree.exists_maxCost`). For each input distribution `ν` on pairs `(x, y)`, averaging
(`RTree.exists_dtree_err`) gives a deterministic tree of budget `k` whose error under `ν` is at most `ε`. The simulation (`exists_simulation`) turns it into a protocol of depth `k · 12 m L`, with
`L = ⌈log₂(m + 1)⌉`, that outputs `true` when the tree's output is `2Δ`; it errs only where the tree
does. Yao's principle (`hasPublicCoin_of_forall_hasDistributional`) then gives a public-coin protocol
for disjointness on `m²` bits with error `ε` and the same cost.
-/

namespace CutQueryComplexity.MatVecLowerBound

open Finset CommunicationComplexity CommunicationComplexity.Examples

variable {m e : ℕ}

/-- The `0/1` matrix of a subset of `[m] × [m]`: entry `(i, k)` is `1` when
`finProdFinEquiv (i, k) ∈ x`. -/
def matOf (x : Finset (Fin (m * m))) : BoolMat m :=
  fun i k => decide (finProdFinEquiv (i, k) ∈ x)

/-- Every `0/1` matrix is `matOf x` for some `x`. -/
theorem matOf_surjective : Function.Surjective (matOf (m := m)) := by
  intro Y
  refine ⟨univ.filter fun a => Y (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2, ?_⟩
  funext i k
  simp only [matOf, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply,
    Bool.decide_eq_true]

/-- **Disjointness is a zero diagonal:** `x` and `y` are disjoint iff
`(matOf x) (matOf y)ᵀ` has zero diagonal. -/
theorem disjoint_iff_diag (x y : Finset (Fin (m * m))) :
    Disjoint x y ↔ ∀ i, prodMat (matOf x) (matOf y) i i = 0 := by
  rw [Finset.disjoint_left]
  constructor
  · intro h i
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hx : finProdFinEquiv (i, k) ∈ x
    · simp [matOf, h hx]
    · simp [matOf, hx]
  · intro h a hax hay
    obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective a
    have h0 := (Finset.sum_eq_zero_iff.mp (h i)) k (mem_univ k)
    simp [matOf, hax, hay] at h0

/-- The hard family: the gadgets of the products `Ya Ybᵀ` of `0/1` matrices. -/
def disjFamily (m e : ℕ) : Set (CapacityGraph (Fin (2 * m + 1 + e)) (301 * m ^ 2)) :=
  {G | ∃ Ya Yb : BoolMat m, G = finGadget m e (prodMat Ya Yb) (admissible_prodMat Ya Yb)}

/-- The facts of Theorem 45 (a) for the hard family. -/
theorem familyFacts_disj (hm : 1 ≤ m) :
    FamilyFacts (disjFamily m e) (finPairs m e) (finH m e) :=
  (familyFacts_admissible hm).mono fun _ ⟨Ya, Yb, hG⟩ =>
    ⟨prodMat Ya Yb, admissible_prodMat Ya Yb, hG⟩

/-- The gadget of the disjointness input `p = (x, y)`. -/
noncomputable def disjGraph (m e : ℕ) (p : Finset (Fin (m * m)) × Finset (Fin (m * m))) :
    CapacityGraph (Fin (2 * m + 1 + e)) (301 * m ^ 2) :=
  finGadget m e (prodMat (matOf p.1) (matOf p.2)) (admissible_prodMat _ _)

theorem disjGraph_mem (p : Finset (Fin (m * m)) × Finset (Fin (m * m))) :
    disjGraph m e p ∈ disjFamily m e :=
  ⟨_, _, rfl⟩

/-- A correct minimum cut value decides disjointness: it is `2Δ` exactly when `x` and `y` are
disjoint. -/
theorem decide_eq_of_mincut (hm : 1 ≤ m) (p : Finset (Fin (m * m)) × Finset (Fin (m * m)))
    (o : ℕ) (ho : (o : ℝ) = mincutValue (disjGraph m e p).toWeighted) :
    decide (o = 2 * delta m) = decide (Disjoint p.1 p.2) := by
  refine decide_eq_decide.mpr ?_
  rw [disjoint_iff_diag,
    ← mincutValue_finGadget_eq_iff (e := e) hm (admissible_prodMat (matOf p.1) (matOf p.2))]
  change o = 2 * delta m ↔ mincutValue (disjGraph m e p).toWeighted = 2 * (delta m : ℝ)
  rw [← ho]
  constructor <;> intro h <;> exact_mod_cast h

/-- **The reduction**, at any error `ε`. If `T` computes the minimum cut value with error at most `ε`
on every graph of the hard family, let `k` be its largest query count of positive probability over the
family: every run of positive probability on every graph of the family makes at most `k` queries, and
`k = 0` or some graph of the family has a run of positive probability with exactly `k` queries. Then
disjointness on `m²` bits has a public-coin protocol with error `ε` and cost `k · 12 m ⌈log₂(m + 1)⌉`. -/
theorem exists_cost_publicCoin_of_error (hm : 1 ≤ m) {q : ℕ} (T : MVTree (2 * m + 1 + e) q) {ε : ℝ}
    (hT : T.SolvesWithError (fun G : disjFamily m e => matVecRead G.1)
      (fun G o => (o : ℝ) = mincutValue G.1.toWeighted) ε) :
    ∃ k : ℕ, (∀ G ∈ disjFamily m e, ∀ p ∈ (T.run (matVecRead G)).support, p.2 ≤ k) ∧
      (k = 0 ∨ ∃ G ∈ disjFamily m e, ∃ p ∈ (T.run (matVecRead G)).support, p.2 = k) ∧
      HasPublicCoinProtocol (disjointness (m * m)) ε (k * (12 * m * bitLen m)) := by
  classical
  have hsucc : ∀ p, 1 - ε ≤ T.successProb (matVecRead (disjGraph m e p))
      (fun o => (o : ℝ) = mincutValue (disjGraph m e p).toWeighted) :=
    fun p => hT ⟨_, disjGraph_mem p⟩
  obtain ⟨k, -, hk, hatt⟩ := RTree.exists_maxCost T (fun p => matVecRead (disjGraph m e p)) univ
  refine ⟨k, ?_, ?_, ?_⟩
  · rintro G ⟨Ya, Yb, rfl⟩ r hr
    obtain ⟨x, rfl⟩ := matOf_surjective Ya
    obtain ⟨y, rfl⟩ := matOf_surjective Yb
    exact hk (x, y) (mem_univ _) r hr
  · rcases hatt with h | ⟨p, -, r, hr, hrk⟩
    · exact Or.inl h
    · exact Or.inr ⟨_, disjGraph_mem p, r, hr, hrk⟩
  refine hasPublicCoin_of_forall_hasDistributional fun ν _ => ⟨fun _ _ => trivial, ?_⟩
  obtain ⟨D, hD, -⟩ := RTree.exists_dtree_err 0 T (fun p => matVecRead (disjGraph m e p))
    (fun p o => (o : ℝ) = mincutValue (disjGraph m e p).toWeighted) univ ν.prob ν.nonneg
    ν.sum_eq_one ε (fun p _ => hsucc p) k (fun p _ => hk p (mem_univ p))
  obtain ⟨π, hπd, hπ⟩ := exists_simulation (e := e) D
  refine ⟨(π.comap matOf matOf).map fun o => decide (o = 2 * delta m), by simpa using hπd, ?_⟩
  refine le_trans (Finset.sum_le_sum fun p _ => ?_) hD
  refine mul_le_mul_of_nonneg_left ?_ (ν.nonneg p)
  rw [RTree.successProb_ofDeterministic, Protocol.run_map, Protocol.run_comap, hπ]
  change wrong _ (decide (D.eval (matVecRead (disjGraph m e p)) = 2 * delta m)) p.1 p.2 ≤
    1 - RTree.goodInd (fun o => (o : ℝ) = mincutValue (disjGraph m e p).toWeighted)
      (D.eval (matVecRead (disjGraph m e p)))
  by_cases hg : (D.eval (matVecRead (disjGraph m e p)) : ℝ) = mincutValue (disjGraph m e p).toWeighted
  · rw [RTree.goodInd, ite_eq_left hg, wrong, disjointness_value, decide_eq_of_mincut hm p _ hg,
      ite_eq_left rfl]
    norm_num
  · rw [RTree.goodInd, ite_eq_right hg, wrong]
    split_ifs <;> norm_num

/-- **The reduction** at error `1/3` (`exists_cost_publicCoin_of_error`). If `T` computes the minimum
cut value with error at most `1/3` on every graph of the hard family, let `k` be its largest query count
of positive probability over the family: every run of positive probability on every graph of the family
makes at most `k` queries, and `k = 0` or some graph of the family has a run of positive probability with
exactly `k` queries. Then disjointness on `m²` bits has a public-coin protocol with error `1/3` and cost
`k · 12 m ⌈log₂(m + 1)⌉`. -/
theorem exists_cost_publicCoin (hm : 1 ≤ m) {q : ℕ} (T : MVTree (2 * m + 1 + e) q)
    (hT : T.SolvesWithError (fun G : disjFamily m e => matVecRead G.1)
      (fun G o => (o : ℝ) = mincutValue G.1.toWeighted) (1 / 3)) :
    ∃ k : ℕ, (∀ G ∈ disjFamily m e, ∀ p ∈ (T.run (matVecRead G)).support, p.2 ≤ k) ∧
      (k = 0 ∨ ∃ G ∈ disjFamily m e, ∃ p ∈ (T.run (matVecRead G)).support, p.2 = k) ∧
      HasPublicCoinProtocol (disjointness (m * m)) (1 / 3) (k * (12 * m * bitLen m)) :=
  exists_cost_publicCoin_of_error hm T hT

end CutQueryComplexity.MatVecLowerBound
