import CutQueryComplexity.Model.Randomized
import CutQueryComplexity.Problem.Basic

/-!
# Randomized matrix-vector queries for minimum cut: the specification

The target of the randomized matrix-vector lower bound (Theorem 45 of the quantum cut-query paper).
For every large `n` there are a family `𝒢` of connected graphs on `Fin n` with natural weights at most
`W ≤ 76 n²`, a list `L` of at most `n / 2` two-element shores and a graph `H` with at most `2n` edges,
such that:

* every minimum cut of every `G ∈ 𝒢` has a shore in `L`, and `99 c_H(X) ≤ 100 c_G(X) ≤ 100 c_H(X)` for
  all `X` (`FamilyFacts`);
* every randomized algorithm that outputs the minimum cut value with probability at least `2/3` on
  every `G ∈ 𝒢` has, on some `G ∈ 𝒢`, a run of positive probability with at least `κ n / log n`
  matrix-vector queries.

A matrix-vector query names a set `x` of vertices, standing for the vector `1_x ∈ {0,1}^V`, and is
answered by `A_G 1_x`, the vector whose entry at `v` is `∑_{u ∈ x} w(u, v)`. Randomized algorithms are
the library's bounded stochastic decision trees `RTree`, which draw each step from an arbitrary
probability mass function; the number of queries is counted in the worst case over the coins.
`L` and `H` do not depend on `G`, so the bound also holds for algorithms that know them.
-/

namespace CutQueryComplexity.MatVecLowerBound

/-- The matrix-vector query: the set `x` (the vector `1_x`) is answered by `A_G 1_x`, whose entry
at `v` is `∑_{u ∈ x} w(u, v)`. -/
def matVecRead {n W : ℕ} (G : CapacityGraph (Fin n) W) (x : Finset (Fin n)) : Fin n → ℕ :=
  fun v => ∑ u ∈ x, (G.w u v : ℕ)

/-- Randomized matrix-vector algorithms with at most `q` queries and a natural-number output. -/
abbrev MVTree (n q : ℕ) := RTree (Finset (Fin n)) (Fin n → ℕ) ℕ q

/-- Part (a) of Theorem 45 for a family `𝒢`, a list `L` of shores and a graph `H`. -/
def FamilyFacts {n W : ℕ} (𝒢 : Set (CapacityGraph (Fin n) W)) (L : Finset (Finset (Fin n)))
    (H : CapacityGraph (Fin n) W) : Prop :=
  2 * L.card ≤ n ∧ (∀ S ∈ L, S.card = 2) ∧ H.toWeighted.edgeCount ≤ 2 * n ∧
    ∀ G ∈ 𝒢, G.toWeighted.support.Connected ∧
      (∀ S, IsMinCut G.toWeighted S → S ∈ L ∨ Sᶜ ∈ L) ∧
      ∀ X, 99 * H.cut X ≤ 100 * G.cut X ∧ G.cut X ≤ H.cut X

/-- **Theorem 45.** Some run of every algorithm that is correct with probability `2/3` on every
graph of the family makes at least `κ n / log n` queries on some graph of the family. -/
def Target : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ (W : ℕ) (𝒢 : Set (CapacityGraph (Fin n) W)) (L : Finset (Finset (Fin n)))
      (H : CapacityGraph (Fin n) W),
      W ≤ 76 * n ^ 2 ∧ FamilyFacts 𝒢 L H ∧
      ∀ (q : ℕ) (T : MVTree n q),
        T.SolvesWithError (fun G : 𝒢 => matVecRead G.1)
          (fun G o => (o : ℝ) = mincutValue G.1.toWeighted) (1 / 3) →
        ∃ G ∈ 𝒢, ∃ p ∈ (T.run (matVecRead G)).support,
          κ * (n : ℝ) ≤ (p.2 : ℝ) * Real.log n

/-- `Target` with `FamilyFacts` and `matVecRead` unfolded, so that the statement shows the whole
specification. -/
theorem target_iff_unfolded : Target ↔
    ∃ κ : ℝ, 0 < κ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ (W : ℕ) (𝒢 : Set (CapacityGraph (Fin n) W)) (L : Finset (Finset (Fin n)))
        (H : CapacityGraph (Fin n) W),
        W ≤ 76 * n ^ 2 ∧
        (2 * L.card ≤ n ∧ (∀ S ∈ L, S.card = 2) ∧ H.toWeighted.edgeCount ≤ 2 * n ∧
          ∀ G ∈ 𝒢, G.toWeighted.support.Connected ∧
            (∀ S, IsMinCut G.toWeighted S → S ∈ L ∨ Sᶜ ∈ L) ∧
            ∀ X, 99 * H.cut X ≤ 100 * G.cut X ∧ G.cut X ≤ H.cut X) ∧
        ∀ (q : ℕ) (T : RTree (Finset (Fin n)) (Fin n → ℕ) ℕ q),
          T.SolvesWithError (fun (G : 𝒢) (x : Finset (Fin n)) (v : Fin n) => ∑ u ∈ x, (G.1.w u v : ℕ))
            (fun G o => (o : ℝ) = mincutValue G.1.toWeighted) (1 / 3) →
          ∃ G ∈ 𝒢, ∃ p ∈ (T.run (fun x v => ∑ u ∈ x, (G.w u v : ℕ))).support,
            κ * (n : ℝ) ≤ (p.2 : ℝ) * Real.log n :=
  Iff.rfl

end CutQueryComplexity.MatVecLowerBound
