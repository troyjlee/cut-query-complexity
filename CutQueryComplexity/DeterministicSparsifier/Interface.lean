import CutQueryComplexity.DeterministicSparsifier.Spectral
import CutQueryComplexity.Graph.Operations
import CutQueryComplexity.Search.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Shared interfaces for Theorem 1 (det-sparsifier.tex, Section 4)

These definitions fix the interfaces between the parts of the proof of Theorem 1.

* `TStatement t K` is Definition 6 (`def:T`): for every `m ≥ 2` and every `2 ≤ β ≤ m^{1−t}`,
  one deterministic program, chosen before the graph, returns for every graph `G` on `m`
  vertices a graph with at most `36 (m − 1)` positive edges and `G ⪯ H ⪯ β G`, with at most
  `K m² / β` queries on the honest oracle `G.cut`. Programs are `Search.Comp` computations; a
  final program is compiled with `Search.Comp.toDTree`, whose budget caps every answer function.
* `CoverList s U Ls` and `CoverProvider Ccov n lists` describe the public lists of Lemma 9
  (`lem:cover`): nonempty lists of subsets of `U` of size at most `5|U|/s` such that every capped
  probability row on `U` (entries at most `1/s`) puts mass at least `1/(2s)` on at least half of
  the list, of length at most `Ccov · s · L` for vertex sets of size at most `n`.
* `RouteData` and `RouteData.Valid` are the output of the attachment construction (Lemma 10,
  `lem:attach`) as consumed by the middle graphs and the assembly (Lemmas 11–12): the learned
  graph `K ≤ G`, the depth `h`, the type of each vertex (`0` for vertices without residual
  edges), the representative distributions `p v`, the pools `C_i`, the common denominator `r`,
  and the load bound `d^R_v p_v(a) ≤ ℓ_{type v} w_G(v,a)` (`eq:load`).
-/

set_option autoImplicit false

namespace CutQueryComplexity.DeterministicSparsifier

open Finset

noncomputable section
open scoped Classical

/-- Definition 6 of det-sparsifier.tex (`def:T`). -/
def TStatement (t K : ℝ) : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ β : ℝ, 2 ≤ β → β ≤ (m : ℝ) ^ (1 - t) →
    ∃ P : Search.Comp (Finset (Fin m)) ℝ (WeightedGraph (Fin m)),
      ∀ G : WeightedGraph (Fin m), (P.eval G.cut).edgeCount ≤ 36 * (m - 1) ∧
        SpectralApprox G (P.eval G.cut) β ∧ (P.cost G.cut : ℝ) ≤ K * (m : ℝ) ^ 2 / β

/-- A covering list of Lemma 9 (`lem:cover`) for the parameter `s` on the set `U`. -/
def CoverList {α : Type} (s : ℕ) (U : Finset α) (Ls : List (Finset α)) : Prop :=
  Ls ≠ [] ∧ (∀ Z ∈ Ls, Z ⊆ U ∧ (Z.card : ℝ) ≤ 5 * U.card / s) ∧
  ∀ x : α → ℝ, (∀ u ∈ U, 0 ≤ x u) → ∑ u ∈ U, x u = 1 → (∀ u ∈ U, x u ≤ 1 / s) →
    Ls.length ≤ 2 * (Ls.filter fun Z => decide (1 / (2 * s : ℝ) ≤ ∑ u ∈ Z, x u)).length

/-- Public covering lists for all parameters `2 ≤ s ≤ |U| ≤ n`, with Lemma 9's length bound
`Ccov · s · L`, `L = ⌈log₂(2n)⌉`. The list depends only on `(s, U)`. -/
def CoverProvider {α : Type} (Ccov n : ℕ) (lists : ℕ → Finset α → List (Finset α)) : Prop :=
  ∀ s : ℕ, ∀ U : Finset α, 2 ≤ s → s ≤ U.card → U.card ≤ n →
    CoverList s U (lists s U) ∧ (lists s U).length ≤ Ccov * s * logLen n

/-- The routing data produced by the attachment construction (Lemma 10). -/
structure RouteData (V : Type) where
  /-- The explicit graph `K` of all removed entries, each counted once. -/
  K : WeightedGraph V
  /-- The depth `h ≥ 1`. -/
  h : ℕ
  /-- The type of each vertex: in `[1, h]` when it has residual edges, `0` when omitted. -/
  type : V → ℕ
  /-- The representative distribution: `p v a` is the probability of the representative `a`. -/
  p : V → V → ℝ
  /-- The pools `C_i`, `1 ≤ i ≤ h`. -/
  pool : ℕ → Finset V
  /-- The common denominator `r` of all probabilities. -/
  r : ℕ

/-- Validity of routing data for `G` with load bounds `ℓ i` (`eq:load`), as used by Lemmas 11–12.
The residual graph is `R = G − K` (`WeightedGraph.subtract`). -/
structure RouteData.Valid {V : Type} [Fintype V] (G : WeightedGraph V) (D : RouteData V)
    (ℓ : ℕ → ℝ) : Prop where
  K_le : ∀ u v, D.K.w u v ≤ G.w u v
  one_le_h : 1 ≤ D.h
  r_pos : 0 < D.r
  type_le : ∀ v, D.type v ≤ D.h
  typed : ∀ v, 0 < (G.subtract D.K).degree v → 1 ≤ D.type v
  p_nonneg : ∀ v a, 0 ≤ D.p v a
  p_sum : ∀ v, 1 ≤ D.type v → ∑ a, D.p v a = 1
  p_pool : ∀ v a, 1 ≤ D.type v → 0 < D.p v a → a ∈ D.pool (D.type v)
  load : ∀ v a, 1 ≤ D.type v →
    (G.subtract D.K).degree v * D.p v a ≤ ℓ (D.type v) * G.w v a
  point : ∀ v, 1 ≤ D.type v → D.type v < D.h → ∃ a, ∀ b, D.p v b = if b = a then 1 else 0
  dyadic : ∀ v a, 1 ≤ D.type v → ∃ k : ℕ, D.p v a = (k : ℝ) / D.r

end

end CutQueryComplexity.DeterministicSparsifier
