# Coverage of the 48 minimum-cut problems

The best known cut-query bounds for minimum cuts form a table of 48 cells:
three problems (global, s–t, and all-pairs minimum cut), four graph classes
(undirected or directed, unweighted or weighted), and four models
(deterministic, certificate, randomized, quantum). This page gives, for each
cell, the Lean theorem that proves its bound and the source of the argument.

**42 of the 48 unrestricted-class upper bounds are proved.** The other six
are the arbitrary-real weighted quantum cells, which the finite-answer quantum
model cannot state. All six have checked integral-capacity versions; see
[the end of this page](#the-six-weighted-quantum-cells).

## Conventions

- There are `n ≥ 2` labeled vertices. Unweighted means 0/1 capacities; a
  digraph may contain both arcs of an antiparallel pair. Weighted means
  arbitrary nonnegative real capacities.
- Undirected queries return the weight of the edges crossing a shore `S`;
  directed queries return the weight of the arcs leaving `S`.
- Every output is an exact value together with a minimizing shore of the input
  graph. All-pairs asks for every pair of distinct vertices, ordered pairs for
  digraphs.
- An algorithm is a program fixed before the graph, and its query bound holds
  for every oracle. Randomized and quantum algorithms fail with probability at
  most `1/3` unless the row says otherwise.
- A certificate is a set `Q` of shores, chosen with knowledge of the input,
  such that every competitor graph agreeing with the input on `Q` has the same
  claimed output. The competitor class is either *any* (arbitrary nonnegative
  real weights, any support) or *unit* (0/1 capacities). The certificate bounds
  in the unweighted tables are defined against unit competitors, the input's own
  class. An *any* entry there is the stronger statement.
- Lean names are relative to the `CutQueryComplexity` namespace.
  [`tests/downstream/Coverage.lean`](../tests/downstream/Coverage.lean) checks
  the coverage exports by cell, and the files in
  [`CutQueryComplexityChecks/`](../CutQueryComplexityChecks) audit every theorem
  below.

A theorem for a larger class covers the smaller one: the weighted theorems
prove the corresponding unweighted cells. The table bound is the one the cell records; the
proved bound is the literal statement. The [new lower bounds and one-batch
refinements](#cut48-refinements) are distinct from the unrestricted upper bounds.

## Undirected, unweighted

| Problem | Model | Table bound | Lean theorem | Proved bound | Source |
| --- | --- | --- | --- | --- | --- |
| Global | Deterministic | `O(n^{4/3} log² n)` | `UnitGlobalMinCut.deterministic_mincut_four_thirds` (all minimum cuts: `UnitGlobalMinCut.deterministic_all_mincuts_four_thirds`; earlier route `BoundedFlowMinCut.program_correct`, `n + C n (⌊√n⌋+1) (⌈log₂(2n+2)⌉+1)² + 1`, `C = 83 + 48·3⁸`, after [KM26] Thm. 1.1) | `2·10⁶ n^{4/3} ⌈log₂ 2n⌉²` | [DCS] Thm. 2 |
| Global | Certificate | `O(n log² n)` | `Certificate.exists_minCut_witnessCertificate` (weighted) | `18 n ⌈log₂ 2n⌉²`, any competitor | [P1] Thm. 1 |
| Global | Randomized | `O(n)` | `StarContraction2022.Randomized.exists_uniform_linear_program` | `C n` | [AEG+22] Thm. 1.1 |
| Global | Quantum | `O(√n log⁵ n)` | `StarContraction2022.Quantum.Global.public_natural_log_five_endpoint` | `C √n ln⁵(2n)` | [AEG+22] Thm. 1.3 |
| s–t | Deterministic | `O(n^{3/2} √log n)` | `UnitAllPairsMinCut.deterministic_allPairs_three_halves` (select the prescribed pair's answer offline; no additional queries) | `C n^{3/2} √⌈log₂ 2n⌉` | [DCS] Thm. 2 (all-pairs corollary) |
| s–t | Certificate | `O(n)` | `Certificate.TreePattern.exists_terminal_tree_certificate` (weighted) | `4n`, any competitor | [P1] Lemma 2 |
| s–t | Randomized | `O(n^{3/2}/log n)` | `AllPairsSaving.singlePair_saving` (one prescribed pair; the deterministic part from any `H` with `(1 ± 1/(log² 2n + 4))` cut bounds: `AllPairsSaving.pairTree_spec`; earlier routes through all pairs: `RandomizedAllPairs.randomized_allPairs_three_halves`, `2¹⁰⁰ (σ+1) n^{3/2}` [RAP] Thm. 1, and `AllPairs.allPairsProgram_spec`, `600000 (σ+8) n√n (⌈log₂ n⌉+4)²` [KK26] Thm. 1.2) | `2⁶⁰ (σ+1) n^{3/2} / log 2n`, failure `≤ n^{-σ}`; the output is a minimum shore `S`, and its value is one more query `c_G(S)` | [LS] Thm. 1 (one pair) |
| s–t | Quantum | `O(n)` | `Quantum.LinearReconstruction.exists_unit_terminal` | `6n`, probability one | [LSZ21] Thm. 28 |
| All-pairs | Deterministic | `O(n^{3/2} √log n)` | `UnitAllPairsMinCut.deterministic_gomoryHu_three_halves` (a Gomory–Hu tree; answer table: `UnitAllPairsMinCut.deterministic_allPairs_three_halves`; earlier route `DeterministicAPMCExpansion.Pruning.deterministic_allPairs`, `C n^{5/3} (⌈log₂(2n+2)⌉+1)⁵`, after [P2] Thm. 2) | `C n^{3/2} √⌈log₂ 2n⌉` | [DCS] Thm. 2 |
| All-pairs | Certificate | `O(n²/log n)` | `Certificate.UnitAllPairs.exists_unit_allPairs_certificate` | **`3n`**, unit competitor | three queries per vertex |
| All-pairs | Randomized | `O(n^{3/2}/log^{1/5} n)` | `AllPairsSaving.gomoryHu_saving` (a Gomory–Hu tree; the deterministic part from any `H` with `(1 ± 1/(log² 2n + 4))` cut bounds: `AllPairsSaving.allPairsTree_correct`, `2³⁵ n^{3/2} / log^{1/5} 2n` queries; earlier routes: `RandomizedAllPairs.randomized_gomoryHu_three_halves`, answer table `RandomizedAllPairs.randomized_allPairs_three_halves`, `2¹⁰⁰ (σ+1) n^{3/2}` [RAP] Thm. 1, and `AllPairs.allPairsProgram_spec`, after [KK26] Thm. 1.2) | `2⁶⁰ (σ+1) n^{3/2} / log^{1/5} 2n`, failure `≤ n^{-σ}` | [LS] Thm. 1 |
| All-pairs | Quantum | `O(n)` | `Quantum.LinearReconstruction.exists_unit_allPairs` | `6n`, probability one | [LSZ21] Thm. 28 |

`L(n) = max(1, ⌈log₂ 2n⌉)` is `DetMinCut.logL`. The deterministic global
cell follows Sections 7–8 of the manuscript *Deterministic cut sparsification
across the full distortion range* [DCS] (not yet public), with the plan in
[`DETERMINISTIC_GLOBAL_MINCUT_PLAN.md`](DETERMINISTIC_GLOBAL_MINCUT_PLAN.md).
The program (`UnitGlobalMinCut.program`) returns the minimum-cut value and the
complete family of minimum-cut shores; the cell's shore is one member of the
family, chosen offline. Below minimum degree `max(32, s)`, `s = ⌈n^{1/3}⌉ L`, it
recovers a forest certificate at level `δ + 1`. Otherwise it runs two passes of
deterministic rerouting (representatives chosen by a potential argument, middle
edges learned by dyadic rectangle sums) followed by an offline split of the blocks
and the library's shaving step, so that every minimum cut with both sides of size
at least two remains a union of blocks with `O(n s)` interblock edges; it then
learns those edges exactly and compares all unions of blocks with all singletons
and their complements. The earlier route `BoundedFlowMinCut` uses the two branches
of [KM26] (a `2δ` threshold certificate for small
minimum degree `δ`, bounded max-flows from a dominating set for large `δ`) with
the degree cutoff `(⌊√n⌋+1)(⌈log₂(2n+2)⌉+1)` instead of `√n`, which balances
them to `log²` (`BoundedFlowMinCut`). The
weighted `log⁵` theorem below still covers this cell as well.

The deterministic all-pairs cell follows Section 9 of [DCS], with the plan in
[`DETERMINISTIC_ALL_PAIRS_MINCUT_PLAN.md`](DETERMINISTIC_ALL_PAIRS_MINCUT_PLAN.md).
The program (`UnitAllPairsMinCut.program`) works on the triangle-padded graph
(`N = 3n`, minimum degree at least two) and carries a block map that keeps every
one-sixth-friendly cut of value at most `2N` a union of blocks. At levels
`j₀ = ⌈log₂ B⌉, ⌊3j₀/4⌋, …` (while `j > 80`, `B = ⌊√N⌋ + 1`) it routes edges along rank
intervals of step `s = 2^j (⌊√j⌋ + 1)` inside groups of `b = min(B(⌊√j⌋ + 1), N)`
singleton vertices, which gives an explicit graph of quality `1 + 2s` on the
blocks; the rank searches are binary searches batched per row and depth, whose
left-child counts are decoded per dyadic mass band from fixed test families
(coordinates for small bands, the library's dense families otherwise). An offline split and the library's shaving step then keep the
invariant with `O(N √(sN))` interblock edges. Finally it recovers every residual
row by sparse decoding, forms the explicit block star, and returns an offline
Steiner cut tree of the star on the original vertices, which is a Gomory–Hu tree
of the input.

The deterministic s–t min-cut cell is the zero-query projection of the
all-pairs answer table above. It asks for a value and a minimizing shore, not
an explicit edge-flow vector. For the stronger output of an integral maximum
s–t flow, `UnitSTMinCut.deterministic_st_three_halves` and
`UnitSTMinCut.deterministic_st_three_halves_direct` give `O(n^{3/2} log n)`
queries (the direct program has constant `2²⁵`). These follow Section 8 of [DCS]
(Theorem 2(c), Remark 35), with the plan in
section 4 of [`DETERMINISTIC_SPARSIFIER_PLAN.md`](DETERMINISTIC_SPARSIFIER_PLAN.md). Both programs
(`UnitSTMinCut/`) peel vertices of degree below `D = ⌈√n L⌉`, decoding their rows with sparse
count families, keep `D` learned neighbours per core vertex, and grow the explicit graph by
phases with integer shore weights `2^{h − c_J(S)}`, sparse augmentation and the long-edge search,
so each phase halves the flow deficit. The first takes the target value and the shore from the
deterministic Gomory–Hu tree; the second finds the value by midpoint phases and the shore by
residual reachability, and does not import `UnitAllPairsMinCut`. Both stop with a default output
at the first reply that no simple graph gives (`UnitSTMinCut.Guard.guard`).

The table bound `n²/log n` of the unweighted all-pairs certificate comes from
Grebinski–Kucherov reconstruction [GK00]. The Lean certificate is linear: for
each vertex `v` it queries `{v}`, the neighborhood `N(v)`, and `N(v) ∪ {v}`.
Against 0/1 competitors these answers force every edge at `v`.

## Undirected, weighted

| Problem | Model | Table bound | Lean theorem | Proved bound | Source |
| --- | --- | --- | --- | --- | --- |
| Global | Deterministic | `O(n^{3/2} log³ n (log log n)²)` | `UndirectedClosure.deterministic_mincut_shore_value_log3loglog2` (also `_log5`, `C n (⌊√n⌋+1) L(n)⁵`; second route `TreeCutSparsifier.deterministic_mincut_two_stage`; all minimum cuts `AllMinCuts.deterministic_all_mincuts_log3loglog2`) | `C n (⌊√n⌋+1) L(n)³ L(L(n))²` | [P1] Thm. 4 |
| Global | Certificate | `O(n log² n)` | `Certificate.exists_minCut_witnessCertificate` | `18 n ⌈log₂ 2n⌉²`, any competitor | [P1] Thm. 1 |
| Global | Randomized | `O(n log⁸ n)` | `WeightedMinCut.Endpoint.weighted_global` (all minimum cuts: `AllMinCuts.randomized_all_mincuts`, `2·10⁸ (s+8) n ln²(2n)`, failure `(2n+2)^{-s}`) | **`10⁹ n ln²(2n)`** | [MN20] Thm. 1.2, with the sparsifier of [PRW24] Thm. 4.13 |
| Global | Quantum | `O(n log⁸ n)` | not formalized; for integral capacities see [below](#the-six-weighted-quantum-cells) | | |
| s–t | Deterministic | `O(n²)` | `Reconstruction.WeightedUndirected.deterministic_terminal` | `n + C(n,2) ≤ n²` | reconstruction |
| s–t | Certificate | `O(n)` | `Certificate.TreePattern.exists_terminal_tree_certificate` | `4n`, any competitor | [P1] Lemma 2 |
| s–t | Randomized | `O(n²)` | `Reconstruction.WeightedUndirected.randomized_terminal` | `n + C(n,2) ≤ n²`, zero error | reconstruction |
| s–t | Quantum | `O(n²)` | not formalized; for integral capacities see [below](#the-six-weighted-quantum-cells) | | |
| All-pairs | Deterministic | `O(n²)` | `Reconstruction.WeightedUndirected.deterministic_allPairs` | `n + C(n,2) ≤ n²` | reconstruction |
| All-pairs | Certificate | `O(n²)` | `Reconstruction.WeightedUndirected.allPairs_certificate` | `n + C(n,2) ≤ n²`, any competitor | reconstruction |
| All-pairs | Randomized | `O(n²)` | `Reconstruction.WeightedUndirected.randomized_allPairs` | `n + C(n,2) ≤ n²`, zero error | reconstruction |
| All-pairs | Quantum | `O(n²)` | not formalized; for integral capacities see [below](#the-six-weighted-quantum-cells) | | |

*Reconstruction* queries every singleton and every pair and recovers each
weight as `w(u,v) = (c({u}) + c({v}) − c({u,v}))/2`
(`reconstruct_solves`, in `Primitive/Learn.lean`). Grebinski–Kucherov
reconstruction does not apply here: it needs weights from a fixed finite set,
while determining an arbitrary real weighting takes `C(n,2)` linearly
independent cut values.
For integral weights,
`GHReduction.exists_weighted_gh_reduction` reduces all-pairs minimum cuts to an
s–t minimum-cut family, inspired by [KK26] Thm. 1.4 (whose proof relies on a
withdrawn size bound that the Lean reduction does not use). `GHReduction.Randomized.exists_randomized_gh_reduction`
does the same from a randomized family that returns the canonical
(inclusion-minimal) minimum s–t shore with probability at least 2/3 and has
size-regular cost (`SizeRegular n Q`), with a logarithmic number of repetitions
per call, and
`exists_randomized_unweighted_allPairs` specializes it to all-pairs minimum cuts
of unweighted graphs, with the family called on weighted instances. These are
conditional refinements, not bounds for this table.

For arbitrary nonnegative real weights,
`GlobalSTReduction.exists_global_from_st` turns any deterministic s–t
minimum-cut family of size-regular cost `Q` that returns *some* minimum shore
(not necessarily the canonical one) into a randomized global minimum cut with
`O(Q(n) log³ n + n log² n)` queries and failure at most `(n+2)^{-b}`, by
isolating cuts with threshold terminal sampling [LP20].
`GlobalSTReduction.exists_global_from_randomized_st` does the same from a
randomized family with success `≥ 2/3`, with `O((Q(n) + n) log⁴ n)` queries and
failure `2 (n+2)^{-b}`. Neither needs an integrality, capacity or precision
promise. This is also a conditional result; it does not change the weighted
randomized global cell, whose `O(n log² n)` bound is already lower.

## Directed, unweighted

| Problem | Model | Table bound | Lean theorem | Proved bound | Source |
| --- | --- | --- | --- | --- | --- |
| Global | Deterministic | `O(n²/log n)` | `Reconstruction.CompressedDirected.global_deterministic` | `(4 + 32768 ln 3) n²/ln(2n)` | [GK00] §4.1 |
| Global | Certificate | `O(n^{3/2})` | `DirectedCertificate.Completion.exists_unit_global_certificate` | `600 n^{3/2}`, any competitor | [P3] Thm. 3 |
| Global | Randomized | `O(n^{7/4} log²² n)` | `ImplicitLP.PathFollowing.directed_global_query_theorem` | `2³⁴⁰ n^{7/4} log₂²²(2n/ζ)`, failure `≤ ζ` | [P4] Thm. 1.2 |
| Global | Quantum | `O(n)` | `Quantum.DirectedReconstruction.physical_global_endpoint` | `50n`, probability one | [LSZ21] Thm. 28 |
| s–t | Deterministic | `O(n^{5/3} log² n)` | `DirectedUnitST.Endpoint.exists_unitST_query_program` | `2049 n^{5/3} (⌈log₂ n⌉+4)²` | [P4] Thm. 1.1 |
| s–t | Certificate | `O(n)` | `DirectedCertificate.Completion.exists_exact_terminal_certificate` (weighted) | `18n + 1`, any competitor | [P3] Thm. 4 |
| s–t | Randomized | `O(n^{3/2} log²¹ n)` | `ImplicitLP.PathFollowing.directed_terminal_query_theorem` | `2³¹⁰ n^{3/2} log₂²¹(2n/ζ)`, failure `≤ ζ` | [P4] Thm. 1.2 |
| s–t | Quantum | `O(n)` | `Quantum.DirectedReconstruction.physical_terminal_endpoint` | `50n`, probability one | [LSZ21] Thm. 28 |
| All-pairs | Deterministic | `O(n²/log n)` | `Reconstruction.CompressedDirected.allPairs_deterministic` | `(4 + 32768 ln 3) n²/ln(2n)` | [GK00] §4.1; LB [C48] |
| All-pairs | Certificate | `O(n²/log n)` | `Reconstruction.CompressedDirected.allPairs_certificate` | `(4 + 32768 ln 3) n²/ln(2n)`, unit competitor | [GK00] §4.1; LB [C48] |
| All-pairs | Randomized | `O(n²/log n)` | `Reconstruction.CompressedDirected.allPairs_randomized` | `(4 + 32768 ln 3) n²/ln(2n)`, zero error | [GK00] §4.1 |
| All-pairs | Quantum | `O(n)` | `Quantum.DirectedReconstruction.physical_allPairs_endpoint` | `50n`, probability one | [LSZ21] Thm. 28 |

Outgoing cuts determine a digraph only up to its symmetrization
`c(u,v) + c(v,u)` and its vertex imbalances, and these suffice for every
minimum cut. The `n²/log n` rows learn the symmetrized rows, whose entries lie
in `{0,1,2}`. Each row is learned with a separating family of size
`16384 n ln 3 / ln(2n)` (`StarContraction2022.Recovery.denseFamily_card_bound`).
This is the Grebinski–Kucherov reconstruction [GK00, §4.1]. As in their §2.1,
the size of the family is proved by a union bound, with anti-concentration
from Sperner's theorem. The quantum rows use the same
symmetrization with the linear-query reconstruction of [LSZ21]. They recover
the outgoing-cut function, not the individual arcs.

The new [C48] lower bounds for all-pairs deterministic and certificate complexity
are `Ω(n^{3/2}/log n)`, including public labeled degrees. See [below](#cut48-refinements).

## Directed, weighted

| Problem | Model | Table bound | Lean theorem | Proved bound | Source |
| --- | --- | --- | --- | --- | --- |
| Global | Deterministic | `O(n²)` | `Reconstruction.WeightedDirected.deterministic_global` | `n² + 2n` | reconstruction |
| Global | Certificate | `O(n^{3/2} log n)` | `Cut48.WeightedCertificate.exists_weighted_directed_global_certificate` (earlier: `DirectedCertificate.Completion.exists_weighted_global_witnessCertificate`) | `1500 n √n ⌈log₂(2n)⌉`, any competitor | [P3] Thm. 2 |
| Global | Randomized | `O(n²)` | `Reconstruction.WeightedDirected.randomized_global` | `n² + 2n`, zero error | reconstruction |
| Global | Quantum | `O(n²)` (arbitrary reals); integral ≤ W: `O(min(n log(W+1), n²))` | `Cut48.Precision.capacity_global_precision_upper` (integral only) | `min(n(24⌈log₂(2W+1)⌉+2), n²+2n)`, probability one | [C48] |
| s–t | Deterministic | `O(n²)` | `Reconstruction.WeightedDirected.deterministic_terminal` | `n² + 2n` | reconstruction |
| s–t | Certificate | `O(n)` | `DirectedCertificate.Completion.exists_exact_terminal_certificate` | `18n + 1`, any competitor | [P3] Thm. 4 |
| s–t | Randomized | `O(n²)` | `Reconstruction.WeightedDirected.randomized_terminal` | `n² + 2n`, zero error | reconstruction |
| s–t | Quantum | `O(n²)` (arbitrary reals); integral ≤ W: `O(min(n log(W+1), n²))` | `Cut48.Precision.capacity_terminal_precision_upper` (integral only) | `min(n(24⌈log₂(2W+1)⌉+2), n²+2n)`, probability one | [C48] |
| All-pairs | Deterministic | `O(n²)` | `Reconstruction.WeightedDirected.deterministic_allPairs` | `n² + 2n` | reconstruction; tight [C48] |
| All-pairs | Certificate | `O(n²)` | `Reconstruction.WeightedDirected.allPairs_certificate` | `n² + 2n`, any competitor | reconstruction; tight [C48] |
| All-pairs | Randomized | `O(n²)` | `Reconstruction.WeightedDirected.randomized_allPairs` | `n² + 2n`, zero error | reconstruction; tight [C48] |
| All-pairs | Quantum | `O(n²)` (arbitrary reals); integral ≤ W: `O(min(n log(W+1), n²))` | `Cut48.Precision.capacity_allPairs_precision_upper` (integral only) | `min(n(24⌈log₂(2W+1)⌉+2), n²+2n)`, probability one | [C48] |

Here reconstruction queries singletons, their complements, and pairs. This
recovers the symmetrized capacities and the imbalances.

## The six weighted quantum cells

The quantum model (`Quantum.Model`) specializes the `QAlg` model of
QuantumQueryComplexity. There, an oracle answer must lie in a finite set,
`CutAnswer n W = Fin (W n² + 1)` for capacities in `{0, …, W}`. An arbitrary
real-weighted cut oracle therefore cannot be stated, and the six weighted
quantum cells are outside the model. The table fills them by running a
classical algorithm.

With a public bound `W` on integral capacities, all six problems are proved by
linear-query reconstruction [LSZ21], with probability one:

| Graph class | Lean theorems | Proved bound |
| --- | --- | --- |
| Undirected, capacities in `{0,…,W}` | `Quantum.LinearReconstruction.exists_capacity_global`, `exists_capacity_terminal`, `exists_capacity_allPairs` | `6n ⌈log₂(W+1)⌉` native queries |
| Directed, arc capacities in `{0,…,W}` | `Quantum.DirectedReconstruction.exists_capacity_global`, `exists_capacity_terminal`, `exists_capacity_allPairs` | `n (24 ⌈log₂(2W+1)⌉ + 2)` native queries |

The [C48] precision-capped directed endpoints also take the minimum of this
bound and the quadratic `n²+2n` reconstruction budget, with exact global,
s–t or all-pairs readout. For all-pairs the matching bounded-error lower on
`2k` vertices is `min(k log₂(W+1), k²) ≤ 24 q` for `k,W ≥ 1`
(`Cut48.Precision.capacity_allPairs_balanced_precision_lower`);
the matching exact upper is at most 148 times this minimum. These lower
bounds do not transfer to a single pair or global minimum cut.

The directed construction simulates each symmetrized call with four native calls,
with capacities at most `2W`, and adds `2n` calls for the imbalances. At `W = 1`
its budget is `50n` (`directedBudget_unit`). These are refinements, not the
unrestricted cells: the program depends on `W`, and the bound grows with `log W`.

For global minimum cut with integral capacities at most `W`, a quantum algorithm does
better: `Quantum.WeightedGlobalMinCut.weightedGlobalMinCut_upper` gives `O(√n log⁵(n(W+1)))`
native queries [QGMC], and `Quantum.WeightedGlobalMinCut.Lower.weightedGlobalMinCut_batched_lower`
shows that this is tight up to logarithmic factors for `W` between about `(n log n)^{1/4}` and
`poly(n)`.

With matrix-vector queries, which answer a set `x` of vertices with the vector `A_G 1_x`,
randomized algorithms need `Ω(n / log n)` queries for the exact minimum cut value of a weighted
graph, even with capacities at most `76 n²`, a known list of at most `n/2` candidate shores and a
known graph `H` with at most `2n` edges and `0.99 c_H ≤ c_G ≤ c_H` on every shore
(`MatVecLowerBound.matVec_lower_bound`, [QGMC] Thm. 45). The proof reduces from randomized
disjointness, proved in the CommunicationComplexity library. Querying the `n` singletons
suffices (`MatVecLowerBound.exists_exact_solver`). The bound also holds for the expected number of
queries (`MatVecLowerBound.matVec_lower_bound_expected`, which implies the worst-case form), for every
algorithm with a finite worst-case budget, however large.

## Cut48 refinements

These are lower bounds or restricted-round refinements, rather than replacements
for the unrestricted upper bounds in the table. All names below are relative
to `CutQueryComplexity.Cut48`; see [C48] for the conditional building blocks
and precise caveats.

| Problem | Formalized bound and scope | Lean theorem(s) |
| --- | --- | --- |
| Directed simple fixed-source threshold, deterministic and certificate | Ω(n³ᐟ²/log n) for every n ≥ 16; even with public in/out degrees | `SingleSource.Serial.fixed_source_public_degree_decision_all_sizes`, `fixed_source_public_degree_certificate_all_sizes` |
| Directed simple fixed-source and all-pairs exact values, deterministic; all-pairs certificate | Ω(n³ᐟ²/log n) for every n ≥ 16, public labeled degrees | `SingleSource.Serial.single_source_public_degree_values_all_sizes`, `all_pairs_public_degree_values_all_sizes`, `all_pairs_public_degree_decision_all_sizes`, `all_pairs_public_degree_certificate_all_sizes` |
| Directed weighted all-pairs, deterministic and randomized | Information lower for entries in [0,W], one-way bipartite support with a+b vertices: deterministic q ≥ ab log(W+1)/log(abW+1); randomized numerator also includes log(1−ε). Quadratic for polynomially growing W | `Precision.deterministic_allPairs_log`, `Precision.randomized_allPairs_log` |
| Directed weighted all-pairs certificate | ≥ ab cut queries for public complete one-way bipartite support, weights in (1,2); finite-capacity count also proved | `Precision.openBox_center_certificate_count`, `bounded_center_certificate_log` |
| Undirected simple global/s–t, deterministic and bounded-error randomized one-batch | Ω(n²/log n) exactly computing either value or shore; every n ≥ 28, connected family with fixed public labeled degrees. Randomized exact constant: n² ≤ 27735 q ⌈log₂(n²+1)⌉ | `OneBatch.deterministic_padded_global_value_bound`, `deterministic_padded_st_value_bound`, `deterministic_padded_global_shore_bound`, `deterministic_padded_st_shore_bound`, and their `randomized_padded_*` analogues, `padded_randomized_bound_in_n` |
| Undirected simple one-batch upper | O(n²/log n), deterministic, all global and ordered pair values and shores | `OneBatch.exists_simple_one_batch_minimum_cut` |
| Undirected weighted global/s–t one-batch | Ω(n²) for n=16k+12, k≥1, error ≤1/3 and finite public-coin seed distribution (also deterministic), for value-only or shore-only, even with known support and degrees, integer weights ≤130n² | `OneBatch.Weighted.weighted_global_value_quadratic`, `weighted_st_value_quadratic`, `weighted_global_shore_quadratic`, `weighted_st_shore_quadratic`, `quadratic_in_vertex_count`, `alphabet_graph_weight_bound` |
| Undirected weighted one-batch upper | n+n² queries reconstruct any nonnegative real-weighted graph | `OneBatch.exists_weighted_one_batch_reconstruction` |
| Directed-to-undirected weighted s–t shore reduction | 2n+2q original queries if the undirected solver uses q, same vertex set | `TerminalSymmetrization.compile_solves` |

The single-source lower is not a single-pair lower. The directed unweighted
global Õ(n^(28/15)) and undirected simple terminal/all-pairs quantum Õ(n^(2/3))
algorithm candidates remain partial. The one-batch lower bounds do not apply
to adaptive queries.

## Sources

- [C48] Cut-query improvements: December 21 formalization, [proof map](CUT48_FORMALIZATION.md), including the precision and one-batch bounds.
- [AEG+22] S. Apers, Y. Efron, P. Gawrychowski, T. Lee, S. Mukhopadhyay, and
  D. Nanongkai. Cut query algorithms with star contraction. FOCS 2022;
  [arXiv:2201.05674](https://arxiv.org/abs/2201.05674).
- [DCS] T. Lee. Deterministic sparsifiers and exact minimum cuts from cut queries
  (earlier title: Deterministic cut sparsification across the full distortion range).
  Manuscript, not yet public; Theorem 2 of its current draft.
- [RAP] Randomized all-pairs minimum cut: an exact Gomory–Hu tree in O(n^{3/2}) cut queries.
  Research note, not yet public; Theorem 1. The plan is
  [`RANDOMIZED_GOMORY_HU_PLAN.md`](RANDOMIZED_GOMORY_HU_PLAN.md).
- [LS] A logarithmic saving for exact all-pairs minimum cut. Research note, not yet public.
  Lemma 2 (decoding an interblock graph) is `InterblockDecode.interblock_decode`, with an
  elementary bilinear anticoncentration bound in place of the quadratic Littlewood–Offord
  theorem and explicit colorings. Lemma 3 (counting the candidate graphs) is
  `InterblockDecode.encode_count`, and `InterblockDecode.graphFamily_spec` packages its
  restricted union as a candidate family for Lemma 2. Theorem 1 for one prescribed pair is
  `AllPairsSaving.singlePair_saving`, with the deterministic part `AllPairsSaving.pairTree_spec`.
  Theorem 1 for all pairs, a Gomory–Hu tree, is `AllPairsSaving.gomoryHu_saving`, with the
  deterministic part `AllPairsSaving.allPairsTree_correct`; Lemma 5 (the group calls) is
  `AllPairsSaving.groupSolve_correct`. The construction and its departures from the note are in
  [`RANDOMIZED_GOMORY_HU_PLAN.md`](RANDOMIZED_GOMORY_HU_PLAN.md) (M5).
- [GK00] V. Grebinski and G. Kucherov. Optimal reconstruction of graphs under
  the additive model. *Algorithmica* 28 (2000), 104–124;
  [doi:10.1007/s004530010033](https://doi.org/10.1007/s004530010033).
- [KK26] Y. Kenneth-Mordoch and R. Krauthgamer. Faster all-pairs minimum cut:
  bypassing exact max-flow. STOC 2026;
  [arXiv:2511.10036](https://arxiv.org/abs/2511.10036).
- [KM26] Y. Kenneth-Mordoch. Deterministic global minimum cut using
  Õ(n^{3/2}) cut queries;
  [arXiv:2610.23461](https://arxiv.org/abs/2610.23461).
- [LP20] J. Li and D. Panigrahi. Deterministic min-cut in poly-logarithmic
  max-flows. FOCS 2020;
  [arXiv:2111.02008](https://arxiv.org/abs/2111.02008).
- [LSZ21] T. Lee, M. Santha, and S. Zhang. Quantum algorithms for graph
  problems with cut queries. SODA 2021;
  [arXiv:2007.08285](https://arxiv.org/abs/2007.08285).
- [MN20] S. Mukhopadhyay and D. Nanongkai. Weighted min-cut: sequential,
  cut-query, and streaming algorithms. STOC 2020;
  [arXiv:1911.01651](https://arxiv.org/abs/1911.01651).
- [PRW24] O. Plevrakis, S. Ragavan, and S. M. Weinberg. On the cut-query
  complexity of approximating max-cut. ICALP 2024;
  [arXiv:2211.04506](https://arxiv.org/abs/2211.04506).
- [QGMC] T. Lee. Quantum cut query bounds for global minimum cut. In preparation.

Preprints in [`papers/`](../papers):

- [P1] T. Lee. *Finding and Certifying Weighted Minimum Cuts with Cut Queries*;
  [arXiv:2611.03107](https://arxiv.org/abs/2611.03107); [PDF](../papers/P1/finding-certifying-weighted-minimum-cuts.pdf).
- [P2] *Deterministic s–t and All-Pairs Minimum Cuts with Subquadratic Cut
  Queries*; [PDF](../papers/P2/deterministic-st-all-pairs-minimum-cuts.pdf).
- [P3] *Directed Cut Certificates through Fractional Forests and Shared Flows*;
  [PDF](../papers/P3/directed-cut-certificates.pdf).
- [P4] *Subquadratic Cut-Query Algorithms for Directed Minimum Cuts*;
  [PDF](../papers/P4/subquadratic-directed-minimum-cuts.pdf).
