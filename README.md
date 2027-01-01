# Cut query complexity in Lean

[![CI](https://github.com/troyjlee/cut-query-complexity/actions/workflows/ci.yml/badge.svg)](https://github.com/troyjlee/cut-query-complexity/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.23885653.svg)](https://doi.org/10.5281/zenodo.23885653)

A Lean library for deterministic, randomized, and quantum algorithms that access
a graph only through cut queries: the algorithm names a vertex set `S` and
learns the total weight of the edges leaving `S`. Every algorithm is an explicit
query program chosen before the hidden graph, and its query bound, error
probability, and output guarantee are proved for every input.

The [main results](#main-results) track the best known cut-query bounds for
global, s–t, and all-pairs minimum cut, for undirected or directed and
unweighted or weighted graphs, in the deterministic, certificate, randomized,
and quantum models. 42 of these 48 unrestricted-class upper bounds are proved
in Lean; the six weighted quantum cells also have finite-integer-capacity versions.

The library builds on [QuantumQueryComplexity](https://github.com/troyjlee/quantum-query-complexity)
for the quantum query model, on
[CommunicationComplexity](https://github.com/troyjlee/communication-complexity) for the
randomized communication complexity of disjointness, and on Mathlib.

## Main results

`n` is the number of vertices and `L(n)` a base-two logarithm of `n` (each
statement fixes the exact form). Weighted graphs have arbitrary nonnegative
real weights unless a row says otherwise. Names are relative to the
`CutQueryComplexity` namespace.

### Minimum cuts in four models

The table gives the best known cut-query bounds for global, s–t, and all-pairs
minimum cut. ✓ marks proved upper bounds (42 of 48 for the unrestricted classes),
and the key after a bound names the source of the argument. Qualified integer-capacity
bounds (W ≥ 1) are separately checked; LB denotes a proved lower bound.
[docs/COVERAGE.md](docs/COVERAGE.md) gives each cell's theorem, its exact bound,
and the theorem number in the source. Upper bounds are `O(·)`; LB is `Ω(·)`.
The [1-batch] links denote separate tight bounds for a fixed batch of classical queries.

| | Deterministic | Certificate | Randomized | Quantum |
| --- | --- | --- | --- | --- |
| **Undirected, unweighted** | | | | |
| Global | n⁴ᐟ³ log² n ✓ [DCS]; [Θ(n²/log n) 1-batch][1-batch] | n log² n ✓ [\[P1\]][P1] | n ✓ [\[AEG+22\]][AEG+22]; [Θ(n²/log n) 1-batch][1-batch] | √n log⁵ n ✓ [\[AEG+22\]][AEG+22] |
| s–t | n³ᐟ² √log n ✓ [DCS]; [Θ(n²/log n) 1-batch][1-batch] | n ✓ [\[P1\]][P1] | n³ᐟ²/log n ✓ [LS]; [Θ(n²/log n) 1-batch][1-batch] | n ✓ [\[LSZ21\]][LSZ21] |
| All-pairs | n³ᐟ² √log n ✓ [DCS]; [Θ(n²/log n) 1-batch][1-batch] | n ✓ | n³ᐟ²/log¹ᐟ⁵ n ✓ [LS]; [Θ(n²/log n) 1-batch][1-batch] | n ✓ [\[LSZ21\]][LSZ21] |
| **Undirected, weighted** | | | | |
| Global | n³ᐟ² log³ n (log log n)² ✓ [\[P1\]][P1]; [Θ(n²) 1-batch][1-batch] | n log² n ✓ [\[P1\]][P1] | n log² n ✓ [\[MN20\]][MN20], [\[PRW24\]][PRW24]; [Θ(n²) 1-batch][1-batch] | n log² n [\[MN20\]][MN20], [\[PRW24\]][PRW24]; integral weights ≤ W: √n log⁵(nW) ✓ [\[QGMC\]][QGMC] |
| s–t | n² ✓; [Θ(n²) 1-batch][1-batch] | n ✓ [\[P1\]][P1] | n² ✓; [Θ(n²) 1-batch][1-batch] | n² |
| All-pairs | n² ✓; [Θ(n²) 1-batch][1-batch] | n² ✓ | n² ✓; [Θ(n²) 1-batch][1-batch] | n² |
| **Directed, unweighted** | | | | |
| Global | n²/log n ✓ [\[GK00\]][GK00] | n³ᐟ² ✓ [\[P3\]][P3] | n⁷ᐟ⁴ log²² n ✓ [\[P4\]][P4] | n ✓ [\[LSZ21\]][LSZ21] |
| s–t | n⁵ᐟ³ log² n ✓ [\[P4\]][P4] | n ✓ [\[P3\]][P3] | n³ᐟ² log²¹ n ✓ [\[P4\]][P4] | n ✓ [\[LSZ21\]][LSZ21] |
| All-pairs | n²/log n ✓ [\[GK00\]][GK00]; LB n³ᐟ²/log n ✓ [C48] | n²/log n ✓ [\[GK00\]][GK00]; LB n³ᐟ²/log n ✓ [C48] | n²/log n ✓ [\[GK00\]][GK00] | n ✓ [\[LSZ21\]][LSZ21] |
| **Directed, weighted** | | | | |
| Global | n² ✓ | n³ᐟ² log n ✓ [\[P3\]][P3] | n² ✓ | n²; integral ≤ W: min(n log(W+1), n²) ✓ [C48] |
| s–t | n² ✓ | n ✓ [\[P3\]][P3] | n² ✓ | n²; integral ≤ W: min(n log(W+1), n²) ✓ [C48] |
| All-pairs | n² ✓ (tight [C48]) | n² ✓ (tight [C48]) | n² ✓ (tight [C48]) | n²; integral ≤ W: min(n log(W+1), n²) ✓ [C48] |

Cells without a key use arguments given in the library itself. The `n²` cells
learn the graph from the cut values of all singletons and pairs, and the
unweighted all-pairs certificate queries three sets per vertex. In two cells
the Lean bound is stronger than the source's. The unweighted all-pairs
certificate is linear, where [\[GK00\]][GK00] reconstruction gives `n²/log n`. The weighted
randomized global cut combines the method of [\[MN20\]][MN20] with the sparsifier of
[\[PRW24\]][PRW24].

Every output is an exact value with a minimizing shore, and all-pairs covers
every pair, ordered for digraphs. The s–t task does not require an explicit
maximum flow. In particular, the deterministic unweighted s–t bound follows
by selecting one answer of the all-pairs algorithm without further queries.
The additional explicit integral maximum-flow result uses `O(n^{3/2} log n)`
queries; see [DCS] Theorem 2(c) and Remark 35 below.
A certificate is a set of queries, chosen with
knowledge of the graph, whose answers force the same output on every competing
graph that agrees with them. Which competitors count is part of the definition,
and other choices are possible. In the Certificate column the competitors come
from the input's own class, so for an unweighted input they are also unweighted
(0/1 capacities). Allowing competitors with arbitrary weights would be a
stronger requirement, and could only raise the bound. Four of the six unweighted
cells meet the stronger requirement anyway, because their Lean certificates rule
out competitors with arbitrary nonnegative weights. The two unweighted all-pairs
certificates rule out only unweighted competitors.
[docs/COVERAGE.md](docs/COVERAGE.md) gives the competitor class of each cell.
The unrestricted arbitrary-real weighted quantum cells come from running a classical
algorithm. The library's quantum model has finitely many answers per query, so
these unrestricted cells are not stated in Lean. For integral weights at most `W`,
all six are proved with `O(n log(W+1))` queries. [C48] caps the three directed
budgets at `O(n²)` and proves the matching bounded-error all-pairs lower bound
on `2k` vertices: `Θ(min(k log(W+1), k²))` for `W ≥ 1`. The same capped
upper applies to global and s–t by free readout; no matching lower for these
two tasks is claimed. For global minimum cut with integral weights at most `W`,
[\[QGMC\]][QGMC] gives `O(√n log⁵(n(W+1)))` queries, tight up to logarithmic factors for `W`
between about `(n log n)^{1/4}` and `poly(n)` (see [Undirected graphs](#undirected-graphs)).

### One-batch classical bounds and new lower bounds

The main table counts unrestricted queries. In the one-batch model the entire
query list is chosen before any answer (possibly by public coins). The new
checked [C48] bounds are for exact value-only or minimizing-shore-only output;
they also apply when both are requested.

| Undirected problem | Deterministic and bounded-error randomized one-batch |
| --- | --- |
| Simple global and s–t | Θ(n²/log n), for every n ≥ 28; lower even on connected graphs with fixed public labeled degrees |
| Weighted global and s–t | Θ(n²); lower on a 16k+12 vertex family with polynomial integer capacities, public support and labeled degrees; upper for arbitrary nonnegative reals |

The simple upper returns all-pairs answers and the weighted upper reconstructs
the whole graph, so it also suffices for all pairs. The lower bounds transfer to
all-pairs by selecting a fixed pair. They do not lower-bound adaptive algorithms.
See [C48] for all eight padded simple endpoints, the weighted endpoints and
their exact constants and promises.

For directed simple graphs the new [C48] fixed-source threshold predicate,
exact fixed-source values, and exact all-pairs values require
`Ω(n^{3/2}/log n)` deterministic queries even with public in- and out-degrees;
the same lower holds for fixed-source threshold and all-pairs value
certificates. These bounds hold for every n ≥ 16 and do not imply a
single-pair lower bound. For directed weighted all-pairs, the [C48] counting
lower bounds on a public one-way bipartite support are quadratic for polynomially
growing integer capacities, and the real-weight certificate lower is quadratic
even within the open box (1,2) on that support.

### Quantum graph learning

The simple-graph reconstruction bounds, formalized in
[`Quantum.GraphLearning`](CutQueryComplexity/Quantum/GraphLearning/README.md),
are tight: exact Θ(d log(en/d)) queries for maximum degree at most d, and
bounded-error Θ(√m) for at most m edges (m ≥ 1), in the native finite-answer
cut-query model. Each public parity mask costs six native queries. These are
graph learning results, not new minimum-cut bounds; the literal one-layer
XOR/cyclic-oracle formulation and weighted sparse-learning variants are not
formalized here.

### Reductions

[C48] also gives a deterministic directed-to-undirected exact s–t **shore**
reduction on the same vertex set: an undirected weighted solver with q cut
queries gives a directed weighted solver with at most 2n+2q original outgoing
cut queries (`Cut48.TerminalSymmetrization.compile_solves`). This is a
single-pair reduction, not an all-pairs-to-single-pair reduction.

These theorems assume an s–t minimum-cut algorithm and build a stronger one from
it. The s–t algorithm is a *family*: one public program for each vertex count
`k`, on the vertices `Fin k`, with query cost `Q(k)`. The reductions run it on
contracted graphs, where each of its cut queries costs one original query. The
cost must be size-regular at `n`, that is `n·Q(k) ≤ k·Q(n)` for `1 ≤ k ≤ n`, as
for `Q(k) = kᶜ` with `c ≥ 1`. Each reduction is randomized even when the family
is deterministic. `b` sets the failure probability, which is over the coins of
the reduction and of the family.

**Global minimum cut from s–t minimum cut** (`GlobalSTReduction`), by isolating
cuts on randomly sampled terminal sets, after Li and Panigrahi [\[LP20\]][LP20]. Weights are
arbitrary nonnegative reals, and the family may return any minimum s–t shore.
Every output is a proper shore with its exact cut value, and it is a global
minimum cut except with the stated probability. No bound depends on the weights.

| s–t family | Lean name | Failure | Queries |
| --- | --- | --- | --- |
| Deterministic | `GlobalSTReduction.exists_global_from_st` | `(n+2)^{-b}` | `1 + 8(b+1)⌈log₂(n+2)⌉(⌈log₂ 2n⌉+1)((⌈log₂ n⌉+2) Q(n) + n)`, which is `O(Q(n) log³ n + n log² n)` for fixed `b` |
| Randomized, success `≥ 2/3` | `GlobalSTReduction.exists_global_from_randomized_st` | `2 (n+2)^{-b}` | the bound above with `Q(k)` replaced by `a (Q(k) + k)`, where `a = 1 + ⌈log₃(max(1, N) (n+2)^b)⌉` is the number of repetitions per call and `N` bounds the number of calls; `O((Q(n) + n) log⁴ n)` for fixed `b` |

**Gomory–Hu tree from s–t minimum cut** (`GHReduction`), inspired by Theorem
1.4 of [\[KK26\]][KK26]. That theorem's proof relies on a size bound from a
paper that has since been withdrawn. The Lean reduction is specific to graphs
and does not use that bound (see
[docs/ALL_PAIRS_FORMALIZATION.md](docs/ALL_PAIRS_FORMALIZATION.md)). Weights are integers
with total at most `M`. The family is called with the promise that every edge
weight is at most `M`, and it must return the canonical (inclusion-minimal)
minimum s–t shore. The output is a Gomory–Hu tree (`IsGomoryHuTree`), which
gives a minimum cut for every pair.

| s–t family | Lean name | Failure | Queries |
| --- | --- | --- | --- |
| Deterministic | `GHReduction.exists_weighted_gh_reduction` | `(n+2)^{-b}` | `O((n + Q(n)) L(n + M)^{22})` |
| Randomized, success `≥ 2/3` | `GHReduction.Randomized.exists_randomized_gh_reduction` | `2 (n+2)^{-b}` | `O((n + r (Q(n) + n)) L(n + M)^{22})`, where `r = 2⌈log₃((n+2)^b B₁)⌉ + 2` and `B₁` is this bound at `r = 1` |
| Randomized, success `≥ 2/3`; all-pairs minimum cuts of an unweighted graph | `GHReduction.Randomized.exists_randomized_unweighted_allPairs` | `2 (n+2)^{-b}` | the bound above with `M = n²` |

### Undirected graphs

The Source column names the paper whose argument the Lean proof follows, with
the theorem or section; — marks an argument given in the library itself.

| Result | Lean name | Bound | Source |
| --- | --- | --- | --- |
| `1 ± ε` cut sparsifier with `O(s n log n / ε²)` edges, failure `≤ (2n+2)^{-s}` | `WeightedGraph.sparsify_whp` | `O(s n log² n (1 + 1/ε²))` queries | [\[PRW24\]][PRW24] Thm. 4.13 |
| Randomized weighted global minimum cut, failure `≤ 2 (2n+2)^{-s}` | `WeightedMinCut.weightedMinCut_whp` | sparsifier budget plus `72 n (⌈log₂ n⌉ + 1)` per round | [\[MN20\]][MN20] Thm. 1.2 |
| Randomized weighted global minimum cut, failure `≤ 1/3` | `WeightedMinCut.Endpoint.weighted_global` | `10⁹ n log(2n)²` queries | [\[MN20\]][MN20] Thm. 1.2 |
| Randomized minimum cut of a simple graph, success `≥ 2/3` | `StarContraction2022.Randomized.exists_uniform_linear_program` | `O(n)` queries | [\[AEG+22\]][AEG+22] Thm. 1.1 |
| Quantum minimum cut of a simple graph, success `≥ 2/3` | `StarContraction2022.Quantum.Global.public_log_five_endpoint` | `O(√n L(n)⁵)` queries | [\[AEG+22\]][AEG+22] Thm. 1.3 |
| Quantum exact weighted global minimum cut given an explicit graph `H` with `0.97 c_G ≤ c_H ≤ 1.03 c_G` on every shore (integral capacities at most `W`): a minimum shore and its exact value, success `≥ 9/10`. The approximation step is the next row; their composition is the row after | `Quantum.WeightedGlobalMinCut.exactFromApprox_upper` | `O(√n L³)` native queries, `L = 1 + ⌈log₂(2n(W+1))⌉` | [\[QGMC\]][QGMC] Thm. 27; plan [`docs/QUANTUM_WEIGHTED_GLOBAL_MINCUT_PLAN.md`](docs/QUANTUM_WEIGHTED_GLOBAL_MINCUT_PLAN.md) |
| Quantum approximation of every cut of a weighted graph (integral capacities at most `W`): one capacity graph `H` with `0.97 c_G ≤ c_H ≤ 1.03 c_G` on every shore, success `≥ 99/100` | `Quantum.WeightedGlobalMinCut.approxCuts_upper` | `O(√n L⁵)` native queries | [\[QGMC\]][QGMC] Thm. 16; plan [`docs/QUANTUM_WEIGHTED_GLOBAL_MINCUT_PLAN.md`](docs/QUANTUM_WEIGHTED_GLOBAL_MINCUT_PLAN.md) |
| Quantum weighted global minimum cut (integral capacities at most `W`): a minimum shore and its exact value, success `≥ 2/3` (in fact `≥ 89/100`); one algorithm runs the approximation, then the exact search selected by its output, without intermediate measurement (`Quantum.seqAlg_prob`) | `Quantum.WeightedGlobalMinCut.weightedGlobalMinCut_upper` | `O(√n L⁵)` native queries (`weightedGlobalMinCut_explicit`: `(2⁸⁴ + 8192·83329 + 1) √n L⁵`) | [\[QGMC\]][QGMC] Thm. 1; plan [`docs/QUANTUM_WEIGHTED_GLOBAL_MINCUT_PLAN.md`](docs/QUANTUM_WEIGHTED_GLOBAL_MINCUT_PLAN.md) |
| Quantum **lower bound** for weighted global minimum cut at capacity `13n`, on complete graphs with edge weights in `[8n, 13n]`: any native algorithm returning a minimum shore and its exact value with error `≤ 1/3` (also the decision version: all degrees `d`, or one vertex of degree `d - 2`) | `Quantum.WeightedGlobalMinCut.Lower.weightedGlobalMinCut_lower_linear`, `linearWeight_lower`, `weightedGlobalMinCut_complexity_lower` | `Ω(√(n / log n))` native queries (`n ≤ C T² log(2n)`) | [\[QGMC\]][QGMC] Thm. 2 at `M = n`, sequential queries; plan [`docs/QUANTUM_WEIGHTED_GLOBAL_MINCUT_LOWER_PLAN.md`](docs/QUANTUM_WEIGHTED_GLOBAL_MINCUT_LOWER_PLAN.md) |
| Quantum **lower bound** for weighted global minimum cut at capacity `13M`, for all `c₀ log n ≤ M ≤ n`: any native algorithm making `T` queries in `R` batches that returns the exact value, a minimum shore, or both with error `≤ 1/3` (also the decision version) | `Quantum.WeightedGlobalMinCut.Lower.weightedGlobalMinCut_batched_lower`, `sequentialTarget`, `batched_value_lower`, `batched_shore_lower`, `batched_good_lower`, `weightedGlobalMinCut_tradeoff_complexity`, `weightedGlobalMinCut_complexity_quarter`, `weightedGlobalMinCut_complexity_sqrt` | `n ≤ C R T λ (1 + T λ / M²)`, `λ = log 2n`, for universal `C, c₀ > 0` and `n₀` and every `n ≥ n₀`; sequentially `Ω(min(√(n/λ), (nM²/λ²)^{1/3}))`, so `Ω(√(n/λ))` at `M = ⌈(nλ)^{1/4}⌉` | [\[QGMC\]][QGMC] Thm. 2; plan [`docs/QUANTUM_WEIGHTED_GLOBAL_MINCUT_LOWER_PLAN.md`](docs/QUANTUM_WEIGHTED_GLOBAL_MINCUT_LOWER_PLAN.md) |
| Quantum **lower bound** for global minimum cut of connected simple graphs: any native algorithm finding the exact value, or a minimum shore, with error `≤ 1/3` (also on all simple graphs, and for shore and value together) | `Quantum.SimpleGlobalMinCut.Lower.simpleGlobalMinCut_lower`, `simpleGlobalMinCut_lower_allGraphs`, `simpleGood_lower`, `simpleGlobalMinCut_complexity_lower` | `Ω((N / log N)^{1/3})` native queries (`N ≤ C T³ log(2N)`) | [\[QGMC\]][QGMC] Thm. 3, sequential queries; plan [`docs/QUANTUM_SIMPLE_GLOBAL_MINCUT_LOWER_PLAN.md`](docs/QUANTUM_SIMPLE_GLOBAL_MINCUT_LOWER_PLAN.md) |
| Quantum **lower bound** for global minimum cut of connected simple graphs: any native algorithm making `T` queries in `R` batches of fixed positive widths that finds the exact value, a minimum shore, or both, with error `≤ 1/3` on every connected simple graph | `Quantum.SimpleGlobalMinCut.Lower.simpleGlobalMinCut_batched_lower`, `simpleGood_batched_lower` | `N ≤ C R T² log(2N)`, for universal `C > 0` and `N₀` and every `N ≥ N₀` | [\[QGMC\]][QGMC] Thm. 3; plan [`docs/QUANTUM_SIMPLE_GLOBAL_MINCUT_LOWER_PLAN.md`](docs/QUANTUM_SIMPLE_GLOBAL_MINCUT_LOWER_PLAN.md) |
| Randomized **lower bound** for weighted global minimum cut with matrix-vector queries (the set `x` is answered by `A_G 1_x`): for every `n ≥ n₀`, a family of connected graphs on `n` vertices with capacities at most `76 n²`, a list of at most `n/2` two-vertex shores containing a shore of every minimum cut, and one graph `H` with at most `2n` edges and `99 c_H ≤ 100 c_G ≤ 100 c_H`; any randomized algorithm returning the minimum cut value with error `≤ 1/3` on the family | `MatVecLowerBound.matVec_lower_bound` (statement `MatVecLowerBound.Target`); `matVec_lower_bound_expected` (statement `TargetExpected`, which implies `Target`); `exists_exact_solver`: `n` queries suffice | some run of positive probability makes `≥ κ n / log n` queries, for a universal `κ > 0`; also the expected number of queries is `≥ κ' n / log n` | [\[QGMC\]][QGMC] Thm. 45, by reduction from randomized disjointness (proved in CommunicationComplexity); plan [`docs/RANDOMIZED_MATVEC_MINCUT_LOWER_PLAN.md`](docs/RANDOMIZED_MATVEC_MINCUT_LOWER_PLAN.md) |
| Quantum **lower bound** for **one-sided certification** and for **zero-error** global minimum cut of simple graphs. Fixed budget: a native algorithm that reports the higher value `d` with probability `≥ 1/2` on the regular graphs of an explicit family, and with probability zero on every odd set of switches, both averaged over the random blocks. Expected cost: an algorithm that never errs on connected simple graphs (exact value, a minimum shore, or both), with the expectation over the algorithm and the **regular** inputs alone | `Quantum.SimpleGlobalMinCut.Lower.ZeroError.certifiesHigh_lower`, `certifiesHigh_lower_add` (additive answer register), `zeroErrorValue_expected_lower`, `zeroErrorShore_expected_lower`, `zeroErrorGood_expected_lower`, `zeroErrorValue_allGraphs`, `zeroErrorShore_allGraphs` | `N ≤ C T² log(2N)` native queries, so `Ω(√(N / log N))` in expectation, for universal `C > 0` and `N₀` and every `N ≥ N₀`. The expected forms are for stopping algorithms each of whose cutoffs is realized by a fixed-budget algorithm (`PrefixLaw`), which include measured computations with persistent finite quantum memory and adaptive programs | manuscript in preparation, Thm. 142 (constant completeness, all switch sets); plan `docs/QUANTUM_SIMPLE_GLOBAL_MINCUT_ZERO_ERROR_PLAN.md` |
| Deterministic weighted global minimum cut | `DetMinCut.deterministic_mincut_log5` | `O(n^{3/2} L(n)⁵)` queries | [\[P1\]][P1] Thm. 4 |
| Deterministic weighted global minimum cut with the Räcke–Shah hierarchy | `DetMinCut.deterministic_mincut_log3loglog2` | `O(n^{3/2} L(n)³ L(L(n))²)`, i.e. `O(n^{3/2} log³ n (log log n)²)` queries | [\[P1\]][P1] Thm. 4 |
| The same bound by the two-stage composition: connectivity test, Theorem 5 at `α = ⌊√n⌋`, conversion of the learned tree on the safe quotient, skeleton search, pull-back | `TreeCutSparsifier.deterministic_mincut_two_stage` | `O(n^{3/2} L(n)³ L(L(n))²)` queries | [\[P1\]][P1] Thm. 4 |
| Deterministic reporting of all global minimum cuts: the exact value and the complete family of minimum-cut shores (both `S` and `Sᶜ`), including graphs with zero minimum cut | `AllMinCuts.deterministic_all_mincuts_log3loglog2` | `O(n^{3/2} L(n)³ L(L(n))²)` queries | [\[P1\]][P1] Thm. 4 |
| Randomized reporting of all global minimum cuts (randomized cut sparsifier, then the deterministic tree cover and all-minima two-respecting search), failure `≤ (2n+2)^{-s}`; with a positive minimum cut the family has at most `8(n + n²)` shores (`AllMinCuts.card_le_of_isMinCut`) | `AllMinCuts.randomized_all_mincuts` | `2·10⁸ (s+8) n ln²(2n)` queries | [\[PRW24\]][PRW24], [\[P1\]][P1] §12.5 |
| Offline canonical tree cut sparsifier (Räcke–Shah): a hierarchy with distortion `268 L(n) L(L(n)) = O(log n log log n)`, at most `2n+1` nodes and height `2L(n)`, for every nonnegative real weighted graph | `Hierarchy.RackeShah.rackeShah_hierarchyBound` | offline existence, no queries | [\[P1\]][P1] Lemma 28 |
| Canonicalization of an explicit tree cut sparsifier with arbitrary terminal locations: singleton leaves, no unary nodes, `≤ 2n − 1` nodes, same approximation factor | `TreeCutSparsifier.exists_canonicalization` | `2n − 2` queries | [\[P1\]][P1] §4 |
| Weak skeleton from an arbitrary explicit `B`-tree cut sparsifier | `TreeCutSparsifier.exists_conversion` | `O(n B L(n)⁵)` queries | [\[P1\]][P1] Thm. 6 |
| Weak skeleton from an arbitrary explicit `B`-tree cut sparsifier, with the Räcke–Shah hierarchy | `TreeCutSparsifier.exists_conversion_log3loglog2` | `O(n B L(n)³ L(L(n))²)` queries | [\[P1\]][P1] Thm. 6 |
| Learning an explicit `α`-tree cut sparsifier of a safe quotient with the Räcke–Shah quality (Theorem 5), for `C log(2n)² log(6 log 2n)² ≤ α ≤ √n` | `TreeCutSparsifier.theorem5LL` | `O((n²/α) log(2n)³ log(6 log 2n)²)` queries | [\[P1\]][P1] Thm. 7 |
| Deterministic maximal spanning forest of the positive support, and connectivity test | `SupportForest.exists_support_forest`, `SupportForest.exists_connectivity_test` | `3n + 4n ⌈log₂ n⌉ ≤ 7 n L(n)` queries | [\[P1\]][P1] Lemma 9 |
| Deterministic spectral sparsifier at every distortion: for `2 ≤ α ≤ n`, an explicit graph with at most `36(n−1)` edges and `L_G ⪯ L_H ⪯ α L_G`, for every nonnegative real weighted graph | `DeterministicSparsifier.deterministic_sparsifier` | `O_ε(n²/α)` queries for `α ≤ n^{1−ε}`, and `(n²/α) exp(O((L² log₂ L)^{1/3}))`, `L = ⌈log₂ 2n⌉`, on the whole range | [DCS] Thm. 1 |
| Batson–Spielman–Srivastava compression of an explicit graph: a reweighted subgraph with at most `d(m−1)` edges within `((√d+1)/(√d−1))²` in the Loewner order (offline) | `DeterministicSparsifier.explicit_bss`, from the vendored `Discretization.bss_of_sum_eq_one` | no queries | [DCS] Prop. 4, [BSS12] |
| Deterministic reporting of all global minimum cuts of a simple graph, through the sparsifier: the first pass from Theorem 1 at `α = n^{2/3}` (the reduction holds for any family with Theorem 1's statement) | `DeterministicSparsifier.GlobalVia.all_mincuts_four_thirds_via_sparsifier`, `GlobalVia.all_mincuts_of_sparsifier` | `O(n^{4/3} log² n)` queries | [DCS] Thm. 2(a) |
| Deterministic minimum s-t cut of a simple graph with an integral maximum flow, in `O(n^{3/2} log n)` queries: the target value from the Gomory–Hu tree, or found directly by midpoint phases (Remark 35) | `UnitSTMinCut.deterministic_st_three_halves`, `UnitSTMinCut.deterministic_st_three_halves_direct` | `C n^{3/2} ⌈log₂ 2n⌉` queries (`C = 2^25` for the direct program) | [DCS] Thm. 2(c), Rem. 35 |
| Deterministic minimum cut of a simple graph | `UnitGlobalMinCut.deterministic_mincut_four_thirds` (one shore of the family below) | `2·10⁶ n^{4/3} ⌈log₂ 2n⌉² = O(n^{4/3} log² n)` queries | [DCS] Thm. 2 |
| Deterministic reporting of all global minimum cuts of a simple graph: the exact value and the complete family of minimum-cut shores, including graphs with zero minimum cut | `UnitGlobalMinCut.deterministic_all_mincuts_four_thirds` | `2·10⁶ n^{4/3} ⌈log₂ 2n⌉²` queries | [DCS] Thm. 2 |
| Deterministic minimum cut of a simple graph, by bounded max-flows | `BoundedFlowMinCut.program_correct` | `n + (83 + 48·3⁸) n (⌊√n⌋+1) (⌈log₂(2n+2)⌉+1)² + 1 = O(n^{3/2} log² n)` queries | [\[KM26\]][KM26] Thm. 1.1 |
| Deterministic minimum s-t cut of a simple graph, with a maximum flow | `CanonicalST.exists_terminal_sqrt_program` | `⌈2²³ n^{3/2} ⌈log₂ 2n⌉³⌉` queries | [\[P2\]][P2] Thm. 1 |
| Minimum-cut certificates | `Certificate.exists_minCut_certificate` | `O(n log² n)` cut values | [\[P1\]][P1] Thm. 1 |
| Minimum s-t cut certificates | `Certificate.TreePattern.exists_terminal_tree_certificate` | `4n` cut values | [\[P1\]][P1] Lemma 2 |
| All-pairs minimum-cut certificates of a simple graph against simple competitors | `Certificate.UnitAllPairs.exists_unit_allPairs_certificate` | `3n` cut values | — |
| Deterministic minimum 2-respecting cut of a given spanning tree | `TwoRespecting.twoRespecting_queryBound` | `72 n (⌈log₂ n⌉ + 1)` queries | [\[P1\]][P1] Thm. 19 |
| Randomized all-pairs minimum cuts of a simple graph, failure `≤ (6n+2)^{-σ}` | `AllPairs.allPairsProgram_spec` | `600000 (σ+8) n^{3/2} (⌈log₂ n⌉+4)²` queries | [\[KK26\]][KK26] Thm. 1.2 |
| Randomized Gomory–Hu tree of a simple graph on its original vertices, failure `≤ (6n+2)^{-σ}`; every pair's minimum shore and value from any least-weight edge of its tree path | `RandomizedAllPairs.randomized_gomoryHu_three_halves` (answer table: `randomized_allPairs_three_halves`) | `2¹⁰⁰ (σ+1) n^{3/2}` queries | [RAP] Thm. 1; plan [`docs/RANDOMIZED_GOMORY_HU_PLAN.md`](docs/RANDOMIZED_GOMORY_HU_PLAN.md) |
| Deterministic recovery of the interblock graph of a simple graph, given a block map and a family of `e^β` candidate 0/1 graphs without in-block edges: the output is `none` or the true interblock graph, and the latter whenever it is a candidate; edges inside blocks are arbitrary | `InterblockDecode.interblock_decode` | `2¹⁴ (n^{5/4} + β / log 2n)` queries | [LS] Lemma 2 (see [COVERAGE](docs/COVERAGE.md)) |
| Randomized minimum s-t cut of a simple graph for one prescribed pair, failure `≤ n^{-σ}`: a minimum shore (its value is one more query); the deterministic part returns a minimum s-t shore from any `H` with `(1 ± 1/(log² 2n + 4))` cut bounds | `AllPairsSaving.singlePair_saving` (deterministic part: `AllPairsSaving.pairTree_spec`, `2²⁵ n^{3/2} / log 2n` queries) | `2⁶⁰ (σ+1) n^{3/2} / log 2n` queries | [LS] Thm. 1 (see [COVERAGE](docs/COVERAGE.md)) |
| Randomized Gomory–Hu tree of a simple graph on its original vertices, failure `≤ n^{-σ}`; every pair's minimum shore and value from any least-weight edge of its tree path; the deterministic part builds it from any `H` with `(1 ± 1/(log² 2n + 4))` cut bounds | `AllPairsSaving.gomoryHu_saving` (deterministic part: `AllPairsSaving.allPairsTree_correct`, `2³⁵ n^{3/2} / log^{1/5} 2n` queries) | `2⁶⁰ (σ+1) n^{3/2} / log^{1/5} 2n` queries | [LS] Thm. 1 (see [COVERAGE](docs/COVERAGE.md)) |
| Deterministic Gomory–Hu tree of a simple graph on its original vertices; every pair's minimum shore and value from any least-weight edge of its tree path | `UnitAllPairsMinCut.deterministic_gomoryHu_three_halves` (answer table: `deterministic_allPairs_three_halves`) | `C n^{3/2} √⌈log₂ 2n⌉ = O(n^{3/2} √log n)` queries | [DCS] Thm. 2 |
| Deterministic all-pairs minimum cuts of a simple graph, by expander pruning | `DeterministicAPMCExpansion.Pruning.deterministic_allPairs` | `O(n^{5/3} L(n)⁵)`, hence `o(n²)`, queries | [\[P2\]][P2] Thm. 2 |
| Deterministic approximation of weighted Max-Cut for fixed `1/2 < c ≤ 1` and `0 < ρ < 1`. Even on regular graphs with degree `n − 1`, rational pair weights in `(0,2)` and a cut carrying at least `ρ` of the total weight | `MaxCutLowerBound.deterministic_maxCut_quadratic`, `deterministicComplexity_maxCut_quadratic`, `maxCut_51_99_quadratic` | `Ω_{c,ρ}(n²)` cut queries on some promised graph | [Quadratic Max-Cut and rigidity](docs/QUADRATIC_MAXCUT.md) |
| Deterministic Max-Cut with arbitrary real linear queries for fixed `c > 1/2` | `MaxCutLowerBound.linear_maxCut_quadratic`, `linear_maxCut_promised_quadratic` | `Ω_c(n²)` queries on the unit graph for algorithms correct on all nonnegative real weights. Under the regularity and large-cut promise with real weights, `Ω_{c,ρ}(n²)` on some promised graph | [Linear certificates and one-sided rank](docs/QUADRATIC_MAXCUT.md) |
| Deterministic estimation of the Max-Cut value for fixed `c > 1/2`: a number `ν` with `c · MaxCut ≤ ν ≤ MaxCut` on all nonnegative real weights | `MaxCutLowerBound.linear_maxCutValue_quadratic`, `cut_maxCutValue_quadratic`, `linear_maxCutValue_explicit`, `cut_maxCutValue_explicit` | `Ω_c(n²)` real linear queries, in particular cut queries, on the unit graph; at least `m (1 − n²/(4cm))³ / 75` for `n > 2c/(2c − 1)`, `m = n(n − 1)/2` | [Linear certificates and one-sided rank](docs/QUADRATIC_MAXCUT.md) |

### Directed graphs

Directed cut queries return the weight of the arcs leaving `S`.

| Result | Lean name | Bound | Source |
| --- | --- | --- | --- |
| Deterministic minimum s-t cut of a simple digraph | `DirectedUnitST.Endpoint.exists_unitST_query_program` | `2049 n^{5/3} L(n)²` queries | [\[P4\]][P4] Thm. 1.1 |
| Randomized minimum s-t cut of a simple digraph, success `≥ 1 − ζ` | `ImplicitLP.PathFollowing.directed_terminal_query_theorem` | `2³¹⁰ n^{3/2} log₂(2n/ζ)²¹` queries | [\[P4\]][P4] Thm. 1.2 |
| Randomized global minimum cut of a simple digraph, success `≥ 1 − ζ` | `ImplicitLP.PathFollowing.directed_global_query_theorem` | `2³⁴⁰ n^{7/4} log₂(2n/ζ)²²` queries | [\[P4\]][P4] Thm. 1.2 |
| Global minimum-cut certificates for weighted digraphs | `Cut48.WeightedCertificate.exists_weighted_directed_global_certificate` | `1500 n√n ⌈log₂ 2n⌉ = O(n^{3/2} log n)` cut values | [\[P3\]][P3] Thm. 2 |
| Global minimum-cut certificates for unit-capacity digraphs | `DirectedCertificate.Completion.exists_unit_global_certificate` | `600 n^{3/2}` cut values | [\[P3\]][P3] Thm. 3 |
| Minimum s-t cut certificates for weighted digraphs | `DirectedCertificate.Completion.exists_exact_terminal_certificate` | `18n + 1` cut values | [\[P3\]][P3] Thm. 4 |

### Exact reconstruction

| Result | Lean name | Bound | Source |
| --- | --- | --- | --- |
| Quantum global, terminal, and all-pairs minimum cuts of a graph with integral capacities at most `W`, probability one | `Quantum.LinearReconstruction.exists_capacity_global` and its terminal and all-pairs versions | `6n⌈log₂(W+1)⌉` native queries; `6n` for unit capacities | [\[LSZ21\]][LSZ21] Thm. 28 |
| Quantum global, terminal, and all-pairs minimum cuts of a digraph with integral arc capacities at most `W`, probability one | `Quantum.DirectedReconstruction.exists_capacity_global` and its terminal and all-pairs versions | `n(24⌈log₂(2W+1)⌉ + 2)` native queries; `50n` for unit capacities | [\[LSZ21\]][LSZ21] Thm. 28 |
| Deterministic global and all-pairs minimum cuts of a unit-capacity digraph, following Grebinski–Kucherov | `Reconstruction.CompressedDirected.global_deterministic`, `allPairs_deterministic` | `(4 + 32768 ln 3) n²/ln(2n)` queries | [\[GK00\]][GK00] §4.1 |
| Deterministic terminal and all-pairs minimum cuts of a weighted graph, and an all-pairs certificate | `Reconstruction.WeightedUndirected.deterministic_terminal`, `deterministic_allPairs`, `allPairs_certificate` | `n + C(n,2)` queries | — |
| Deterministic global, terminal, and all-pairs minimum cuts of a weighted digraph, and an all-pairs certificate | `Reconstruction.WeightedDirected.deterministic_global` and its terminal, all-pairs, and certificate versions | `n² + 2n` queries | — |

[docs/COVERAGE.md](docs/COVERAGE.md) gives the source of each minimum-cut
result and the exact form of its bound, and the [notes](docs/README.md) record
the repairs to the randomized all-pairs proof and the design of the weighted
sparsifier. The checks files restate many more intermediate endpoints.

### References

- \[P1\] T. Lee. Finding and certifying weighted minimum cuts with cut
  queries; [arXiv:2611.03107](https://arxiv.org/abs/2611.03107).
- \[P2\]–\[P4\]: the [papers](#papers) in [`papers/`](papers).
- \[AEG+22\] S. Apers, Y. Efron, P. Gawrychowski, T. Lee, S. Mukhopadhyay, and
  D. Nanongkai. Cut query algorithms with star contraction. FOCS 2022;
  [arXiv:2201.05674](https://arxiv.org/abs/2201.05674).
- \[BSS12\] J. Batson, D. A. Spielman, and N. Srivastava. Twice-Ramanujan
  sparsifiers. *SIAM J. Comput.* 41(6) (2012), 1704–1721;
  [doi:10.1137/090772873](https://doi.org/10.1137/090772873).
- \[DCS\] T. Lee. Deterministic sparsifiers and exact minimum cuts from cut queries
  (earlier title: Deterministic cut sparsification across the full distortion range).
  Manuscript, not yet public; results are cited by the numbering of its current draft.
- \[RAP\] Randomized all-pairs minimum cut: an exact Gomory–Hu tree in O(n^{3/2}) cut queries.
  Research note, not yet public; Theorem 1.
- \[LS\] A logarithmic saving for exact all-pairs minimum cut. Research note, not yet public;
  Lemmas 2 and 3 and Theorem 1. The plan for [RAP] and [LS] is
  [`docs/RANDOMIZED_GOMORY_HU_PLAN.md`](docs/RANDOMIZED_GOMORY_HU_PLAN.md).
- \[GK00\] V. Grebinski and G. Kucherov. Optimal reconstruction of graphs under
  the additive model. *Algorithmica* 28 (2000), 104–124;
  [doi:10.1007/s004530010033](https://doi.org/10.1007/s004530010033).
- \[KK26\] Y. Kenneth-Mordoch and R. Krauthgamer. Faster all-pairs minimum cut:
  bypassing exact max-flow. STOC 2026;
  [arXiv:2511.10036](https://arxiv.org/abs/2511.10036).
- \[KM26\] Y. Kenneth-Mordoch. Deterministic global minimum cut using
  Õ(n^{3/2}) cut queries;
  [arXiv:2610.23461](https://arxiv.org/abs/2610.23461).
- \[LP20\] J. Li and D. Panigrahi. Deterministic min-cut in poly-logarithmic
  max-flows. FOCS 2020;
  [arXiv:2111.02008](https://arxiv.org/abs/2111.02008).
- \[LSZ21\] T. Lee, M. Santha, and S. Zhang. Quantum algorithms for graph
  problems with cut queries. SODA 2021;
  [arXiv:2007.08285](https://arxiv.org/abs/2007.08285).
- \[MN20\] S. Mukhopadhyay and D. Nanongkai. Weighted min-cut: sequential,
  cut-query, and streaming algorithms. STOC 2020;
  [arXiv:1911.01651](https://arxiv.org/abs/1911.01651).
- \[PRW24\] O. Plevrakis, S. Ragavan, and S. M. Weinberg. On the cut-query
  complexity of approximating max-cut. ICALP 2024;
  [arXiv:2211.04506](https://arxiv.org/abs/2211.04506).
- \[QGMC\] T. Lee. Quantum cut query bounds for global minimum cut. In
  preparation.

[P1]: https://arxiv.org/abs/2611.03107
[P2]: papers/P2/deterministic-st-all-pairs-minimum-cuts.pdf
[P3]: papers/P3/directed-cut-certificates.pdf
[P4]: papers/P4/subquadratic-directed-minimum-cuts.pdf
[AEG+22]: https://arxiv.org/abs/2201.05674
[GK00]: https://doi.org/10.1007/s004530010033
[KK26]: https://arxiv.org/abs/2511.10036
[KM26]: https://arxiv.org/abs/2610.23461
[LP20]: https://arxiv.org/abs/2111.02008
[LSZ21]: https://arxiv.org/abs/2007.08285
[MN20]: https://arxiv.org/abs/1911.01651
[PRW24]: https://arxiv.org/abs/2211.04506
[QGMC]: #references
[C48]: docs/CUT48_FORMALIZATION.md
[1-batch]: #one-batch-classical-bounds-and-new-lower-bounds

## Papers

The [`papers/`](papers) folder holds four preprints whose results are
formalized here, one folder each. The tables above cite them as [\[P1\]][P1]–[\[P4\]][P4], and other work by the
keys under [References](#references). Each paper has an appendix that maps its
numbered results to Lean declarations. Each folder also has a **Lean reader**: a guide to the
Lean statements of the paper's headline theorems, written so that a reader who does not use
Lean can check them against the paper, together with a file that checks them.

| | Paper | Lean reader |
| --- | --- | --- |
| P1 | [Finding and Certifying Weighted Minimum Cuts with Cut Queries](papers/P1/finding-certifying-weighted-minimum-cuts.pdf); [arXiv:2611.03107](https://arxiv.org/abs/2611.03107) | [P1 in Lean](papers/P1) |
| P2 | [Deterministic s–t and All-Pairs Minimum Cuts with Subquadratic Cut Queries](papers/P2/deterministic-st-all-pairs-minimum-cuts.pdf) | [P2 in Lean](papers/P2) |
| P3 | [Directed Cut Certificates through Fractional Forests and Shared Flows](papers/P3/directed-cut-certificates.pdf) | [P3 in Lean](papers/P3) |
| P4 | [Subquadratic Cut-Query Algorithms for Directed Minimum Cuts](papers/P4/subquadratic-directed-minimum-cuts.pdf) | [P4 in Lean](papers/P4) |

P2 and P4 are preliminary drafts written by Codex GPT-6 Astra, whose main theorems
are verified in Lean 4 and whose prose proofs their author has not yet reviewed. The results of P3
were derived by GPT-6.2 Astra, and the paper was written by Claude Opus 5.5 and 5.6; its main
theorems are verified in Lean 4. See
[Authorship and AI use](papers/README.md#authorship-and-ai-use).

## Use in another Lean project

Version `0.6.0` uses Lean **4.35.0-rc2**, Mathlib commit
`065356127b1dc0016f66b7283ce0ce2c4055aa55`, QuantumQueryComplexity at commit
`1289c2e2c0241a244ea8cde6fcdc488efed90fbd` (after `v0.2.0`), and CommunicationComplexity `v0.1.0`, all as in `0.5.0`.
QuantumQueryComplexity has since released that library code as `v0.3.0`, which the development
version pins.
Add this dependency to your `lakefile.toml`:

```toml
[[require]]
name = "CutQueryComplexity"
git = "https://github.com/troyjlee/cut-query-complexity"
rev = "v0.6.0"
```

Then run `lake update` and `lake exe cache get`. `import CutQueryComplexity`
imports the whole library; `import CutQueryComplexity.Classical` avoids every
quantum import, which the downstream check enforces.

## Models and conventions

- Deterministic algorithms are decision trees `DTree` and randomized algorithms
  are trees `RTree` whose nodes are probability distributions; the query cap is
  the depth index in the type. Quantum algorithms are finite circuits
  (`QRoutine`, from QuantumQueryComplexity) whose native oracle swaps a blank
  register with the cut value (see `Quantum.Model`).
- A program and its query cap are fixed by `n` (and terminals or accuracy
  parameters) before the hidden graph. Caps hold for every oracle, including
  oracles that do not come from a graph.
- Bounds count cut queries. Running time and gate complexity are not modelled.

## Build and verify

```sh
lake exe cache get
LEAN_NUM_THREADS=1 lake build
lake env lean --trust=0 CutQueryComplexityChecks.lean
lake env lean --trust=0 CutQueryComplexityChecks/Endpoints.lean
lake env lean --trust=0 CutQueryComplexityChecks/MatVecLowerBound.lean
lake env lean --trust=0 CutQueryComplexityChecks/Cut48.lean
lake env lean --trust=0 CutQueryComplexityChecks/CoverageGraphLearning.lean
python3 scripts/check-downstream.py
python3 scripts/check-axiom-audit.py
```

The checks files audit the core and endpoint module lists, the nine modules
of the matrix-vector lower bound, and the Cut48 and graph-learning results
(including the newly added precision projections). All allow only `propext`,
`Classical.choice`, and `Quot.sound`.
The downstream check builds a separate Lake project against the library. The
audit probes confirm that the audit rejects `sorry`, new axioms, and invalid
module or pin lists. After `lake exe cache get`, a full build from a fresh
clone takes about 35 minutes on a 30-core machine.

## Layout

| Path | Contents |
| --- | --- |
| `CutQueryComplexity/` | The library |
| `CutQueryComplexityChecks.lean`, `CutQueryComplexityChecks/` | Statement checks and axiom audits |
| `SLT/` | The matrix Bernstein inequality, vendored from [lean-stat-learning-theory](https://github.com/YuanheZ/lean-stat-learning-theory) under Apache 2.0, with the adaptation diff |
| `Discretization/`, `BasicResults/` | The Batson–Spielman–Srivastava sparsification theorem, vendored unchanged from [Lean-Discretization](https://github.com/mario-ullrich/Lean-Discretization) (Mario Ullrich) under Apache 2.0 |
| `tests/` | Downstream-client and regression checks |
| `docs/` | Coverage map, notes, and the audit of the Lee–Sidford facts |
| `papers/` | One folder per preprint (P1–P4) with its PDF and Lean reader; P4's folder also holds a supporting audit note |

## License and citation

The code is under the Apache License 2.0. The PDFs in `papers/` are not
covered by it; see [papers/README.md](papers/README.md). Formalization by Troy
Lee, with AI-assisted development using Claude and Codex. The Lean proofs for P3 were
written by Claude Opus 5.5 and 5.6 and audited by GPT-6.2 Astra; see
[Authorship and AI use](papers/README.md#authorship-and-ai-use).
[CITATION.cff](CITATION.cff) provides citation metadata. Each release is
archived on Zenodo: version 0.6.0 is
[doi:10.5281/zenodo.25705197](https://doi.org/10.5281/zenodo.25705197),
version 0.5.0 is
[doi:10.5281/zenodo.25312214](https://doi.org/10.5281/zenodo.25312214),
version 0.4.0 is
[doi:10.5281/zenodo.25159152](https://doi.org/10.5281/zenodo.25159152),
version 0.3.0 is
[doi:10.5281/zenodo.25115432](https://doi.org/10.5281/zenodo.25115432),
version 0.2.0 is
[doi:10.5281/zenodo.25043701](https://doi.org/10.5281/zenodo.25043701),
version 0.1.1 is
[doi:10.5281/zenodo.23938936](https://doi.org/10.5281/zenodo.23938936),
version 0.1.0 is
[doi:10.5281/zenodo.23885654](https://doi.org/10.5281/zenodo.23885654), and
[doi:10.5281/zenodo.23885653](https://doi.org/10.5281/zenodo.23885653)
resolves to the latest version. [docs/COVERAGE.md](docs/COVERAGE.md) and the
papers credit the underlying mathematical sources.
