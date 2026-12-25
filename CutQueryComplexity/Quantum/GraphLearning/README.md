# Log-free quantum graph learning

The production endpoint is `CutQueryComplexity.Quantum.GraphLearning`,
also imported by `CutQueryComplexity`. The input is a labelled simple graph,
and the result is its complete unit-capacity matrix (equivalent to the graph).
We use the existing native blank-answer swap oracle, not a newly postulated
matrix-vector oracle or an arbitrary-answer XOR oracle.

## Verified bounds

| Promise | Upper | Lower (bounded error, arbitrary workspace) |
| --- | --- | --- |
| Maximum degree at most d, 1 ≤ d ≤ n, n ≥ 2 | Exact; at most 144 d (floor(log₂(n/d)) + 1) queries | At least d (floor(log₂(n/d)) + 1) / 192 queries |
| At most m edges, n ≥ 2, 0 ≤ m ≤ n² | Success ≥ 2/3; at most 324 (floor(sqrt(2m)) + 1) queries | At least floor(sqrt(m)) / 48 queries |

These constants are intentionally loose. The promises allow isolated vertices
and do not provide degrees or the active set. For m=0 or d=0 the graph is
empty and the zero-query algorithm suffices.

Public theorem names, in the namespace
`CutQueryComplexity.Quantum.GraphLearning`:

- `simple_degree_learning_order`, `simple_degree_lower`
- `simple_sparse_edge_learning`, `simple_sparse_edge_lower`
- `degreeBudget_le` also gives an explicit sharper degree upper budget.

## Proof organization

* ParitySketch: Fourier preparation, physical three-cut phase (compute and
  uncompute each of three answers), inverse Fourier. Six native queries for
  the parity of the neighbors in a public mask, for all vertices outside it.
* Bank, MaskBank, Degree, DegreeCost: fixed acquisition schedule, finite
  quarter-hit and covering counts, exact sparse-row decoding, integer budget.
* Peeling, RandomBank, SparseCost: dyadic degree peeling on already acquired
  observations, graph-specific test families independent of the random bank,
  union bound over all the tests, mixture of actual quantum routines, and the
  square-root numerical budget. The decoder can exhaustively search for a
  certified graph; we do not claim a gate/time bound.
* CountingLower, HardFamilies: probability-matrix rank lower via native-query
  path expansion, diagonal dominance, independent bipartite bits/permutations,
  and isolated padding preserving effective addresses and answer alphabet.

The XOR/mod-4 one-parallel-layer formulation and tighter weighted cyclic-addition
bounds are separate results; this Lean implementation proves the simple-graph
query-count bounds in the established native oracle, not parallel depth in an
alternate oracle model.

For comparison: Lee–Santha–Zhang, arXiv:2007.08285, Theorem 30 and
Corollaries 33–34. The lower bounds here have their own finite proof; the
upper bounds remove the logarithmic overhead in the square-root edge bound
and one logarithmic factor in the degree bound.

Verification:
```sh
lake build CutQueryComplexityChecks.CoverageGraphLearning
```
The coverage file audits every declaration of all eleven modules and pins the
end-to-end theorems.
