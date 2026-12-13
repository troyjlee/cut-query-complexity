# Vendored Batson–Spielman–Srivastava theorem (Lean-Discretization)

These seventeen files are copied from
[Lean-Discretization](https://github.com/mario-ullrich/Lean-Discretization) by Mario Ullrich,
commit `209d4bf72bec56fa7b181a24dacb8570b10a6986` (2026-10-13). They are the import closure of
`Discretization/BSS.lean`, which proves the finite-vector sparsification theorem of Batson,
Spielman and Srivastava, `Discretization.bss_of_sum_eq_one`: if finitely many rank-one terms
`v k (v k)*` sum to the identity on `ℂ^ι`, with `ι` nonempty and `m = card ι ≤ n`, then there are
weights `s k ≥ 0`, at most `n` of them nonzero, with
`(1 − √((m−1)/n))² • 1 ≤ ∑ s k • v k (v k)* ≤ (1 + √((m−1)/n))² • 1` in the Loewner order.
Eleven files come from the upstream library `Discretization` (this folder) and six from the
upstream library `BasicResults` (the folder `../BasicResults`); both keep their upstream paths
and module names.

| File | Upstream path | Changed |
| --- | --- | --- |
| `BasicResults/SqrtConjugation.lean` | same | no |
| `BasicResults/Matrix/LoewnerOrder.lean` | same | no |
| `BasicResults/Matrix/TraceInequalities.lean` | same | no |
| `BasicResults/Matrix/PotentialBounds.lean` | same | no |
| `BasicResults/IntegralQuadraticForm.lean` | same | no |
| `BasicResults/Matrix/ShermanMorrison.lean` | same | no |
| `Discretization/Parameters.lean` | same | no |
| `Discretization/Potentials.lean` | same | no |
| `Discretization/Barrier.lean` | same | no |
| `Discretization/Averages.lean` | same | no |
| `Discretization/UpperBarrier.lean` | same | no |
| `Discretization/Iteration.lean` | same | no |
| `Discretization/PotentialArgument.lean` | same | no |
| `Discretization/EdgeCases/CardOne.lean` | same | no |
| `Discretization/EdgeCases/SmallEffectiveDim.lean` | same | no |
| `Discretization/EdgeCases/BothEdgeCases.lean` | same | no |
| `Discretization/BSS.lean` | same | no |

Copyright (c) 2026 Mario Ullrich; author Mario Ullrich. Released under the Apache License 2.0
([LICENSE](LICENSE), also in `../BasicResults/LICENSE`); every file keeps its original header.
Upstream has no NOTICE file.

## Modifications

None. Upstream builds with Lean `v4.35.0-rc2` and Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`
(the `v4.35.0-rc2` tag), which are also this repository's versions, so the files are
byte-identical to upstream and need no patch record. The only local settings are in `lakefile.toml`: the two
libraries `BasicResults` and `Discretization` list the vendored modules by glob (there is no
root module, and the upstream roots `Discretization.lean` and `BasicResults.lean`, which import
further modules, are not copied), and compile with `autoImplicit = false`.

## Audit

All seventeen modules are in the repository's transitive axiom audit
(`CutQueryComplexityChecks.lean`), and `Discretization.bss_of_sum_eq_one` is pinned there; the
only axioms are `propext`, `Classical.choice`, and `Quot.sound`. The files contain no `sorry`,
`admit`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `native_decide`, or `extern`.
Upstream style linters are not enabled here.

## Use in this repository

The deterministic sparsifier plan (`docs/DETERMINISTIC_SPARSIFIER_PLAN.md`, Proposition 4 of
*Deterministic Sparsifiers and Exact Minimum Cuts from Cut Queries*) specializes this theorem to
explicit weighted graphs, to compress a graph on `m` vertices to at most `d(m−1)` edges within a
factor `((√d+1)/(√d−1))²`.
