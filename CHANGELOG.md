# Changelog

## 0.3.0

- Randomized lower bound for minimum cut with matrix-vector queries:
  `MatVecLowerBound.matVec_lower_bound : MatVecLowerBound.Target`. For every large `n`, some
  family of connected graphs on `n` vertices with capacities at most `76 n²`, with a known list of
  at most `n/2` candidate shores and a known graph `H` with at most `2n` edges and
  `0.99 c_H ≤ c_G ≤ c_H` on every shore, forces every randomized algorithm with error `1/3` to make
  `κ n / log n` queries on some run of positive probability. This is Theorem 45 of [QGMC];
  `disjFamily_lower` states it for the explicit family. `exists_exact_solver` shows that `n`
  queries suffice.
- The same bound for the expected number of queries:
  `MatVecLowerBound.matVec_lower_bound_expected : MatVecLowerBound.TargetExpected`, which implies
  `Target` (`target_of_targetExpected`). The proof truncates the algorithm at ten times its largest
  expected cost (Markov's inequality), reduces at error `13/30` (`exists_cost_publicCoin_of_error`)
  and amplifies back to `1/3`.
- The proof averages a randomized tree into a deterministic one for each input distribution
  (`MatVecLowerBound.Averaging`), builds the gadget graphs (`Gadget`, `FinGadget`), simulates
  matrix-vector queries by a two-party protocol (`Simulation`), and reduces from disjointness
  (`Reduction`, `Endpoint`, `Expected`). The axiom audit
  `CutQueryComplexityChecks/MatVecLowerBound.lean` covers the nine new modules; CI runs it.
- New dependency: CommunicationComplexity `v0.1.0`
  ([doi:10.5281/zenodo.25091159](https://doi.org/10.5281/zenodo.25091159)), for Yao's principle and
  randomized disjointness. Same Lean and Mathlib.

## 0.2.0

- Quantum weighted global minimum cut with integral capacities at most `W`:
  `Quantum.WeightedGlobalMinCut.weightedGlobalMinCut_upper`, `O(√n log⁵(n(W+1)))` native
  queries (explicit constants in `weightedGlobalMinCut_explicit`), from the approximation of
  every cut (`approxCuts_upper`) and the exact search given that approximation
  (`exactFromApprox_upper`).
- Quantum lower bounds for global minimum cut, for `T` queries in `R` batches:
  `Quantum.WeightedGlobalMinCut.Lower.weightedGlobalMinCut_batched_lower`
  (`n ≤ C R T λ (1 + T λ / M²)`, `λ = log 2n`, capacities at most `13M`) and
  `Quantum.SimpleGlobalMinCut.Lower.simpleGlobalMinCut_batched_lower` (`N ≤ C R T² log(2N)` on
  connected simple graphs), with their sequential and query-complexity forms.
- `Quantum.seqAlg_prob`: running one algorithm and then one selected by its output, without an
  intermediate measurement.
- These are Theorems 1–3 of [QGMC] (in preparation; see the README). The axiom audits cover the
  new modules.
- Still requires Lean and Mathlib 4.35.0-rc2 and `QuantumQueryComplexity` `v0.1.0`.

## 0.1.1

- `CutQueryComplexity.Model.Complexity` imports `Mathlib.Order.Lattice.Nat`
  in place of `Mathlib.Data.Nat.Lattice`, which this Mathlib deprecates as an
  empty shim. No statement or proof changes.

## 0.1.0

- First public release of the `CutQueryComplexity` library.
- Requires Lean and Mathlib 4.35.0-rc2 and `QuantumQueryComplexity` `v0.1.0`;
  exact dependencies are in the manifest.
- `import CutQueryComplexity` imports every library module;
  `CutQueryComplexity.Classical` excludes quantum imports.
- `docs/COVERAGE.md` maps the 48 global, s-t, and all-pairs minimum-cut
  problems to their Lean theorems; 42 are proved. `CutQueryComplexity.Coverage`
  exports the coverage endpoints.
- Two axiom audits, `CutQueryComplexityChecks.lean` and
  `CutQueryComplexityChecks/Endpoints.lean`, cover disjoint module lists.
- `papers/` has a folder for each of the four preprints whose results are
  formalized (P1–P4), with its PDF and a Lean reader for its headline theorems;
  P4's folder also holds a supporting audit note; `docs/lee-sidford-audit/` holds the audit of the
  Lee–Sidford facts used by the stable implicit LP.
- Vendors the matrix Bernstein inequality from lean-stat-learning-theory
  under `SLT/`, with its license and patch record.
