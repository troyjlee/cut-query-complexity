# Changelog

## 0.7.0

- Adds the quadratic deterministic lower bound for estimating the value of the maximum cut
  (`MaxCutLowerBound/Value.lean`): a tree that outputs `ν` with `c · MaxCut(w) ≤ ν ≤ MaxCut(w)`
  on every nonnegative weighting, `c > 1/2`, makes `κ n²` queries on the unit complete graph
  (`linear_maxCutValue_quadratic` for real linear queries, `cut_maxCutValue_quadratic` for cut
  queries), and at least `m (1 − n²/(4cm))³ / 75` queries for `n > 2c/(2c − 1)`
  (`linear_maxCutValue_explicit`, `cut_maxCutValue_explicit`).
- Adds explicit constants for the quadratic Max-Cut lower bounds on promised inputs:
  `deterministic_maxCut_quadratic_explicit` (cut queries) and `linear_maxCut_promised_explicit`
  (real linear queries) give `κ n²` queries with `κ = (1 − θ)³ / 4800` for every `θ` with
  `max ρ (1/(2c)) < θ < 1` and every `n > max (2/κ) (2cθ/(2cθ − 1))`. The existence forms
  `deterministic_maxCut_quadratic` and `linear_maxCut_promised_quadratic` are unchanged and
  are now derived from them.
- Pins `QuantumQueryComplexity` at its release `v0.3.0` in place of commit
  `1289c2e2c0241a244ea8cde6fcdc488efed90fbd`. Their library code is the same.
- Same Lean, Mathlib and `CommunicationComplexity` as `0.6.0`.

## 0.6.0

- Formalizes tight native quantum simple-graph learning with a maximum-degree or
  edge-count cap, including matching lower bounds.
- Adds the checked Cut48 endpoints: improved directed weighted global certificates,
  precision-capped directed quantum minimum cuts, single-source and all-pairs
  lower bounds, tight classical one-batch bounds, and directed-to-undirected
  terminal symmetrization. Conditional algorithm components remain explicitly partial.
- Replaces paper P3 by a restructured version whose main theorem is the `O(n^{3/2} log n)`
  certificate for directed graphs with arbitrary capacities (`Cut48/WeightedCertificate/`), and
  updates its Lean reader, its check file, and the P3 rows of the README and `docs/COVERAGE.md`.
  The theorem is `Cut48.WeightedCertificate.exists_weighted_directed_global_certificate`, with at most
  `1500 n √n ⌈log₂ 2n⌉` queries; the earlier `O(n^{5/3})` theorem is kept.
- The axiom audits cover 1,034 modules: the 945 modules and 6,911 fixed statements of the first two
  audit files, the nine modules of the matrix-vector lower bound, 69 Cut48 modules
  (`CutQueryComplexityChecks/Cut48.lean`), and 11 graph-learning modules
  (`CutQueryComplexityChecks/CoverageGraphLearning.lean`).
- Same Lean, Mathlib, `QuantumQueryComplexity` and `CommunicationComplexity` as `0.5.0`.

## 0.5.0

- Adds the zero-error quantum lower bound for simple global minimum cut
  (`Quantum/SimpleGlobalMinCut/Lower/ZeroError/`): the regular hard family at every order `N ≥ 272`,
  the one-sided fixed-budget bound `certifiesHigh_lower`, its form for the additive answer register,
  and the expected-cost bounds for zero-error algorithms.
- Updates `QuantumQueryComplexity` from `v0.1.0` to commit
  `1289c2e2c0241a244ea8cde6fcdc488efed90fbd`.
- The decoding and thinning lemmas of `WeightedGlobalMinCut/Lower/PhaseDiameter.lean`, the character
  lemmas `norm_stdAddChar`, `stdAddChar_sum`, `star_stdAddChar`, and the moment comparison of
  `SimpleGlobalMinCut/Lower/PairLaw.lean` are now proved in `QuantumQueryComplexity`. Every
  declaration keeps its name, signature and argument names here, with one exception: the unused
  auxiliary lemma `SimpleGlobalMinCut.Lower.pair_affinity_aux` is removed.
- Migration: the new `QuantumQueryComplexity` has a type `QuantumQueryComplexity.Prog` (adaptive
  quantum programs). In a file that opens both `CutQueryComplexity` and `QuantumQueryComplexity`, the
  short name `Prog` is now ambiguous. Use `open QuantumQueryComplexity hiding Prog` to keep the old
  spelling, or write `CutQueryComplexity.Prog` and `QuantumQueryComplexity.Prog`. No other short name
  of an existing declaration becomes ambiguous. In the new namespace `...Lower.ZeroError`, the names
  `cnt` and `blockFam` also occur in `QuantumQueryComplexity`.
- Adds randomized Gomory–Hu trees of simple graphs ([RAP], plan
  `docs/RANDOMIZED_GOMORY_HU_PLAN.md`, M1): `RandomizedAllPairs.randomized_gomoryHu_three_halves`,
  `2¹⁰⁰ (σ+1) n^{3/2}` cut queries, failure at most `(6n+2)^{-σ}`, with the answer-table form
  `randomized_allPairs_three_halves`.
- Adds deterministic recovery of an interblock graph from `e^β` candidates
  (`InterblockDecode/`, [LS] Lemma 2, M2): `InterblockDecode.interblock_decode`,
  `2¹⁴ (n^{5/4} + β / log 2n)` cut queries, with an elementary bilinear anticoncentration bound in
  place of the quadratic Littlewood–Offord theorem; and the count of the candidate graphs
  ([LS] Lemma 3, M3): `InterblockDecode.encode_count`, packaged as a candidate family by
  `InterblockDecode.graphFamily_spec`.
- Adds the logarithmic saving of [LS] Theorem 1 (`AllPairsSaving/`): a minimum s–t shore for one
  prescribed pair, `AllPairsSaving.singlePair_saving`, `2⁶⁰ (σ+1) n^{3/2} / log 2n` cut queries
  (M4); and a Gomory–Hu tree, `AllPairsSaving.gomoryHu_saving`,
  `2⁶⁰ (σ+1) n^{3/2} / log^{1/5} 2n` cut queries (M5); both fail with probability at most
  `n^{-σ}`. The deterministic parts, from any `H` with `(1 ± 1/(log² 2n + 4))` cut bounds, are
  `AllPairsSaving.pairTree_spec` and `AllPairsSaving.allPairsTree_correct`.
- `docs/COVERAGE.md` records the randomized bounds for simple graphs as `O(n^{3/2}/log n)` for s–t
  and `O(n^{3/2}/log^{1/5} n)` for all pairs ([LS]); the plan is
  `docs/RANDOMIZED_GOMORY_HU_PLAN.md`.
- The axiom audit `CutQueryComplexityChecks/Endpoints.lean` covers the new modules: the first two
  audit files check 945 modules and fix the statements of 6,911 named declarations.
- Same Lean, Mathlib and `CommunicationComplexity` as `0.4.0`; `QuantumQueryComplexity` is pinned at
  the commit above.

## 0.4.0

- Quadratic deterministic lower bound for approximate Max-Cut, for fixed `1/2 < c ≤ 1` and
  `0 < ρ < 1`: `MaxCutLowerBound.deterministic_maxCut_quadratic` (cut queries; rational weights
  in `(0,2)`, all degrees `n − 1`, some cut with a `ρ` fraction of the weight),
  `linear_maxCut_promised_quadratic` (real linear queries under the same promise) and
  `linear_maxCut_quadratic` (real linear queries, on the unit complete graph). Each gives
  `κ n²` queries. The earlier bound `MaxCutLowerBound.deterministic_maxCut_lower_bound`
  (`κ n² / L(n)³` queries) is kept.
- `L¹` rigidity of pair products of signs (`Rigidity/`, depending only on Mathlib):
  `Rigidity.product_rigidity` (for `m` distinct products, average error `d` and rank `r`:
  `m max(1−d,0)³/600 ≤ r` and `(1 − r/m)/12 ≤ d`), `Rigidity.rademacher_L1` (the Rademacher
  chaos on any probability space: total `L¹` error at least `(m − dim V)/12`, the case of distinct
  pair products in Malykhin's question on widths and rigidity), `Rigidity.rank_of_average_budget`
  and `Rigidity.certificate_size_iff` (one-sided rank and linear-query certificates for Max-Cut),
  and `Rigidity.rows_rigid` (the rows of the product matrix are at `ℓ¹` distance at least `m/24`
  from every subspace of dimension at most `m/2`). See `docs/QUADRATIC_MAXCUT.md`.
- Deterministic spectral sparsifier at every distortion `2 ≤ α ≤ n`:
  `DeterministicSparsifier.deterministic_sparsifier`, with at most `36(n−1)` edges; and the
  Batson–Spielman–Srivastava compression of an explicit graph,
  `DeterministicSparsifier.explicit_bss`. These are Theorem 1 and Proposition 4 of [DCS] (not yet
  public; see the README).
- Deterministic minimum cuts of simple graphs, after [DCS] Theorem 2: all global minimum cuts in
  `O(n^{4/3} log² n)` queries (`UnitGlobalMinCut.deterministic_all_mincuts_four_thirds`,
  `deterministic_mincut_four_thirds`, and through the sparsifier
  `DeterministicSparsifier.GlobalVia.all_mincuts_four_thirds_via_sparsifier`), a Gomory–Hu tree in
  `O(n^{3/2} √log n)` queries (`UnitAllPairsMinCut.deterministic_gomoryHu_three_halves`,
  `deterministic_allPairs_three_halves`), and a minimum s–t cut in `O(n^{3/2} log n)` queries
  (`UnitSTMinCut.deterministic_st_three_halves`, `deterministic_st_three_halves_direct`).
  `docs/COVERAGE.md` records them as the current deterministic bounds for simple graphs.
- `Discretization/` and `BasicResults/`: the Batson–Spielman–Srivastava theorem, vendored
  unchanged from Lean-Discretization (Mario Ullrich) under Apache 2.0.
- The axiom audit `CutQueryComplexityChecks/Endpoints.lean` covers the new modules.
- Same Lean, Mathlib and dependencies as `0.3.0`.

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
