# A Lean plan for the randomized matrix-vector lower bound for minimum cut

**Status (2026-12-12): M0–M5 done (Theorem 45: `matVec_lower_bound : Target`; expected cost: `matVec_lower_bound_expected : TargetExpected`), released in v0.3.0.** The communication library is required from GitHub at `v0.1.0`, and the target below is `CutQueryComplexity/MatVecLowerBound/Spec.lean`. Decided: release as v0.3.0; count queries in the worst case over the coins first, and add the expected-cost corollary afterwards (M5).

The goal is to formalize Theorem 45 of the quantum cut-query paper (its last section). For every large `n`, it gives a family of connected weighted
graphs on `n` vertices with weights `O(n²)`, a list of at most `n/2` pairs and a graph `H` with `O(n)` edges.
Every minimum cut of a graph in the family has a shore in the list, and `H` approximates every cut of every
graph in the family to within `1%`. Yet every randomized algorithm that computes the minimum cut value with
probability `2/3` makes `Ω(n / log n)` matrix-vector queries on some graph in the family.

**What already exists.**

* This library has bounded randomized query trees (`RTree`, `SolvesWithError`, `successProb` in
  `Model/Randomized.lean`), integer-weighted graphs (`CapacityGraph`, `cut`, `toWeighted`) and the minimum
  cut (`mincutValue`, `IsMinCut`, `WeightedGraph.support`, `edgeCount` in `Problem/Basic.lean`). There is no
  matrix-vector oracle yet. Since `RTree` is generic in its query and answer types, one is a single
  definition.
* The communication-complexity library ([`communication-complexity`](https://github.com/troyjlee/communication-complexity), same Lean and Mathlib
  pins as this library) proves the whole communication side:
  * `Examples.disjointness_publicCoin_linear`: every public-coin protocol for `DISJ_N` with error `1/3`
    costs at least `a N` once `N ≥ n₀`. This follows Razborov's corruption bound, with amplification from
    `1/3` to `1/156` done inside the proof. This is [KS92, Raz92], proved, not assumed.
  * `hasPublicCoin_of_forall_hasDistributional`: Yao's principle, the hard direction (finite minimax).
  * The protocol tools: `Protocol.bind`, `aliceSends`, `bobSends`, `seqAll` and their depth bounds.

**The one modeling gap.** The prose runs the algorithm "using shared random bits as the algorithm's coins".
In this library a randomized algorithm draws each step from an arbitrary probability mass function, adaptively.
In the communication library, public coins are a finite seed space `Fin k` with a `FinDist`. Converting
one model into the other directly is awkward, since an `RTree` over the infinite answer type `Fin n → ℕ` is
not a finite mixture of deterministic trees. The plan avoids converting by applying Yao's principle on
both sides:

1. *Averaging (new, in this library):* an `RTree` that is correct with probability `≥ 2/3` on every input of a
   finite family gives, for each input distribution `ν`, a deterministic `DTree` that is correct with `ν`-probability
   `≥ 2/3`. Each of its runs is a supported run of the `RTree`, so its query counts are among the `RTree`'s.
2. *Simulation:* that `DTree`, truncated at the `RTree`'s largest query count `q*`, becomes a deterministic
   protocol of depth `O(q* · m log m)` with `ν`-error `≤ 1/3`.
3. *Minimax (existing):* since this holds for every `ν`, there is a public-coin protocol with the same cost
   and worst-case error `1/3`. Then `disjointness_publicCoin_linear` at `N = m²` gives
   `a m² ≤ 12 q* m ⌈log₂(m+1)⌉`.

## Public theorem

Namespace `CutQueryComplexity.MatVecLowerBound`, exported as `matVec_lower_bound : Target`. The query `x`
is a set of vertices, standing for `1_x ∈ {0,1}^V`, and the answer is the natural-number vector `A_G 1_x`.

```lean
import CutQueryComplexity.Model.Randomized
import CutQueryComplexity.Problem.Basic

set_option autoImplicit false

namespace CutQueryComplexity.MatVecLowerBound

def matVecRead {n W : ℕ} (G : CapacityGraph (Fin n) W) (x : Finset (Fin n)) : Fin n → ℕ :=
  fun v => ∑ u ∈ x, (G.w u v : ℕ)

abbrev MVTree (n q : ℕ) := RTree (Finset (Fin n)) (Fin n → ℕ) ℕ q

def FamilyFacts {n W : ℕ} (𝒢 : Set (CapacityGraph (Fin n) W)) (L : Finset (Finset (Fin n)))
    (H : CapacityGraph (Fin n) W) : Prop :=
  2 * L.card ≤ n ∧ (∀ S ∈ L, S.card = 2) ∧ H.toWeighted.edgeCount ≤ 2 * n ∧
    ∀ G ∈ 𝒢, G.toWeighted.support.Connected ∧
      (∀ S, IsMinCut G.toWeighted S → S ∈ L ∨ Sᶜ ∈ L) ∧
      ∀ X, 99 * H.cut X ≤ 100 * G.cut X ∧ G.cut X ≤ H.cut X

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

end CutQueryComplexity.MatVecLowerBound
```

**Reading it.**

* "Makes `Ω(n/log n)` queries on some `G ∈ 𝒢`" becomes: on some `G ∈ 𝒢`, some run with positive probability
  makes at least `κ n / log n` queries. This is the worst case over the coins, as in the paper.
* `H` and `L` do not depend on `G`, so an algorithm can have them built in. The bound therefore holds for algorithms given
  them.
* The lower bound rules out a degenerate family. For a trivial `𝒢`, a tree with no queries would satisfy
  `SolvesWithError`, and the conclusion would fail.
* Companion statement `disjFamily_lower` (done in M4): the same bound for the explicit family
  `disjFamily m e` on `Fin (2m + 1 + e)` with `e ≤ 1`; its list and graph are `finPairs m e` and `finH m e`
  (`familyFacts_disj`). The construction is indexed by `(m, e)` rather than by `n`, so that no cast along
  `n = 2m + 1 + e` enters the statements.

### Reading Theorem 45 in Lean

The theorem is `MatVecLowerBound.matVec_lower_bound : Target`; `target_iff_unfolded` shows `Target` with
`FamilyFacts` and `matVecRead` unfolded, and `CutQueryComplexityChecks/MatVecLowerBound.lean` restates it so.
For `n ≥ n₀` its proof writes `n = 2m + 1 + e` with `e ≤ 1` and takes these witnesses:

* `W = 301 m²` (`weightBound_le`: `301 m² ≤ 76 n²`);
* `𝒢 = disjFamily m e`: the gadgets of `P = Ya Ybᵀ` over all `0/1` matrices `Ya`, `Yb`;
* `L = finPairs m e`: the `m` pairs `{u_i, v_i}`; `H = finH m e`: the gadget of `P = 0`, with `3m + e` edges.

`familyFacts_disj` proves part (a) for them. The query bound comes from `disjFamily_lower`, which holds for the
explicit family, through the reduction `exists_cost_publicCoin` to randomized disjointness on `m²` bits. The
cost is the worst case over the coins: some run of positive probability, on some graph of the family, makes at
least `κ n / log n` queries. `exists_exact_solver` shows that the hypothesis can be met on every family:
`singletonSolver n` queries the `n` singletons and is always correct.

The expected-cost form is `MatVecLowerBound.matVec_lower_bound_expected : TargetExpected` (M5). `TargetExpected`
is `Target` with "some run of positive probability makes at least `κ n / log n` queries" replaced by "the expected
number of queries, `(T.expectedQueries (matVecRead G)).toReal`, is at least `κ n / log n`", with the same
witnesses; `targetExpected_iff_unfolded` unfolds it. It is the stronger statement (`target_of_targetExpected`).
It covers every `RTree`, which has some finite worst-case budget `q`; the bound does not depend on `q`. An EZLean reader with a verification file
will come with the paper's folder under `papers/`, once the paper is public.

## The construction, as it will be formalized

Write `n = 2m + 1 + e` with `e ∈ {0, 1}` and `Δ = 100 m²`. The vertices are `Fin m ⊕ Fin m ⊕ Fin (e + 1)`:
`u_i`, `v_j`, the anchor `z = (0)` and, when `e = 1`, a pendant vertex `y = (1)`. For a matrix
`P : Matrix (Fin m) (Fin m) ℕ` whose row and column sums are at most `m²`:

* `w(u_i, v_j) = P_ij` for `i ≠ j`, `w(u_i, v_i) = P_ii + 3Δ`;
* `w(z, u_i) = Δ − ρ_i`, `w(z, v_j) = Δ − ρ'_j`, and `w(z, y) = 3Δ`.

Weights are at most `301 m² ≤ 76 n²`. This uses only the row and column sums, not the paper's `P_ij ≤ m`.
Transport to `Fin n` along `finSumFinEquiv`-style equivalences.

**One identity drives the whole cut analysis.** For a shore `X` omitting `z`, put `I = {i : u_i ∈ X}` and
`J = {j : v_j ∈ X}`. Then

`c_{G_P}(X) = Δ(|I| + |J|) + 3Δ|I △ J| + 3Δ[y ∈ X] − 2 ∑_{i∈I, j∈J} P_ij`.

Together with `∑_{I×J} P ≤ m² min(|I|, |J|)`, it gives:
* `I ≠ J` or `y ∈ X` gives `c ≥ 3Δ`;
* `I = J` with `|I| ≥ 2` gives `c ≥ 2|I|(Δ − m²) > 2Δ`;
* `I = J = {i}` and `y ∉ X` give `c = 2Δ − 2P_ii` (with `y ∈ X` the cut is `3Δ` larger).

Hence `λ(G_P) = 2Δ − 2 max_i P_ii`. The minimum shores are the pairs `{u_i, v_i}` with `P_ii` largest, and
their complements; the public list holds all `m` pairs, which covers every `P`. Taking `P = 0` gives `H`, and
`0 ≤ c_H − c_G ≤ m²(|I| + |J|) ≤ c_H / 100`. Shores containing `z` follow by complement.

## Milestones

**M0. Specification and dependency.**
* Add the communication library as a Lake requirement (see decision 1).
* Write `Spec.lean` with the target above and `target_iff_unfolded`, which states `Target` with
  `FamilyFacts` and `matVecRead` unfolded and is proved by `Iff.rfl`. It is protected, so the
  specification cannot drift in later milestones. No `sorry` skeleton: the library stays free of `sorry`.
* The user reviews the statement.
* `matVec_lower_bound : Target` is proved and added to the protected targets in M4.

**M1. Model lemmas** (`MatVecLowerBound/Averaging.lean`, generic in `I A O`; done, about 330 lines).
* `RTree.exists_dtree_ge`: for a finite set `s` of inputs, `read : X → I → A` and nonnegative real weights
  `ν`, there is a `D : DTree I A O q` with
  `∑_{x∈s} ν x · successProb T x ≤ ∑_{x∈s} ν x · successProb (ofDeterministic D) x`, and on every `x ∈ s`
  the run of `D` is a supported run of `T`.
* The proof is by induction on `q`. At each node, pick a supported action whose score is at least the mean
  (`exists_mem_support_mean_le`, for a PMF and a bounded nonnegative real function, via `Summable.tsum_lt_tsum`). After
  a query, split `s` by the answer and use the induction hypothesis on each part.
* `RTree.exists_maxCost`: the largest supported query count on `s` exists and is attained (or is `0`).
* `DTree.truncate`: given a fallback output `o : O`, cut a tree to budget `k` (a budget-`0` tree is a leaf, so
  the fallback is needed when `O` may be empty). `DTree.run_truncate`: unchanged on oracles whose cost is
  `≤ k`. The matrix-vector algorithm uses `o = 0`.
* `RTree.exists_dtree_of_cost_le` (averaging at budget `k` when every supported cost on `s` is `≤ k`) and
  `RTree.exists_dtree_err` (weights summing to `1`, success `≥ 1 − ε` on `s`, so `ν`-average error `≤ ε`).

**M2. The gadget and its cuts** (`MatVecLowerBound/Relabel.lean`, `Gadget.lean`, `FinGadget.lean`; done,
about 800 lines).
* `Relabel.lean`: `CapacityGraph.comap` along an equivalence, with cuts, proper and minimum shores,
  `mincutValue`, connectivity, edge counts and `matVecRead` invariant; `FamilyFacts.mono`.
* `Gadget.lean`: vertices `Fin m ⊕ Fin m ⊕ Option (Fin e)` (`none` is `z`, each `some k` a pendant joined to
  `z` with weight `3Δ`, so any `e` works); weights `half a b + half b a`, at most `301 m²`; each `u_i` and
  `v_j` has degree `4Δ` and each pendant `3Δ`. The cut identity `cut_add_twice_sum`, the value
  `mincutValue_gadget`, the shores `isMinCut_gadget`, `gadget_cut_approx`, `connected_gadget` and
  `edgeCount_gadget_zero_le`.
* `FinGadget.lean`: the transport to `Fin (2m + 1 + e)` along `gvEquiv`, `familyFacts_admissible` for the family
  of all admissible gadgets, `mincutValue_finGadget(_eq_iff)` and `weightBound_le`.

**M3. Simulation** (`MatVecLowerBound/Simulation.lean`; done, about 330 lines). Alice holds a `0/1` matrix
`Ya`, Bob `Yb` (`BoolMat m`), and `P = prodMat Ya Yb`, so `P_ij = #{k | Ya i k ∧ Yb j k}`; it is admissible
(`admissible_prodMat`). Let `L = bitLen m = Nat.clog 2 (m + 1)`.
* `treeProtocol ans D`: run the deterministic tree `D`, answering query `i` by the protocol `ans i`
  (`Protocol.bind`). Its output is `D.eval` on the oracle `i ↦ (ans i).run x y` (`run_treeProtocol`), and its
  depth is at most `k · K` for budget `k` and answer depth `K` (`depth_treeProtocol_le`).
* `aliceNat`/`bobNat` send a number in `B` bits (on `aliceSends`/`bobSends`), and `aliceVec`/`bobVec` a vector
  of `m` numbers (`Protocol.seqAll`); a number below `2^B` is received exactly.
* `rowProto b` learns `P 1_b`: Bob sends `Ybᵀ 1_b` (entries `≤ m`, `L` bits each), then Alice sends
  `Ya (Ybᵀ 1_b)` (entries `≤ m²`, `2L` bits each); `colProto a` learns `Pᵀ 1_a` symmetrically. Each has depth
  `≤ 3 m L`.
* The answer formula `sum_wt_eq_answerGV`: column `c` of `A_{G_P} 1_Q` is `answerGV Q (P 1_b) (Pᵀ 1_a) ρ ρ' c`,
  where `a`, `b` are the `u`- and `v`-indices of `Q`, `ρ = P 1` and `ρ' = Pᵀ 1`.
* `queryProto q` runs `rowProto b`, `colProto a`, `rowProto univ`, `colProto univ` and outputs `answerGV`. It
  outputs exactly `matVecRead (finGadget m e (prodMat Ya Yb) _) q` (`run_queryProto`), with depth
  `≤ 12 m L` (`depth_queryProto_le`).
* `exists_simulation`: every `DTree` with budget `k` over matrix-vector queries on `Fin (2m + 1 + e)` is
  simulated by a protocol of depth `≤ k · 12 m L` whose output on `(Ya, Yb)` is the tree's output on the gadget
  of `prodMat Ya Yb`.

**M4. Reduction and endpoint** (`MatVecLowerBound/Reduction.lean`, `Endpoint.lean`; done, about 250 lines).
* `matOf` reads `x : Finset (Fin (m * m))` as a `0/1` matrix through `finProdFinEquiv`; `disjoint_iff_diag`: `x`, `y`
  are disjoint iff `prodMat (matOf x) (matOf y)` has zero diagonal, iff the minimum cut is `2Δ`
  (`mincutValue_finGadget_eq_iff`; `decide_eq_of_mincut`).
* The hard family `disjFamily m e` is the gadgets of `prodMat Ya Yb` over all `0/1` matrices; `familyFacts_disj`
  by `FamilyFacts.mono`.
* `exists_cost_publicCoin`: `RTree.exists_maxCost` fixes the largest supported query count `k` once (the statement
  gives both the bound over the family and its attainment); for each `ν`,
  `RTree.exists_dtree_err` and `exists_simulation` give a protocol of depth `k · 12 m L` that outputs
  `decide (o = 2Δ)` and errs only where the tree does; `hasPublicCoin_of_forall_hasDistributional` finishes.
* `disjFamily_lower` (the explicit family, `m ≥ m₀ = N₀ + 1`, `e ≤ 1`) and `matVec_lower_bound` (`n₀ = 2 m₀ + 4`):
  `κ = a log 2 / 48`, `n = 2m + 1 + e` with `e ≤ 1`, using `2^L ≤ n`
  (`two_pow_bitLen_le`) and `n ≤ 4m`.
* `exists_exact_solver`: on every family, querying the `n` singletons and computing the minimum cut of the learned
  graph has error `0` (`singletonSolver`, on the library's `DTree.queryAll`, and `rowsMinCut`), so the hypothesis
  of `Target` can be met.
* `CutQueryComplexityChecks/MatVecLowerBound.lean`: the unfolded endpoint, the non-vacuity checks, `#guard_msgs`
  axiom prints and the transitive audit of the eight modules. README, `COVERAGE.md` and the CHANGELOG list the
  result. The EZLean reader waits for the paper's folder under `papers/`.

**M5. Expected cost** (`MatVecLowerBound/Expected.lean`, about 230 lines).
* `exists_cost_publicCoin_of_error`: the reduction at any error `ε`; `exists_cost_publicCoin` is its case `1/3`.
* `TargetExpected`, `targetExpected_iff_unfolded`, and `target_of_targetExpected`: the expected cost is at most
  the cost of some run of positive probability (`RTree.exists_mem_support_expectedQueries_le`), so the expected
  form implies `Target` with the same `κ` and `n₀`.
* `RTree.successProb_truncate_getD`: truncating at `k` queries (the library's `RTree.truncate`) and reading an
  abort as a fixed output adds at most `η` to the error when the expected cost is at most `(k + 1) η` (the
  library's Markov bound `truncate_failure_le`).
* `disjFamily_lower_expected` and `matVec_lower_bound_expected`: with `B` the largest expected cost over the
  finite family and `k = ⌊10 B⌋`, the truncated tree has budget `k` and error `13/30`; the reduction and
  majority over `109` runs (`hasPublicCoin_amplify_thirteen_thirtieths`, from the communication library's
  `HasPublicCoinProtocol.amplify`) give `a m² ≤ 109 · 12 k m L ≤ 13080 B m L`, so `κ = a log 2 / 52320`.
  The communication library is unchanged.
* The checks file restates the unfolded `TargetExpected` and audits the nine modules.

About 2k lines in total. The largest risks are the PMF sums in M1 and the bookkeeping of
sums over the sum type in M2.

## Expected departures from the prose (for the paper's Lean appendix)

* The proof goes through Yao's principle on both sides rather than through shared random bits (see above).
  The theorem is the same.
* The constants are explicit: `W ≤ 76 n²`, `H` has at most `2n` edges, and `99 c_H ≤ 100 c_G`. `κ` and `n₀` are
  existential, inherited from the disjointness bound.
* Only bounds on the row and column sums of `P` are used.
* Disjointness [KS92, Raz92] is proved in the communication library, not assumed. The appendix should cite
  that library.

## Decisions

1. **Dependency.** The communication library is required from GitHub at `v0.1.0` (doi:10.5281/zenodo.25091159). It pins the same Lean and Mathlib, so later bumps move both libraries together.
2. **Base.** Built on v0.2.0 and released as v0.3.0, which the paper will cite. Theorem 45 stays last, so the numbers cited by the v0.2.0 README do not move.
3. **Cost measure.** Worst case over coins first (M1–M4). Then **M5**, the expected-cost corollary: truncate at `10×` the largest expectation (Markov adds error `1/10`, giving `13/30`) and amplify back to `1/3` with the communication library's majority amplification.
4. **Process.** Each milestone was reviewed independently before the next began.
