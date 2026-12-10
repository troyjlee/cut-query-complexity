# Lean formalization plan for quantum cut queries and weighted global minimum cut

> **Numbering.** This plan cites an earlier draft of [QGMC] (see the README). In [QGMC], its
> Theorem 28 is Theorem 1, Lemma 26 is Theorem 16, Lemma 27 is Lemma 22, Theorem 62 is Theorem 2
> and Corollary 6 is Theorem 3.

> **Status.** Formalized in full in `CutQueryComplexity/Quantum/WeightedGlobalMinCut/`; see the
> notes at the end of this file. Steps 1–4 (the first deliverable, exact search given an explicit
> approximate graph), steps 5–6 (the second deliverable: the layer family, the hashing phase, the
> single-layer spectral estimate, the assembly of the layers into one approximate graph and its
> native compilation) and the end-to-end `Target` (`weightedGlobalMinCut_upper`, with
> `C = 2^84 + 8192 · 83329 + 1`, `d = 5`) are proved, with standard axioms only.

Formalize Theorem 28 for a public vertex count $n\ge 2$ and public integer capacity bound $W$. One bounded-error quantum algorithm must return a minimum-cut shore and its exact value with at most $C\sqrt n\,(1+\lceil\log_2(2n(W+1))\rceil)^d$ **native cut queries**. The constants are universal. All computation between queries is free. The two main deliverables are an algorithm that approximates every cut and an algorithm that finds an exact optimum given that approximation. [Manuscript, Lemmas 26–27 and Theorem 28] (not public; Lemma 26 `lem:all-cut-approx`, Lemma 27 `lem:quantum-monge`, Theorem 28 `thm:weighted-cut-upper`)

Target `CutQueryComplexity/Quantum/WeightedGlobalMinCut/`. The baseline is the development version after `cut-query-complexity` v0.1.1, Lean `v4.35.0-rc2`, with `QuantumQueryComplexity` pinned at `bd6b593`. Start with the exact solver given an explicit approximate graph. It delivers an independently usable theorem while the spectral approximation is developed. [Library checkout](../)

## The public statement

The target type below elaborates with the pinned library. Export its proof as `weightedGlobalMinCut_upper`.

```lean
import CutQueryComplexity.Quantum.Model
import CutQueryComplexity.Problem.Basic

open CutQueryComplexity QuantumQueryComplexity
namespace CutQueryComplexity.Quantum.WeightedGlobalMinCut
noncomputable section
open scoped Classical

def logP (n W : ℕ) : ℕ := 1 + Nat.clog 2 (2 * n * (W + 1))

def Good {n W : ℕ} (G : CapacityGraph (Fin n) W)
    (out : Finset (Fin n) × CutAnswer n W) : Prop :=
  IsMinCut G.toWeighted out.1 ∧ out.2.val = G.cut out.1

def Target : Prop :=
  ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ (n W : ℕ), 2 ≤ n →
    ∃ (q : ℕ) (Work : Type) (_ : Fintype Work) (_ : DecidableEq Work)
      (T : CutQAlg n W (Finset (Fin n) × CutAnswer n W) Work),
      (q : ℝ) ≤ C * Real.sqrt n * (logP n W : ℝ) ^ d ∧
      SolvesWithErrorOn T q capacityRead Good (1 / 3)
end
end CutQueryComplexity.Quantum.WeightedGlobalMinCut
```

Define an intermediate predicate `ApproximatesCuts G H` using the two inequalities $97c_G(S)\le100c_H(S)\le103c_G(S)$ for every shore. The library’s `IsCutSparsifier` also requires $H.\mathrm{support}\subseteq G.\mathrm{support}$. The manuscript’s finite feasibility search can choose an $H$ containing new edges. Both the tree cover and the search on the original graph work with the two inequalities alone. [Existing sparsifier definition](../CutQueryComplexity/Problem/Basic.lean:107)

## Exact search given an approximate graph

**1. Reuse the deterministic tree cover.** From `ApproximatesCuts G H`, prove that every optimum of $G$ belongs to `TwoRespecting.nearMin H.toWeighted`, since $103/97<5/4$. A Lean probe already checks this implication for the two integer-coefficient inequalities. For positive minimum cut, `TwoRespecting.exists_tree_cover` supplies $5(\lceil\log_2 n\rceil+3)$ trees covering every such shore up to complement. Choose them offline from $H$. When $H$ has a proper zero cut, return that shore and verify its value in $G$. This replaces the manuscript’s sampling from a fractional packing with an existing deterministic theorem at logarithmic cost. [Tree-cover theorem](../CutQueryComplexity/TwoRespecting/TreeCover.lean:216)

**2. Build the rectangles from $H$.** If crossing tree edges $e,f$ gives a global optimum in $G$, prove $3I^H_{ef}\ge\max(c_e^H,c_f^H)$, where $I^H_{ef}$ is the weight crossing both fundamental cuts. Apply the three approximation inequalities to $c_e+c_f-2I_{ef}\le\min(c_e,c_f)$. On either side of $T-e$, put the mass crossing $e$ on its endpoints. Inclusion-minimal subtrees containing at least one third of this mass are disjoint, so at most three suffice. Their ancestor paths cover every eligible partner on that side. The existing weak-majority lemma uses a one-half threshold. Prove the one-third version directly on the explicit $H$.

Use `RootedTree.card_headsAbove_le` and the same-path bisection to produce a **list of rectangles with a bound on the sum of their row and column counts**, $O(n\log n)$ per tree. Include all one-edge cuts. Prove that each listed entry is a proper shore, that some entry attains the global optimum on a good $H$, and that the true entries in each rectangle are Monge. Reuse `pairCut_monge_indep` and `pairCut_monge_nested` with their corresponding column orders. Include empty lists, path attachments and complementary shores in the coverage proof. Rectangle selection can inspect $H$ freely. Each entry value comes from `capacityRead G`. [Classical two-respecting algorithm](https://arxiv.org/abs/1911.01651) · [Monge identities](../CutQueryComplexity/TwoRespecting/Cuts.lean:192) · [Heavy-path count](../CutQueryComplexity/TwoRespecting/HeavyPath.lean:314)

**3. Prove the quantum Monge minimum lemma.** Work on the finite promise of Monge matrices and first decide whether any entry is at most a public threshold. Maintain a `HasDualOn` witness through the whole recursion. A middle row’s leftmost minimum selects a column $j$. Use `HasDualOn.maxMapFam` with a reversed value order and column tie-break to obtain the pivot descriptor at $O(\sqrt b)$ cost for $b$ columns. The descriptor may retain the winning value along with $j$.

Two coefficient-one bounds matter here. First, `HasDualOn.descriptorCompose` charges the descriptor plus the largest child cost and returns a joint output. Project that output to the Boolean decision at unchanged cost by tagging its left vectors with the output bit and its right vectors with the complemented bit. Second, prove that the OR of children of costs $a_i$ on the **same oracle** has cost at most $a=(\sum_i a_i^2)^{1/2}$. A positive input uses one canonical true child with scale $\sqrt{a/a_i}$. A negative input uses all children with scales $\sqrt{a_i/a}$. Orthogonal Boolean tags handle equal outputs, and constant children can be resolved before scaling.

Pad rows by repeating the last row. The child rectangles retain columns $[1,j]$ and $[j,b]$. Their measures $\sigma(r,b)=r+b-1$ sum to the parent measure. Thus the OR costs combine in quadrature at each level, and the row-label costs add over $O(\log r)$ levels. This gives $O((1+\log r)\sqrt{r+b})$ dual cost for a threshold decision. Applying a generic constant-factor extraction at every level would lose the square-root bound. Use the pinned `exists_algorithm_of_dualPairOn_uniform` at the root. Its query constant is independent of the whole-cut answer alphabet. [Descriptor composition](../.lake/packages/QuantumQueryComplexity/QuantumQueryComplexity/Adaptive.lean:254) · [Uniform physical extraction](../.lake/packages/QuantumQueryComplexity/QuantumQueryComplexity/Quantum/UniformExtraction.lean:149)

**4. Return a witness.** For fixed $H$, pull every entry’s read back to its shore in $G$. Apply the same OR bound across all rectangles and trees. Their total row and column count is $O(n\log^2 n)$. To recover a shore, give each cell an offline rank $u=o_R+b i+j$, where $o_R$ offsets its rectangle and indices start at zero. Set $D$ to one plus the largest rank and search for the minimum integer score $D\,c_G(S)+u$. The rank is a sum of a row term and a column term, so the score matrix is still Monge. The number of cells is polynomial in $n$, hence binary search needs $O(\log(2n(W+1)))$ threshold decisions. Amplify decisions to a joint error below $1/10$ and decode the winning shore. On inconsistent search outputs, substitute a fixed proper singleton. Read the final value from $G$.

**First deliverable.** For each explicit $H$, exhibit one fixed-budget native algorithm, chosen before $G$, with a $\widetilde O(\sqrt n)$ query bound and success at least $9/10$ on every $G$ approximated by $H$. This theorem can be completed and audited before the approximation algorithm.

## Constructing the approximate graph

**5. Express the sketch as a finite product-query program.** The library already implements the weighted cut product for every $W$. A measured product costs $6\lceil\log_2(Wn+1)\rceil$ native queries. A clean coherent oracle call costs twice that. Compile the finite randomized product-query tree using `randomizedAlg_prob` and `compileProductAlg_prob`. A product on a signed dyadic vector with a common denominator and $b$-bit numerators takes $O(b)$ Boolean products by binary expansion. Implement both orientations of each bipartite layer. [Physical cut product and compiler](../CutQueryComplexity/StarContraction2022/Quantum/CutProduct.lean:584)

Set $k=\lceil\sqrt n\rceil$. First choose $m=O(\log n)$ bipartitions separating every vertex pair in $(1\pm10^{-3})m/2$ layers. This property depends only on labels, so the family can be fixed offline by the finite probabilistic method. Within a layer, use fresh uniform bucket hashes to estimate all residual rows simultaneously. Prove the one-pass Markov bound, its amplification over independent hashes, and the union bound **conditional on each prior transcript**. Extract an explicit nonnegative integer part, freeze rows as in the manuscript, and prove termination after $O(\log(2n(W+1)))$ passes. On success, residual entries satisfy $0\le R_{ij}\le4d_i/k$. On every transcript, cap the number of passes and bound all stored values using public ranges.

**6. Formalize the spectral estimate.** Remove zero-degree coordinates. For the symmetric bipartite residual prove $\|D^{-1/2}A_R D^{-1/2}\|_F^2\le8n/k$. Choose a dyadic diagonal $J$ approximating $D^{-1/2}$, put $B=I-JL_RJ$, and prove $I-B\succeq0$, $\|B\|\le2$ and $\|B\|_F^2=O(1+n/k)$. This bounds the dimension of the eigenspace with $|\lambda(B)|>\gamma$ for fixed $\gamma=10^{-5}$. Existing spectral normalization lemmas supply matrix identities. The randomized range estimate and its numerical precision are separate proof obligations. [Existing spectral lemmas](../CutQueryComplexity/Spectral/Normalize.lean:35)

The following proposed finite-grid argument replaces the rounded Gaussian in the manuscript. It needs only a polynomial bound on the inverse because the power iteration has $O(\log(2n(W+1)))$ steps.

- Draw a matrix $\Omega$ of independent uniform integers in $\{0,\ldots,K-1\}$, where $K$ is the least power of two at least $200mn$. Use $O(1+n/k)$ columns from the public dimension bound. When that bound reaches the active dimension, read the residual by coordinate products.
- In the proof, let $U$ be an orthonormal basis of the large eigenspace, $r$ its actual dimension, and $Z=U^\top\Omega_{[:,1:r]}$. For each $j$, condition on the other $r-1$ columns of $Z$. Choose a unit $y$ orthogonal to their span in $\mathbb R^r$. Some coordinate of $Uy$ has magnitude at least $1/\sqrt n$. After fixing the other entries of column $j$, at most one grid value makes $|y^\top Z_j|<1/(4\sqrt n)$. This costs at most $1/K$ in probability.
- The probability that any of the $r$ columns fails is at most $r/K$. On that event, take any unit $x$ and project $Zx$ onto the normal for an index with $|x_j|\ge1/\sqrt r$. This proves $\|Zx\|\ge1/(4\sqrt{nr})$. The case $r=0$ is immediate. Both $\|Z^{-1}\|$ and $\|\Omega\|$ are polynomially bounded. The algorithm uses its public column count throughout.
- From $Y=B^t\Omega$ and $BY$, compute the projection $E$ onto the range of $Y$ and $\widehat B=BE+EB-EBE$ offline. Separate the eigenspaces at $\gamma$ and $2\gamma$. The unwanted part in the power iteration is bounded by $2^{-t}\|\Omega\|\,\|Z^{-1}\|$. Prove the resulting quadratic error is at most $10^{-3}(c_R(S)+1)$ simultaneously for every shore. This requires the projected-error estimate for $I-B$ in the manuscript, since small cuts require more than a constant additive operator-norm bound.

Track the shared dyadic denominator and numerator sizes through each actual product. After $O(\log(2n(W+1)))$ iterations the numerators use $O(\log^2(2n(W+1)))$ bits. Sum the rescaled layer estimates to get a finite-description function $f$ satisfying $|f(S)-c_G(S)|\le0.005(c_G(S)+1)$. Search the finite type of capacity graphs for one satisfying these inequalities against $f$, with a default graph on infeasible transcripts. On the good event $G$ is feasible. Integrality gives agreement on zero cuts and the $97/100,103/100$ factors on positive cuts.

**Second deliverable.** A native algorithm produces one $H$ with probability at least $99/100$ of satisfying the simultaneous approximation. With $L=\texttt{logP}(n,W)$, budget the hashing phase at $O(mkL^3)$ native queries and the spectral phase at $O(m(1+n/k)L^4)$. These are budget targets for the Lean recurrences, including the cost of simulating products. Derive a numeric bound first, then absorb the terms into $C\sqrt n\,L^d$.

## Integration and acceptance

The proposed module order is `Basic` first, followed by two developments. `Rectangles` and `Monge` feed `ExactFromApprox`. `ProductSketch` and `SpectralRange` feed `AllCutsApprox`. `Endpoint` imports both deliverables and proves the end-to-end query count.

Compile the approximation once, retain its finite output $H$ as a control, and select the corresponding padded exact-search circuit. The library’s `QRoutine.sig_run` and `selectPadded` give the block-diagonal machinery. Prove the composition rule for the approximation output and a fresh search workspace by summing probabilities over orthogonal $H$ labels. The total is the approximation budget plus the maximum search budget over $H$, including one final native value query. The success bound is at least $(99/100)(9/10)>2/3$. Publish the relational `CutQAlg` theorem and derive the `quantumComplexity` corollary from that same witness.

Add endpoint imports and pins to the library’s usual checks. Run `lake build`, `lake env lean --trust=0 CutQueryComplexityChecks.lean`, and `lake env lean --trust=0 CutQueryComplexityChecks/Endpoints.lean`. Audit the approximation, the conditional solver, and the unconditional physical theorem with `#audit_cut_decl` or the existing grouped pin mechanism. Exercise $W=0$, disconnected graphs, tied optima, singleton optima, and one-row or one-column rectangles. Acceptance requires a bound on every branch, a shore and exact value on the same success event, and universal constants fixed before $n,W,G$.

## Formalization notes: the first deliverable

Modules `CutQueryComplexity/Quantum/WeightedGlobalMinCut/`:

- `Basic.lean`: `logP`, `Good`, `Target` exactly as above (only defined), `ApproximatesCuts`, and
  its consequences: zero cuts agree, every minimum cut of `G` lies in `TwoRespecting.nearMin H`
  (`103/97 < 5/4`), and the weakened interest inequality `2 c^H_A ≤ 3 (c^H_A + c^H_B − c^H_S)`.
- `DualTools.lean`: the scaled direct sum of promise duals, the free Boolean projection
  `hasDualOn_toBool`, the quadrature OR `hasDualOn_or` (and `hasDualOn_or₂` with zero costs
  resolved first), the descriptor step `hasDualOn_descriptorStep` (descriptor recoded into its
  finite range, `HasDualOn.descriptorCompose`, Boolean projection).
- `Monge.lean`: `hasDualOn_mongeDecide`, cost `32 (1 + ⌊log₂ r⌋) √(r + b − 1)`.
- `Rectangles.lean`: per tree, one-edge, nested/independent (pairs of heavy paths) and halving
  rectangles; `treeRectsOf_valid` (nonempty, Monge for every weighted graph, proper cells),
  `treeRects_cover` (root-avoiding two-respecting shores; the endpoint covers the complement of a
  shore containing the root), `card_interestH_le` and `sum_size_treeRects_le`
  (`≤ 24 n (⌈log₂ n⌉ + 1)`), both under positive `H`-weight of the fundamental cuts, which the
  endpoint has in its positive-cut branch.
- `BinarySearch.lean`: binary search on the threshold as a descriptor chain.
- `ExactFromApprox.lean`: `exactFromApprox_upper` with `C = 8192 · 83329 + 1`, `d = 3` (the `+ 1`
  pays for the final value query).

Departures from the plan, none affecting the statement:

1. Interest uses one endpoint mass on both sides of `T − e` (total `2 c^H_e`), so at most six
   minimal heavy subtrees; with the root path of `e` (which covers the ancestors of `e`) every
   interest set meets at most `7 (⌊log₂ n⌋ + 1)` heavy paths.
2. The Monge recursion splits at row `⌊r/2⌋` without padding; any minimizer of the middle row
   works for the splitting identity (`boxDecide_split`), the lexicographic tie-break only makes
   the descriptor a function.
3. Ranks are base-`B` digits `(k B + i) B + j` (`B` exceeds every row and column count), not
   offsets `o_R + b i + j`; scores are `N B² c_G(S) + rank`.
4. Binary search is done at the dual level (`hasDualOn_bsTranscript`) and the algorithm comes from
   a single uniform extraction at error `1/16`, so no per-decision amplification is needed. As
   prescribed, the decoder checks that the decoded score is in range (below
   `N B² (W n² + 1)`) and that its rank digits name a cell, and otherwise returns a fixed proper
   singleton (`shoreOf`, `shoreOf_proper`); one final native query reads the value of the
   returned shore. The zero-cut branch also reads its shore's value with one query.
5. `H` may be any nonnegative real weighted graph.

## Formalization notes: the second deliverable, part 1 (layers and hashing)

- `Layers.lean`: `exists_layers` gives `m = layerCount n = 4·10⁶ (⌈log₂ n⌉ + 1)` bipartitions with
  every pair of distinct vertices separated in `s` layers, `1000 |2 s − m| ≤ m`, by a Hoeffding
  count of Boolean strings (`card_far_le`, exponential moments and `cosh x ≤ exp(x²/2)`) and a union
  bound over pairs of labels.
- `HashCount.lean`: a batch of non-adaptive queries (`batchTree`), probabilities under uniform
  distributions as proportions, Markov over one hash (`two_mul_card_collide_le`) and independence
  over `t` hashes (`mass_all_bad_le`).
- `Hashing.lean`: one pass (`passTree`, `t k + 1` product queries) and the hashing phase
  (`hashPhase`, `hashPasses n W = ⌈log₂(Wn+1)⌉ + 1` passes). `hashPhase_spec`: except with
  probability `hashPasses n W · n² / 2^t`, the learned `H₀` satisfies `H₀ ≤ A` on `I × J` and the
  residual is spread, `k R_ij ≤ 4 d_i`. The pass analysis (`passUpdate_inv`) is deterministic on
  the good event; the conditional union bound over passes is `RTree.iterate_failure_le`.

The products are the library's exact product oracle (`productRead`), so the hashing phase is a
randomized product-query tree; compiling it to native cut queries is part of the assembly.

## Formalization notes: the second deliverable, part 2 (spectral estimate)

- `SpectralCore.lean` (abstract, any symmetric `T` on a finite-dimensional real inner product
  space): `core_estimate` is the projected-error estimate
  `|⟨v, T v⟩| ≤ (4γ/(1 − 2γ)) ⟨z, (I − T) z⟩ + (4γ + 1) ξ² ‖z‖²` for `v = z − P_K z`, when every
  eigenvalue lies in `[−1, 1]` and `K` captures the `|λ| ≥ 2γ` eigenspace up to `ξ`;
  `estimator_sub` shows that `‖z‖² − 2⟨z, T P z⟩ + ⟨P z, T P z⟩` (that is, `zᵀ(I − B̂)z` with
  `B̂ = BE + EB − EBE`) errs by exactly `⟨v, T v⟩`; `capture_of_power` gives
  `ξ = 2^{-t} √r M / μ` for the span of `T^t ω_c`.
- `SpectralGrid.lean`: the finite-grid lemma. The bound obtained is `‖Z x‖² ≥ ‖x‖²/(16 n r)` with
  failure probability at most `r n / K` (the plan states `r / K`; the count here loses a factor
  `n`, which only changes the choice of `K = 2^κ` in the assembly).
- `SpectralLayer.lean`: `B = P − J₀ L J₀` with `P` the diagonal of the active vertices (this
  removes the zero-degree coordinates) and `J₀ = ⌊2^σ/√d⌋/2^σ`. The plan's `I − B ⪰ 0`,
  `‖B‖ ≤ 2` are replaced by `|xᵀ B x| ≤ ‖x‖²`, so every eigenvalue lies in `[−1, 1]`; the
  Frobenius bound is `‖B‖_F² ≤ 8n/k + 1/2` (the `1/2` is the diagonal defect of the dyadic `J₀`),
  so at most `spCols n k = (8⌈n/k⌉ + 1) · 10¹⁰` eigenvalues exceed `γ = 10⁻⁵`.
- `SpectralProg.lean`: the deterministic product program `specProg` for a grid matrix `Ω`
  (`ℓ = spCols n k` columns, entries below `2^κ`): two degree products, then for every column
  exact power iteration, each application of `B` by `4 b_s` products on the bits of the numerators
  of `J₀ x` (signs and sides separately). It makes exactly `specBudget n W k κ` products on every
  answer function (`cost_specProg`). The program always uses its public column count; the plan's
  switch to coordinate products when the column bound reaches the active dimension is not needed.
- `SpectralHonest.lean`: for a spread residual and honest answers the program computes the
  degrees, `B^t Ω` and `B^{t+1} Ω` exactly: the iterates have denominator `2^{2sσ}` and (the
  eigenvalues lying in `[−1, 1]` because the residual weights are nonnegative) entries at most
  `n 2^κ` (`norm_iter_le`, `abs_le_norm_toLp`), so the numerators of step `s` are exact integers
  below `2^{spBits}`. Without the spread promise the scheduled bits can overflow.
- `Spectral.lean`: `spectralPhase` draws `Ω` uniformly and runs `specProg`. `spectralPhase_spec`:
  for a spread residual, except with probability `n · spCols n k / 2^κ`, simultaneously for all
  shores, `|f X − residCut X| ≤ (residCut X + 1)/1000`. The iteration count
  `spIters = κ + σ + 3⌈log₂ n⌉ + 2⌈log₂ ℓ⌉ + 8` makes `(4γ + 1) ξ² ‖z‖² ≤ 1/1000`.

## Formalization notes: the second deliverable, part 3 (assembly)

- `ApproxTree.lean`: `layerCut_split` (the layer cut is the cut of `H₀` on `I × J` plus the
  residual cut), `sum_layerCut` and `layers_approx` (each crossing pair counts `sepCount` times;
  `(2/m) Σ_ℓ c_ℓ` is within `c_G/1000` of `c_G`), `Feasible`/`searchH`/`approx_of_feasible` (a
  capacity graph `H` with `|F(S) − c_H(S)| ≤ (c_H(S) + 1)/200` for every shore, the zero graph if
  none; two feasible graphs approximate each other by integrality), `feasible_of_est`. The tree
  `approxTree n W` runs, for each of the `m = layerCount n` layers, `hashPhase` (`k = ⌊√n⌋ + 1`
  buckets, `t = ⌈log₂(200 m · hashPasses · n²)⌉ + 1` hashes) and then `spectralPhase`
  (`κ = ⌈log₂(200 m n · spCols)⌉`), accumulates the layer estimates with `RTree.iterate`, and
  searches with `F = (2/m) Σ`. `approxTree_spec`: for every `G`, the failure probability is at most
  `m (1/(200m) + 1/(200m)) = 1/100` (`RTree.iterate_failure_le`).
- `ApproxNative.lean`: `approxAlg = compileProductAlg (randomizedAlg approxTree)`;
  `budget_le`: `approxBudget · 12 productBits ≤ 2^83 (⌊√n⌋ + 1) logP^5` for `n ≥ 2`;
  `approxCuts_upper` with `C = 2^84`, `d = 5` and success `99/100`. The plan's budget targets
  (`O(m k L³)` for hashing and `O(m (1 + n/k) L⁴)` for the spectral phase, in native queries)
  become `O(√n L⁵)` here: the spectral program spends `O(L³)` products per column (`O(L)` power
  steps of `O(L²)` bits each), times `O(√n)` columns, `O(L)` layers and `O(L)` native queries per
  product.

## Formalization notes: the end-to-end `Target`

- `Quantum/Sequential.lean` (generic): `seqAlg A q₁ B q₂ T h₀` runs `A` in one bank of the pair
  compiler (`pairRoutine`); a free unitary (`bankCtrl` with `swapRefl`) then exchanges, in the
  second bank, a fixed blank vector with the initial vector of the sector `h` of the selection
  workspace `Σ h, CtrlWork ι (W₂ h)`, where `h` is `A`'s readout of the first bank's basis state;
  the second bank runs `selectPadded B q₂ T`. Nothing is measured before the end.
  `seqAlg_prob`: after `q₁ + T` queries, `Pr[o] = Σ_h Pr_A[h] · Pr_{B h}[o]` (the components of
  the first bank with different readouts are orthogonal, `qProb_sum_prodState`);
  `le_successProbOn_seqAlg` gives the success bound `p_A · p_B`.
- `Endpoint.lean`: `A` is the second deliverable (`approxCuts_explicit`, `2^84 √n L⁵` queries),
  `B H` the first deliverable for `H.toWeighted` (`exactFromApprox_explicit`,
  `(8192 · 83329 + 1) √n L³` queries), `T` the largest of their budgets over all capacity graphs.
  `weightedGlobalMinCut_explicit`: `q ≤ (2^84 + 8192 · 83329 + 1) √n L⁵`, success at least
  `(99/100)(9/10) = 891/1000`, so error at most `11/100`; `weightedGlobalMinCut_upper : Target`;
  `weightedGlobalMinCut_complexity` is the `quantumComplexity` corollary from the same witness.
- Query accounting, as in the plan's integration paragraph: the final native value query is part
  of each search branch's budget `q₂(H)` (the exact search of the first deliverable ends with it),
  so `q₁ + max_H q₂(H)` counts it once and the composition adds no further query.

