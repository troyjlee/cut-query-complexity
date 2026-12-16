# Lean plan for randomized Gomory–Hu trees below the Kenneth-Mordoch–Krauthgamer bound

Formalize the headline theorems of two research notes in `SPARSIFIER/`:

- **[RAP]** *Randomized all-pairs minimum cut: an exact Gomory–Hu tree in $O(n^{3/2})$ cut queries* (`randomized-all-pairs-mincut.tex`), Theorem 1.
- **[LS]** *A logarithmic saving for exact all-pairs minimum cut* (`sub-three-halves-all-pairs-mincut.tex`), Theorem 1: $O_c(n^{3/2}/L)$ queries for one prescribed pair and $O_c(n^{3/2}/L^{1/5})$ for an exact Gomory–Hu tree, where $L=\log(2n)$.

Both are randomized, with success probability at least $1-n^{-c}$, on simple undirected graphs. Before M1, the randomized all-pairs endpoint was `AllPairs.allPairsProgram_spec` at $O(n^{3/2}\log^2 n)$ [KK26, Thm. 1.2]; M1 improves it to $O_\sigma(n^{3/2})$. The deterministic endpoint `UnitAllPairsMinCut.deterministic_gomoryHu_three_halves` is $O(n^{3/2}\sqrt{\log n})$. [Coverage](COVERAGE.md) · [KK26 formalization](ALL_PAIRS_FORMALIZATION.md) · [Deterministic all-pairs plan](DETERMINISTIC_ALL_PAIRS_MINCUT_PLAN.md)

The work splits into five milestones. M1 proves [RAP] and is mostly assembly of existing parts. M2–M5 prove [LS]; M2 and M3 are self-contained combinatorial lemmas.

| Milestone | Result | Main new content |
| --- | --- | --- |
| M1 | [RAP] Thm. 1: $O_\sigma(n^{3/2})$ Gomory–Hu tree | a sparsifier-based core replacing the deterministic rounds |
| M2 | [LS] Lemma 2: decode an interblock graph from a family of $e^{O(n^{3/2})}$ candidates in $O(n^{3/2}/L)$ queries | bilinear anticoncentration, a separating test list by the probabilistic method |
| M3 | [LS] Lemma 3: two families with $e^{O(n^{3/2})}$ members | one generating-function count for all three families |
| M4 | [LS] Thm. 1, one pair: $O_\sigma(n^{3/2}/L)$ | near-minimum family, the flow-path lemma, shaving, decoding |
| M5 | [LS] Thm. 1, all pairs: $O_\sigma(n^{3/2}/L^{1/5})$ | the companion's Theorem 7 construction, groups, $h-1$ adaptive calls, tree assembly |

## Public theorems

The following targets elaborate at revision `183b247` with Lean `4.35.0-rc2`. The budget index of `RTree` already caps every run on every oracle; the first conjunct restates the cap as `allPairsProgram_spec` does. The failure bound in M1 is the KK26 endpoint's bound, which makes the two directly comparable.

```lean
import CutQueryComplexity.AllPairs.Main
import CutQueryComplexity.GHReduction.Specification

open CutQueryComplexity

/-- [RAP] Theorem 1. -/
def RandomizedGomoryHuTarget : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ σ : ℝ, 0 ≤ σ →
    ∃ q : ℕ, (q : ℝ) ≤ C * (σ + 1) * (n : ℝ) ^ (3 / 2 : ℝ) ∧
      ∃ R : RTree (Finset (Fin n)) ℝ (Option (GHReduction.CutTree (Fin n))) q,
        (∀ (oracle : Finset (Fin n) → ℝ) (out : Option (GHReduction.CutTree (Fin n)) × ℕ),
          out ∈ (RTree.run oracle R).support → out.2 ≤ q) ∧
        ∀ G : WeightedGraph (Fin n), AllPairsAudit.Unweighted G →
          Probability.mass (R.eval G.cut)
              (fun o => ¬∃ T, o = some T ∧ GHReduction.IsGomoryHuTree G T) ≤
            ENNReal.ofReal ((6 * (n : ℝ) + 2) ^ (-σ))

/-- [LS] Theorem 1, one prescribed pair. -/
def SinglePairSavingTarget : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ σ : ℝ, 0 ≤ σ → ∀ s t : Fin n, s ≠ t →
    ∃ q : ℕ, (q : ℝ) ≤ C * (σ + 1) * (n : ℝ) ^ (3 / 2 : ℝ) / Real.log (2 * n) ∧
      ∃ R : RTree (Finset (Fin n)) ℝ (Option (Finset (Fin n))) q,
        (∀ (oracle : Finset (Fin n) → ℝ) (out : Option (Finset (Fin n)) × ℕ),
          out ∈ (RTree.run oracle R).support → out.2 ≤ q) ∧
        ∀ G : WeightedGraph (Fin n), AllPairsAudit.Unweighted G →
          Probability.mass (R.eval G.cut)
              (fun o => ¬∃ S, o = some S ∧ IsSTMinCut G s t S) ≤
            ENNReal.ofReal ((n : ℝ) ^ (-σ))

/-- [LS] Theorem 1, all pairs. -/
def AllPairsSavingTarget : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ σ : ℝ, 0 ≤ σ →
    ∃ q : ℕ, (q : ℝ) ≤ C * (σ + 1) * (n : ℝ) ^ (3 / 2 : ℝ) /
        Real.log (2 * n) ^ (1 / 5 : ℝ) ∧
      ∃ R : RTree (Finset (Fin n)) ℝ (Option (GHReduction.CutTree (Fin n))) q,
        (∀ (oracle : Finset (Fin n) → ℝ) (out : Option (GHReduction.CutTree (Fin n)) × ℕ),
          out ∈ (RTree.run oracle R).support → out.2 ≤ q) ∧
        ∀ G : WeightedGraph (Fin n), AllPairsAudit.Unweighted G →
          Probability.mass (R.eval G.cut)
              (fun o => ¬∃ T, o = some T ∧ GHReduction.IsGomoryHuTree G T) ≤
            ENNReal.ofReal ((n : ℝ) ^ (-σ))
```

One public program serves every input of size $n$, and the constant $C$ does not depend on $\sigma$. `IsGomoryHuTree` with `pathShore_minimum_of_bottleneck` gives the any-tie guarantee of both notes. In each target the only randomness is one cut sparsifier drawn at the start; everything after it is a deterministic `DTree` in the explicit sparsifier. Export `RandomizedAllPairs.randomized_gomoryHu_three_halves`, `AllPairsSaving.singlePair_saving` and `AllPairsSaving.gomoryHu_saving`.

## M1. [RAP] Theorem 1

**Status (2026-12-16).** Proved: `RandomizedAllPairs.randomizedGomoryHuTarget`, the unfolded `randomized_gomoryHu_three_halves` with $C=2^{100}$, and the answer-table form `randomized_allPairs_three_halves`. Standard axioms only.

**Modules** `RandomizedAllPairs/{Core,Budget,Endpoint}.lean`. The deterministic program factors as `core_spec` (an explicit block star `star G p` with `PreservesFriendly G p`) followed by `treeOfStar`. M1 keeps the tail unchanged and replaces the core by one built from a random sparsifier.

1. **Padding and sparsifier.** Work on `Padded V`, $N=3n$, with `paddedQuery` substitution. Draw `AllPairs.initialSparsifier (Padded V) σ`. On success it gives $K$ with $\tfrac12c_G\le c_K\le\tfrac32c_G$; put $H=2K$, so $c_G\le c_H\le3c_G$ ([RAP] p. 1 with the accuracy-$1/2$ sparsifier). The failure bound is `initialSparsifier_failure`, and `baseB (Padded V) = 6n+2`. [Sparsifier](../CutQueryComplexity/AllPairs/Main.lean)
2. **One friendly pass (partition and shaving).** Run `UnitAllPairsMinCut.friendlyPass id H 3` ($4N$ queries, `friendlyPass_cost`). `doubled_quality` gives `Quality G id H 3` from the accuracy-$1/2$ sparsifier, and the identity map preserves every friendly cut (`preservesFriendly_id`). `friendlyPass_spec` then gives a map $p$ with `PreservesFriendly G p` and an ordered boundary of at most $218\,N\,\mathtt{passT}(N,3)$, where $\mathtt{passT}(N,3)=1+\lfloor\sqrt{6N}\rfloor\le4\,\mathtt{sqB}\,N$ (`passT_three_le`). This is [RAP]'s splitting and shaving with the library's thresholds: friendly cuts of value at most $2N$ (the threshold of `PreservesFriendly`) instead of $N-1$, and the library's leaf and shaving constants instead of $12t$ and $d/12$. Only constants change. The deterministic program calls the same pass in every round of its schedule, at quality $1+2s$ on a routed graph; here one call at quality $3$ on the sparsifier suffices. `friendlyPass` is `leafMap` at $(t,\theta)=(\mathtt{passT}(N,3),\,6N)$ followed by shaving at $\tau=t$ from validated degree and boundary queries. [Friendly pass](../CutQueryComplexity/UnitAllPairsMinCut/FriendlyPartition.lean)
3. *(merged into step 2.)* The earlier draft ran `UnitGlobalMinCut.leafMap` and `AllPairs.shaveProgram` separately; `friendlyPass` packages exactly these two steps with the boundary bound already proved.
4. **Recovery.** Run `UnitAllPairsMinCut.recoverProg p (sqB N)`. Each row is decoded from the fixed sparse family of `lem_counts_ii`, at most $K\max(e_v,t)$ tests for $D\ge N^{1/4}$, so the note's existence argument for a separating matrix is already a library lemma. `recoverProg_eval` returns `G.residual p` and the degrees, hence `star G p`. `recoverProg_cost` needs an ordered boundary of at most $2\cdot\mathtt{KK}(N)\cdot2^{80}$, where $\mathtt{KK}(N)=N\cdot\mathtt{sqB}\,N$; step 3 gives this with a large margin. [Recovery](../CutQueryComplexity/UnitAllPairsMinCut/Recovery.lean) · [Bounded counts](../CutQueryComplexity/Recovery/BoundedCounts.lean)
5. **Public cap.** Compile the friendly pass and recovery to a `DTree` at the public cap $\mathtt{coreCap}\,N=4N+\mathtt{finalCap}\,N$ (`coreTree`, `Comp.toDTree`), as `UnitAllPairsMinCut.program` does. On honest inputs with a good sparsifier the run stays below the cap (`coreComp_spec`). On any other oracle, including a failed sparsifier, truncation keeps the cap; this replaces [RAP]'s explicit check $\sum_ve_v\le174Nt$.
6. **Endpoint.** Bind the sparsifier to the deterministic core with `RTree.ofDeterministic`, as `minDegreeProgram` does, map through `treeOfStar n`, and substitute `paddedQuery`. Correctness is `terminalTree_spec` with `terminalTree_transfer`, verbatim from `UnitAllPairsMinCut.program_correct`. The cost is `sparsifierBudget (Padded V) σ` plus $O(N^{3/2})$. `paramc_half_budget_bounds` gives $O((\sigma+8)N\log^2N)$ for the first term, which is at most $C(\sigma+1)n^{3/2}$.

Expected size: a few hundred lines. No new combinatorics.

## M2. [LS] Lemma 2: decoding an interblock graph

**Status (2026-12-16).** Proved: `InterblockDecode.interblock_decode` with $K=2^{14}$, the decoder's correctness `decoder_spec`, and the bilinear bound `level_card_le`. Standard axioms only.

**Modules** `InterblockDecode/{Bilinear,Coloring,Separating,Decode}.lean`. The lemma is stated generally, because M5 uses it again at a different scale:

> There is $K$ such that, for every block map $p : V\to B$ on $n\ge2$ vertices and every finite family $\mathcal F$ of 0/1 graphs with no edge inside a block and $\log|\mathcal F|\le\beta$, one deterministic `DTree` with at most $K(n^{5/4}+\beta/\log(2n))$ queries returns, on every simple graph $G$, either `none` or the interblock graph `G.residual p`, and the latter whenever `G.residual p ∈ ℱ`. Edges inside blocks are arbitrary.

M4 uses $\beta=O(n^{3/2})$, and M5 uses $\beta=O(n\sqrt k\log n)$ with $k\ge\sqrt n$. In both cases $n^{5/4}$ is dominated. A test is a rectangle $e(U,Z)$ with $U$ inside red blocks and $Z$ inside blue blocks (`crossQuery`, three queries), so it never sees in-block edges (`cross_residual`).

1. **Bilinear anticoncentration (replaces the quadratic Littlewood–Offord theorem; decided 2026-12-16).** For an integer matrix $A\in\mathbb Z^{R\times B}$ with $m\ge1$ nonzero entries $A_{\rho(i)\gamma(i)}$ in distinct rows and columns, uniform $U\subseteq R$, $Z\subseteq B$, and any $a$: $\Pr[\sum_{u\in U,z\in Z}A_{uz}=a]\le\min(3/4,\,32\,m^{-1/4})$ (`level_card_le`). Write $w_Z(u)=\sum_{z\in Z}A_{uz}$, so the form is $\sum_{u\in U}w_Z(u)$, and use only Erdős's count: a level set of $\sum_{u\in U}w(u)$ has at most $2^{|R|}/\sqrt{k+1}$ members when $w$ has $k$ nonzero coordinates (`StarContraction2022.Recovery.collision_square_bound`). Let $D=\lfloor\sqrt m\rfloor+1$.
   - **$3/4$.** Pair $Z$ with $Z\cup\{\gamma(i)\}$: their values of $w_Z(\rho(i))$ differ by $A_{\rho(i)\gamma(i)}\ne0$, so one of them halves the count (`collision_card_le_half`).
   - **Heavy rows** (at least $m/4$ matched rows with at least $D$ nonzeros). For each such row $r$, $w_Z(r)=0$ for at most a $1/\sqrt{D+1}$ fraction of $Z$. By Markov, at most a $2/\sqrt{D+1}$ fraction of $Z$ zero half of these rows; every other $Z$ leaves at least $m/8$ nonzero coordinates. Heavy columns: transpose.
   - **Light rows and columns** (otherwise). At least $m/2$ matched indices have a light row and a light column, and each conflicts ($A_{\rho(i)\gamma(j)}\ne0$ or $A_{\rho(j)\gamma(i)}\ne0$) with at most $2D$ others. Greedily take $s\ge m/(2(2D-1))\ge\sqrt m/6$ pairwise non-conflicting indices $S$. Toggling $\gamma(i)$ in $Z$ changes $w_Z(\rho(j))$ only for $j=i$ among $S$, and one of the two states makes it nonzero. Averaging over the $2^s$ toggles $W\subseteq S$, the fraction of $Z$ with fewer than $s/4$ nonzero matched rows is at most the binomial tail $\Pr[|W|>3s/4]\le4/s$, by Chebyshev with $\sum_{W\subseteq S}(s-2|W|)^2=s2^s$.
   The tests are bilinear because $U\subseteq$ red and $Z\subseteq$ blue. [LS] only uses that the collision probability decays polynomially in $r$ (exponent $1/16$ instead of $1/8$ after the cutoff $r>n^{1/4}$), so the constants change and the theorem does not.
2. **Colorings (explicit; `Coloring.lean`).** Number the blocks and write each number in $k$ bits, $n\le2^k<2n$. Coloring $x\subseteq\{0,\dots,k-1\}$ makes a vertex red when $x$ meets its block's code in an odd number of bits (the Hadamard code). Two vertices in different blocks get different colors under exactly half of the $2^k$ colorings (`two_mul_card_split`), so at least a third of the colorings split a quarter of any matching of interblock pairs (`three_mul_card_good`). The tests run $r=\lceil3g/2^k\rceil$ times through all colorings (`rounds`), where $g$ is the number of good tests required in step 3. This replaces [LS]'s random colorings, Chernoff bound and union bound over matchings.
3. **Separating list (`Separating.lean`).** Take a nonzero difference $\Delta$ of two candidates. Either its support has a matching of $s=\lfloor n^{1/4}\rfloor+1$ pairs, or it is covered by fewer than $2s$ vertices (`matching_or_cover`). A list of tests collides on $\Delta$ for at most an $\varepsilon^g$ fraction of the random sides (`bad_card_le`), where $3g\le r2^k$.
   - Small covers: these differences lie in an explicit set of at most $2^n3^{2sn}$ matrices (`smallDiffs`). With $\varepsilon=3/4$ (one support edge) and $g\ge25sn+5$, their bad lists are at most a quarter of all lists.
   - Large matchings: there are at most $|\mathcal F|^2\le e^{2\beta}$ pairs, and $\varepsilon=\min(3/4,32m^{-1/4})\le(2n)^{-1/512}$ for $4m\ge s$ (`per_test_le_exp`). With $g\log(2n)\ge512(2\beta+2)$, their bad lists are at most a quarter of all lists.

   Some list separates every two candidates (`exists_separating`). The decoder fixes one by classical choice from $p$, $\mathcal F$ and $\beta$ (`testList`). No small-$n$ case is needed: the $3/4$ bound covers it.
4. **Decoder (`Decode.lean`).** Take the first candidate consistent with the answers. Certify it with $2n$ rectangle counts: the edges from each vertex to the other blocks and to the candidate's neighbors, both compared with the candidate's degree. On a simple graph the checks pass exactly for the true interblock graph (`certify_sound`, `certify_complete`). The total is $3r2^k+6n\le9g+12n\le2^{14}(n^{5/4}+\beta/\log 2n)$ queries (`decoder_budget_le`).

## M3. [LS] Lemma 3: counting

**Status (2026-12-16).** Proved: `InterblockDecode.encode_count` with $C=14$, and `InterblockDecode.graphFamily_spec`, the candidate family for M2. Standard axioms only.

**Module** `InterblockDecode/Encode.lean`. A graph is a set of non-diagonal pairs `Finset (Sym2 V)`. The families are `orderFamily V Λ`, `blockFamily p M`, `smallFamily V M` and their union `unionFamily p M` (at $\Lambda=n^2$ and $8n$ edges per block). For $n\ge1$, every finite block map $p$ and every $M$, `encode_count` gives $\log|\cdot|\le14n^{3/2}$ for the first two and $\le14(n^{3/2}+M\log 2n)$ for the union. [LS]'s "$O(n^{7/5})$ arbitrary edges" is the term $M\log 2n$ before substituting $M=O(n^{7/5})$. The families are irreducible, with `_eq` lemmas, so concrete instances never evaluate them.

All three bounds come from one generating-function count, `card_filter_sum_le`: for $a\ge0$, at most $\exp(a\Lambda+\sum_{e\in S}e^{-a\ell(e)})$ subsets of $S$ have total length at most $\Lambda$ (`Finset.prod_one_add` over the powerset).

1. **Order family.** Take the union over the $n!$ orders. For each order, $\sum_{\text{pairs}}e^{-a\cdot\mathrm{len}}\le2n(1+1/a)$, by geometric sums on each side of each point (`sum_exp_len_le`). With $a=n^{-1/2}$, $\log|\cdot|\le\log n!+5n^{3/2}\le7n^{3/2}$ (`log_card_orderFamily_le`).
2. **Block family.** Splitting an edge set by blocks is injective, so the count is at most a product over blocks (`card_blockFamily_le`). A block of $b$ vertices has at most $b^2$ pairs. With $e^{-a}=t$ and $0<t\le1$, at most $\exp(M\log t^{-1}+t|S|)$ subsets of $S$ have at most $M$ elements. The block contributes at most $2\sqrt M\,b$ (`log_card_small_le`): for $M=0$ its only member is $\emptyset$; otherwise take $t=1$ if $b^2\le M$ and $t=\sqrt M/b$ if $b^2>M$. This replaces [LS]'s binomial-sum case split. The total is $2\sqrt Mn\le6n^{3/2}$ at $M=8n$.
3. **Further edges.** $\log|\cdot|\le2M\log 2n+1$ (`log_card_smallFamily_le`): if there are no pairs ($n=1$) the only member is $\emptyset$; otherwise take $t=1/|\text{pairs}|$.
4. **Candidate family for M2.** `graphFamily p q M` restricts each union to the pairs between different blocks of the refined map $q$, as 0/1 graphs (`ofEdges`). `graphFamily_spec` gives the three facts M4 needs. Members have no edge inside a $q$-block, which is M2's hypothesis. The log count is at most $14(n^{3/2}+M\log 2n)$. And `G.residual q` is a member whenever the $q$-interblock edges of $G$ are covered by a union $A\cup D\cup R\subseteq$ `edgesOf G` of members of the three families. The endpoint checks compose this with `interblock_decode`.

## M4. [LS] Theorem 1, one pair

**Status (2026-12-17).** Proved: `AllPairsSaving.singlePairSavingTarget`, the unfolded `singlePair_saving` with $C=2^{60}$, and the deterministic statement `pairTree_spec` with $C=2^{25}$, which M5 calls. Standard axioms only.

**Modules** `AllPairsSaving/{Walk,NearMin,PathCount,Shave,SinglePair,SinglePairEndpoint}.lean`. Write $L=\log 2n$. The parameters are $\varepsilon=1/(L^2+4)$, $t_0=\lceil\sqrt n/L\rceil$, $M=\lceil72\varepsilon n^2/t_0+4t_0n\rceil$ and $\beta=14(n^{3/2}+ML)$ (`pairEps`, `pairT`, `pairM`, `pairBeta`). The plan's earlier choice $\varepsilon=n^{-1/5}$, $t_0=n^{2/5}$ gives the same bound. The choice here makes the shaving term $4t_0n$ and the near-minimum term $72\varepsilon n^2/t_0$ both $O(n^{3/2}/L)$ directly, and keeps the sparsifier at $O((\sigma+1)nL^6)$. The deterministic part is one public `DTree`, `pairTree H s t`, built from an explicit graph $H$. If $G$ is simple and $(1-\varepsilon)c_G\le c_H\le(1+\varepsilon)c_G$ (no support condition), it returns a minimum $s$–$t$ shore of $G$ (`pairTree_correct`, `pairTree_spec`; for a cut sparsifier, `pairTree_correct_of_sparsifier`). It uses no randomness of its own. It returns the shore only; its value is one more query.

1. **Near-minimum family** (offline; `NearMin.lean`). `nearMin H s t ε` is the set of $s$–$t$ shores $S$ with $(1-\varepsilon)c_H(S)\le(1+\varepsilon)c_H(T)$ for every $s$–$t$ shore $T$. It contains every minimum $s$–$t$ shore of $G$ (`mem_nearMin_of_min`), and each member costs at most $(1+8\varepsilon)\lambda$ in $G$ for $\varepsilon\le1/4$ (`cut_le_of_mem_nearMin`). `exists_refinement` selects $m\le n/t_0$ members so that every member has a side of at most $t_0$ vertices in every block: while some member splits a block with more than $t_0$ vertices on both sides, add it. Each addition lowers the potential $\sum_W\max(|W|-t_0,0)\le n$ by at least $t_0$. The blocks are indexed by membership vectors (`key sel : V → Finset (Finset V)`).
2. **Path lemma** (`Walk.lean`, `PathCount.lean`). `exists_unitFlow` takes an acyclic integral maximum flow of value $k=\lambda$ from `exists_acyclic_integral_of_cut_lower`, with arc values in $\{-1,0,1\}$ and a topological order of its positive arcs (`UnitFlow`). Conservation alone gives:
   - $c_G(S)=\mathrm{idle}(S)+k+2\,\mathrm{posIn}(S)$ for every $s$–$t$ shore (`cut_shore`);
   - the order bound: in the topological order every prefix is left by at most $k$ positive arcs, so the flow edges lie in M3's order family (`flowEdges_mem_orderFamily`).

   The block bound $\sum_W\max(c_G(W)-2k,0)\le2\sum_{S\in\mathrm{sel}}(c_G(S)-k)$ (`block_excess`) needs paths. `visit_excess` inducts on $k$: it extracts one unit path (`exists_path`), subtracts it (`unitFlow_sub_path`), and applies the list lemma `visits_excess_le` to the path's membership-vector walk. The list lemma says that the extra entries into a block are at most twice the coordinates switched on along the walk; its proof erases a loop until the walk is simple. The idle edges between blocks number at most $\sum_S\mathrm{idle}(S)$ (`card_idle_cross_le`).
3. **Shaving** (`Shave.lean`). `stats p` measures $d(v)$ and $e_v=d_{\overline{W_v}}(v)$ with $3n$ queries ($\{v\}$, $W_v$, $W_v\setminus v$; `stats_eval`). The program does not trust the replies: `checkedStats p` keeps them only if every $d(v)\le n-1$ and $e_v\le d(v)$ are natural numbers with $e_v\le|\overline{W_v}|$ and $d(v)-e_v\le|W_v\setminus v|$, and otherwise uses the public default $d=e=0$ (`guardStats_valid`). These checks are per vertex: passing them does not mean one simple graph realizes all the counts, and the proofs do not need that. On a simple graph the replies always pass (`checkedStats_eval`). A vertex is kept if $4t_0<d(v)$ and $4e_v\le d(v)$ (`Keep`). `refineMap` sends the kept vertices of each old block to one representative and every other vertex to itself. An old block $W$ exposes at most $4t_0|W|+4c_G(W)$ edges with a removed endpoint (`card_exposed_le`).
4. **Membership in the M3 family** (`residual_mem_graphFamily`). Let $k\le n$ and $9\sum_S(c_G(S)-k)+4t_0n\le M$. The refined interblock graph is covered by three edge sets:
   - the flow edges (family 1);
   - up to $8n$ exposed edges per old block (family 2);
   - the rest: the idle edges between old blocks and the exposed edges beyond $8n$ per block. There are at most $\sum_S(c_G(S)-k)+\sum_W(4t_0|W|+4\max(c_G(W)-2k,0))\le M$ of them.

   `pairTree_correct` bounds $\sum_S(c_G(S)-k)\le m\cdot8\varepsilon n\le8\varepsilon n^2/t_0$, so $M$ suffices. M2's decoder then returns $G$`.residual q` (`decoder_spec`).
5. **Star** (`SinglePair.lean`). Take $S^*$`= terminalShore G s t`, a chosen minimum shore (any would do), which lies in $\mathcal C$. A kept nonterminal has more than $t_0$ neighbors on its own side inside its old block, since moving it cannot lower the cut (`own_side_card`). So every refined block has a side of at most one vertex on $S^*$ (`thin`). Such a shore lifts to the block star at equal cost when a proxy is put inside exactly if at least two block vertices are (`thinLift`, `star_cut_thinLift`). With `star_cut_dominates`, the star's minimum restricts to a minimum cut of $G$ (`star_min_of_thin`). The answer is computed offline from `publicStar q R d` (`publicStar_correct`).
6. **Budget and endpoint** (`SinglePairEndpoint.lean`). The deterministic budget is $3n+\mathtt{decBudget}\le3n+2^{14}(n^{5/4}+\beta/L)\le2^{25}n^{3/2}/L$, using $L\le5n^{1/4}$ (`pairBudget_le`). The sparsifier is `sparsify` at accuracy $\varepsilon$ and confidence $\sigma$. Its cap is at most $(L^2+4)^2/4$ times the accuracy-$1/2$ cap plus one (`capQ_scale_le`), that is $O((\sigma+1)nL^6)\le2^{54}(\sigma+1)n^{3/2}/L$ with $L^7\le15^7\sqrt n$ (`pairSparsifierBudget_le`). `singlePairProgram` binds the sparsifier to `pairTree`. It fails only when the sparsifier does, with probability at most $(2n+2)^{-\sigma}\le n^{-\sigma}$ (`singlePairProgram_failure`).

## M5. [LS] Theorem 1, all pairs

**Status (2026-12-17).** Proved: `AllPairsSaving.allPairsSavingTarget`, the unfolded `gomoryHu_saving` with $C=2^{60}$, and the deterministic statements `allPairsTree_correct` (the guarded program compiled with `Prog.toDTree`), `allPairsComp_correct` and `allPairsComp_cost` (cap `allCap`, at most $2^{35}n^{3/2}/L^{1/5}$ by `allCap_le`). Standard axioms only.

**Modules** `AllPairsSaving/{Assembly,GroupCalls,StarStage,UpperTable,Groups,Program,AllPairsEndpoint}.lean`. Write $L=\log 2n$ and $\varepsilon=1/(L^2+4)$. The only randomness is M4's sparsifier `pairSparsifier`; on success it gives $H$ with $(1-\varepsilon)c_G\le c_H\le(1+\varepsilon)c_G$. The rest is one public computation `allPairsComp H`. Every raw reply is checked first (`checkedComp`, with `UnitSTMinCut.Guard.guard`: a reply that is not an integer in $[0,|X||X^c|]$ gives the public default `none`; on a simple graph nothing changes). The guarded program is read as a `Prog` and compiled once with `Prog.toDTree` at the public cap into the `DTree` `allPairsTree H` (`allPairsTree_correct`). The parameters are $k=\max(2,\lceil n/L^{2/5}\rceil)$, $z=\max(1,\lfloor k/4\rfloor)$, $w=6(k+3)$, $\theta=18(k+3)=3w$, $t=1+\lfloor\sqrt\theta\rfloor$, $M=218\cdot3n\cdot t$ and $\beta=14((3n)^{3/2}+M\log6n)$ (`apK`, `apZ`, `apW`, `apTheta`, `apT`, `apM`, `apBeta`).

1. **Sparsifier and padding** (`Program.lean`). $H'=H/(1-\varepsilon)$ has $c_G\le c_{H'}\le3c_G$ (`scaledSparsifier_quality`). The triangle padding of `AllPairs.Padding` is used, not a four-clique padding; the padded $H'$ has quality 3 on the padded graph (`padded_quality`). Each padded query costs one query (`padSubst`, `padSubst_eval`, `padSubst_cost`).
2. **The star below the threshold $w$** (`StarStage.lean`, [RAP] Theorem 7 as used in [LS]). `wPass` is M1's friendly pass at a general threshold: the leaves `leafMap id H t θ`, validated degrees and leaf boundaries ($4N$ queries), and shaving at $\tau=t$. `wPass_spec`: the block map respects every friendly shore of value at most $w$ (`PreservesFriendlyUpTo`), and its boundary is at most $218Nt$. `starStage` then runs M2's decoder against M3's family `graphFamily q q M`, with every interblock edge in the small part (`card_cross_edges_le`), and $N$ validated degrees. If $N\ge2$, $M\ge218Nt$ and $\beta\ge14(N^{3/2}+M\log2N)$, on a simple graph it returns `star G q` (`starStage_spec`); on every oracle it makes at most $5N+\mathtt{decBudget}$ queries (`starStage_cost`).
3. **Upper table and fixed cuts** (`UpperTable.lean`). `upperTable K` takes an offline minimum shore of $K$ between the copies of $x$ and $y$, restricted to $V$, with its $K$-value. For $K=\mathtt{star}\,G_{pad}\,q$ the shores separate and cost at most the value (`upperTable_ok`). An entry is exact if some minimum shore costs at most $w$ (`upperTable_exact_of_le`). The **fixed-cut property** is `fixed_cut`: each particular minimum shore $S$ that leaves $x$ at most $k$ neighbours inside, or $y$ at most $k$ outside, lifts at equal cost when $6(k+2)\le w$: some star shore has original part `triangleLift S` and cost $c_G(S)$. The shore is not shrunk. Orient it toward the qualifying terminal (if only $y$ qualifies, pass to $S^c$ with the terminals exchanged, `FixedAt.of_compl`), so the source has at most $k+2$ neighbours on its own side of the triangle lift. On the triangle lift every original nonterminal crosses with at most half its input degree and gains two own-side neighbours, and triangle vertices cross with nothing (`padded_margin`). If the source is unfriendly, move it across the cut: the lift without it is friendly (`padded_erase_friendly`), costs at most $2(k+2)\le w$, and `star_cut_lift_insert` restores the source (`fixedAt_of_unfriendly`). If the source is friendly, its padded degree, and hence the cut, is at most $6(k+2)\le w$; if the sink is then unfriendly, move the sink across instead (on the complement), which lowers the cost below $w$; if both are friendly, the lift is friendly and respected (`fixedAt_of_own`). Hence the entry is exact (`upperTable_exact_of_own`). The triangle margin replaces the four-clique padding of the earlier plan; for a general graph of minimum degree two the property can fail for the supplied shore.
4. **Groups** (`Groups.lean`). `groupStats` makes $4n$ validated degree and outside-degree queries on the leaves `leafMap id H' z (3n)`. A vertex is high if $w<d(v)+2$. A high vertex with more than $z$ neighbours outside its leaf is its own group; the other high vertices are grouped by leaf (`groupsOf`). On a simple graph there are at most `groupCap n z` $=\lfloor6n^2/(z+1)^2\rfloor+\lfloor n/(z+1)\rfloor+1$ groups (`card_groupsOf_le`, for leaf threshold at most $3n$; the group property needs at least $3n$, and the program uses exactly $3n$). The group property is `groupInv_groupsOf`: for every pair of high vertices whose upper entry is not exact, every minimum shore respects every group. By the fixed-cut property, each member of a non-exceptional group has more than $k-z\ge z$ own-side neighbours in its leaf (exceptional singletons are respected by every shore), and a leaf has a side of at most $z$ vertices on such a shore (`leaf_side_small`, with $c_{H'}\le3\lambda\le3n$).
5. **Lemma 5** (`GroupCalls.lean`). `groupSolve` is a `Comp`. It picks a cross-group pair $(a,b)$ with the largest upper value and calls `pairTree H a b` (embedded by `ofTree`), plus one value query. If the upper value is at most $q$, it merges the two groups. Otherwise it splits along the returned shore $S$ and answers the cross pairs by $\min\{\lambda(x,a),q,\lambda(b,y)\}$ with witnesses $X\cap S$, $S$, $(Y\cap S^c)^c$ (`crossAnswer_exact`, by `uncross`). `groupSolve_cost`: at most $(h-1)(Q+1)$ queries on every oracle. `groupSolve_correct`: every pair of terminals is answered exactly. The program checks $h\le\mathtt{groupCap}$ before the calls.
6. **Tree assembly** (`Assembly.lean`). `exists_tableTree` runs the Gomory–Hu recursion on a table. For every table there is one Steiner cut tree that serves every graph for which the table is exact. The children's tables are uncrossed with the split shore (`childShore_exact`), and the tree is joined with `joinSteinerTrees_correct`. `tableTree` chooses it offline, and `tableTree_spec` makes it a Gomory–Hu tree of $G$. The library's `exists_terminalTree` is not used for the recursion, because it needs minimum cuts of contracted explicit graphs; it only supplies a dummy tree (on the zero graph) when a table entry does not separate its endpoints, in which case the table is exact for no graph.
7. **Budget and endpoint** (`AllPairsEndpoint.lean`). Write $\ell=L^{1/5}$ and $w_4=n^{1/4}$. Then $k\le n/\ell^2+3$, $t\le5\sqrt n/\ell+12$ (`apT_le`) and $\mathtt{groupCap}-1\le100\ell^4$ (`groupCap_le`). The decoder costs $2^{14}(N^{5/4}+\beta/\log2N)$ with $M\le43000\,n^{3/2}/\ell$. The group calls cost at most $100\ell^4(2^{25}n^{3/2}/L+1)$. In total `allCap_le` gives $2^{35}n^{3/2}/\ell$ for every $n\ge2$, so no small-$n$ fallback is needed. With the sparsifier, `allBudget_le` gives $2^{60}(\sigma+1)n^{3/2}/\ell$. `allPairsProgram_failure`: failure at most $(2n+2)^{-\sigma}\le n^{-\sigma}$.

## Deviations from the notes

All of these change only constants or proofs, never the statements.

- **M1.** The library thresholds are used: friendly cuts of value at most $2N$, and the shaving constants $60\tau$ and $1/24$. Row recovery reuses the library's separating family, decoder and size bound (`lem_counts_ii`, `UnitAllPairsMinCut.recoverProg`) instead of [RAP]'s own separating matrix. Both are deterministic: [RAP] samples rows only to show that a separating matrix exists, then fixes one by exhaustive search. DTree truncation replaces the explicit $\sum_ve_v$ check.
- **M2.** An elementary bilinear bound $O(m^{-1/4})$ replaces the quadratic Littlewood–Offord theorem of Kwan and Sauermann [KS, Thm. 1.1] (decided 2026-12-16). This is valid because the tests are bilinear, and only polynomial decay is used. The notes could cite or include this argument instead. The colorings are explicit (a Hadamard code on block numbers) instead of random with a Chernoff bound and a union bound over matchings. The certificate's $O(n)$ queries are absorbed into $K$.
- **M3.** The block family's bound uses the generating-function count with $t=\sqrt M/b$ instead of [LS]'s binomial sum with the trivial bound below $\binom b2\le16n$; the constant is $C=14$.
- **M5.** [LS] cites the star construction and the fixed-cut property from [RAP] Theorem 7 and pads with private four-cliques. The formalization pads with triangles, not four-cliques, and takes the star of the padded graph; the fixed-cut property is proved on the padded graph, where each terminal's own side gains two triangle neighbours (threshold $6(k+2)\le w=6(k+3)$). All interblock edges of the star stage go into M3's small part ($M=218\cdot3n\cdot t$), not the order and block parts. A vertex is high when its padded degree $d(v)+2$ exceeds $w$. The group leaves use threshold $3n$ and minimum side $z$ as planned, and $k=\max(2,\lceil n/L^{2/5}\rceil)$. Lemma 5 follows the note (largest cross upper value, merge when $p(a,b)\le q$, which is the note's $q=p(a,b)$); each call returns only a shore, and its value is one more query, so the bound is $(h-1)(Q+1)$. The construction needs no small-$n$ case: the bound holds for every $n\ge2$. The tree assembly is the Gomory–Hu recursion on the exact table (split along a table shore, uncross the children's shores with it by submodularity, join), in place of bag splitting with submodular and posimodular rounding of earlier branches; both use only the table.
- **M4.** The parameters are $\varepsilon=1/(L^2+4)$ and $t_0=\lceil\sqrt n/L\rceil$ instead of $n^{-1/5}$ and $n^{2/5}$. The near-minimum family is defined by $(1-\varepsilon)c_H(S)\le(1+\varepsilon)c_H(T)$ for all $T$, which is the note's condition without $\mu$. The path lemma uses one unit path at a time: induction on the flow value, with loop erasure on each path's membership-vector walk. A fixed decomposition into $g$ paths is not used. The shaving thresholds are the note's ($4t_0$, $1/4$). The bound on exposed edges is $4t_0|W|+4c_G(W)$, combined with $\max(c_G(W)-2k,0)$ through $k\le n$.

## References

- [KK26] Y. Kenneth-Mordoch and R. Krauthgamer. Faster all-pairs minimum cut: bypassing exact max-flow. STOC 2026; [arXiv:2511.10036](https://arxiv.org/abs/2511.10036).
- [KS] M. Kwan and L. Sauermann. Resolution of the quadratic Littlewood–Offord problem; [arXiv:2312.13826](https://arxiv.org/abs/2312.13826).
- [RSW] A. Rubinstein, T. Schramm and S. M. Weinberg. Computing exact minimum cuts without knowing the graph. ITCS 2018; [arXiv:1711.03165](https://arxiv.org/abs/1711.03165).
