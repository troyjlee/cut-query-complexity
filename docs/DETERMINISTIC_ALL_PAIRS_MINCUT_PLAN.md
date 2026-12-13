# Lean plan for deterministic all-pairs minimum cuts in simple graphs

Formalize the all-pairs assertion of Theorem 2 in *Deterministic cut sparsification across the full distortion range*, section 9 of `SPARSIFIER/inverse-distortion-tradeoff.tex`. For a simple undirected graph on $n\ge 2$ vertices, construct a Gomory–Hu tree on the **original vertex set** using $O(n^{3/2}\sqrt L)$ deterministic cut queries, where $L=\lceil\log_2(2n)\rceil$. For any two distinct vertices, deleting **any** least-weight edge of their tree path must give a minimum separating shore in the input graph, with cut value equal to the edge weight.

The current deterministic all-pairs endpoint is `DeterministicAPMCExpansion.Pruning.deterministic_allPairs` at $O(n^{5/3}\log^5 n)$. The global minimum-cut formalization already supplies the splitting and shaving lemmas. The main new query algorithm recovers selected neighbor ranks simultaneously across disjoint intervals in each row. This plan uses the library’s bounded-count and sparse binary decoders for that step and for final recovery. [Coverage](COVERAGE.md) · [Global minimum-cut formalization](DETERMINISTIC_GLOBAL_MINCUT_PLAN.md) · [Earlier all-pairs formalization](ALL_PAIRS_FORMALIZATION.md)

## Public theorem

Use `UnitAllPairsMinCut` for the proposed modules. The following target elaborates at revision `d5ec12c37ee2` with Lean `4.35.0-rc2`.

```lean
import CutQueryComplexity.AllPairs.Padding
import CutQueryComplexity.AllPairs.Representation
import CutQueryComplexity.GHReduction.SteinerTree

open CutQueryComplexity

def DeterministicAllPairsTarget : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    ∃ q : ℕ, (q : ℝ) ≤ C * (n : ℝ) ^ (3 / 2 : ℝ) *
        Real.sqrt (Nat.clog 2 (2 * n) : ℝ) ∧
      ∃ D : DTree (Finset (Fin n)) ℝ (Option (GHReduction.CutTree (Fin n))) q,
        (∀ read, D.cost read ≤ q) ∧
        ∀ G : WeightedGraph (Fin n), AllPairsAudit.Unweighted G →
          ∃ T, D.eval G.cut = some T ∧ GHReduction.IsGomoryHuTree G T
```

The order of quantifiers gives one public tree for every input of size $n$. `IsGomoryHuTree` certifies the fundamental shore of every child–parent edge. `pathShore_minimum_of_bottleneck` gives the any-tie guarantee, and `cutTreeAnswer_correct` gives an `AllPairs.allPairsGood` answer table by a zero-query map. Export `program_correct`, `program_cost` and `deterministic_gomoryHu_three_halves`, with the table as a corollary. [Tree specification](../CutQueryComplexity/GHReduction/Specification.lean) · [Path and answer theorems](../CutQueryComplexity/GHReduction/CutTree.lean) · [Existing answer interface](../CutQueryComplexity/AllPairs/Representation.lean)

## 1. Recover a tree on the original terminals

**Proposed module** `TerminalTree.lean`. Prove a pure existence theorem for an explicit weighted graph $H$ on $W$ and an injection $i:U\hookrightarrow W$ with $U$ finite and nonempty. Its conclusion is a `SteinerCutTree W U` with `T.terminal = i` and `IsSteinerCutTree H T`. The attachment $W\to U$ records which side of each tree edge contains each auxiliary vertex. Once this existence theorem is proved, classical selection on the public $H,i$ supplies a zero-query decoder.

Use strong induction on $|U|$, generalizing $W,H,i$. For one terminal, relabel `singletonSteinerOutput`. Otherwise choose two terminals $x,y$ and an $i(x)$–$i(y)$ minimum shore $S$ in $H$ using `AllPairs.offlineST_correct`. Partition the terminal labels by membership in $S$. For the left child use `shoreMap S`, which contracts $S^c$ to one vertex represented by $i(y)$. For the right child contract $S$ and use $i(x)$ as its representative. Both terminal counts decrease, even when a contracted ambient graph has the same number of vertices as its parent. The retained fibers are singletons. The collapsed fiber is `RootProtected` at its representative by `RootProtected.of_minCut`, using `stMinCut_compl` on the left. Lift both recursive trees with `SteinerCutTree.lift_correct`. Their attachments are constant on the collapsed sides, which supplies the two attachment hypotheses of `joinSteinerTrees_correct`. Join with bridge weight $c_H(S)$ and relabel the sum of the two terminal types back to $U$. [Shore contraction](../CutQueryComplexity/GHReduction/ShoreContraction.lean) · [Root protection](../CutQueryComplexity/Certificate/GomoryHu/Contraction.lean) · [Tree lift](../CutQueryComplexity/GHReduction/SteinerContraction.lean) · [Join](../CutQueryComplexity/GHReduction/TreeJoin.lean) · [Base case and relabeling](../CutQueryComplexity/GHReduction/SteinerAssemblyFold.lean)

Apply this construction to the explicit block-star graph of the triangle-padded input. Write $P=\operatorname{Padded}(V)$, $N=|P|=3n$, $W=P\oplus P$ and $i(v)=\operatorname{inl}(\operatorname{inl}v)$. Every padded degree is at least two. `paddedQuery_eval` simulates one padded query with one original query. The following transfer proof was checked in Lean. It applies to any certified terminal tree of the star, including ties and zero-weight edges. [Padding](../CutQueryComplexity/AllPairs/Padding.lean) · [Star minimum-cut extraction](../CutQueryComplexity/AllPairsAudit/Endpoint.lean)

```lean
open CutQueryComplexity AllPairsAudit AllPairs GHReduction WeightedGraph

theorem terminalTreeTransfer {V : Type} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (hG : Unweighted G)
    (p : Padded V → Padded V) (hp : PreservesFriendly (paddedGraph G) p)
    (T : SteinerCutTree (Padded V ⊕ Padded V) V)
    (hi : ∀ u, T.terminal u = Sum.inl (Sum.inl u))
    (hT : IsSteinerCutTree (star (paddedGraph G) p) T) :
    IsGomoryHuTree G T.tree := by
  intro u hu
  let v := T.tree.topology.parent u
  have huv : u ≠ v := by
    intro h
    have hd := T.tree.topology.depth_parent u hu
    change u = T.tree.topology.parent u at h
    rw [← h] at hd
    omega
  obtain ⟨hm, hw⟩ := hT u hu
  rw [hi u, hi (T.tree.topology.parent u)] at hm
  have hpad : (Sum.inl u : Padded V) ≠ Sum.inl v := fun h => huv (Sum.inl.inj h)
  obtain ⟨h1, e1⟩ := star_minimum_extract (padded_unweighted hG) (padded_min_degree G)
    p hp hpad hm
  obtain ⟨h2, e2⟩ := padded_minimum_extract G h1
  have htrace (S : Finset V) :
      originalShore (originalShore (pull T.attach S)) = S := by
    ext x
    simp only [mem_originalShore, mem_pull, ← hi, T.attach_terminal]
  rw [htrace] at h2 e2
  exact ⟨h2, hw.trans (e1.trans e2)⟩
```

## 2. Prove the partition invariant

**Proposed module** `FriendlyPartition.lean`. From here through recovery let $G$ denote the padded graph. A round carries a block map $p:P\to P$. Its proof records `PreservesFriendly G p`, the number $k$ of nonsingleton fibers and the number $M$ of unordered interblock edges. A shore is one-sixth-friendly when every vertex keeps at least one sixth of its incident edges on its own side. `PreservesFriendly` says that every such cut of value at most $2N$ is a union of fibers. Use this library threshold throughout. The manuscript uses $N$ and the factor of two only changes constants. The identity map starts with $k=0$ and $M\le N^2/2$.

Given `UnitGlobalMinCut.Quality G p H a` with $a\ge1$, set $\theta=2aN$, $t=1+\lfloor\sqrt{\theta}\rfloor$, and $\ell=\texttt{leafMap}(p,H,t,\theta)$. Run `AllPairs.shaveProgram ℓ t` for $3N$ queries, obtaining $p'$. For a friendly $S$ of value at most $2N$, use the old invariant and `pull_image_of_respects` to show $H.\mathrm{cut}(p(S))\le\theta$. Apply `leafMap_leaf` and `shave_respects` with $\tau=t$. This proves the invariant for $p'$ even when shaving splits an old block.

The ordered leaf boundary is at most $2\theta N/(t+1)\le 2Nt$ by `leaf_boundary_le`. The premise on $H.\mathrm{cut}(\mathrm{im}\,p)$ follows by applying the upper quality bound to all occupied labels. `shaveProgram_boundary_le` gives an ordered boundary of at most $49(2Nt)+120Nt=218Nt$. Each interblock edge is counted twice, hence $M'\le109Nt$. Also `card_leaves` and `card_pinnedLabels_shave` give $k'\le1$ or $(t+1)k'\le N$, so $k'\le\lceil\sqrt N\rceil$. The preservation and $218Nt$ inequalities were both checked in Lean. [Quality, leaves and shaving](../CutQueryComplexity/UnitGlobalMinCut/Partition.lean) · [Shaving program and ordered boundary](../CutQueryComplexity/AllPairs/Shaving.lean)

## 3. Route edges using interval endpoints

**Proposed module** `IntervalRouting.lean`. For positive integer parameters $b,s$, produce a public graph $H$ of quality $1+2s$ on unions of old blocks. A disjoint rectangle $e_G(X,Y)$ costs three cut queries via `crossQuery_eval`. Learn exactly every pair of occupied blocks with at least one nonsingleton block, in $O(Nk)$ rectangles. Order the actual vertices in singleton fibers using a fixed public enumeration, group them in consecutive lists of length at most $b$, and learn all within-group edges in $O(Nb)$ rectangles. Assign each remaining edge to its later endpoint $v$ and its earlier group $A$.

For each such $(v,A)$, measure $d=|N_G(v)\cap A|$. When $d>0$, request ranks $s,2s,\ldots,\lfloor d/s\rfloor s,d$, removing duplicates. When $d=0$ the requested set is empty. The returned labels close successive intervals in $A$. The trailing suffix has no neighbors. Route an edge $vu$ to the endpoint $a$ of $u$’s interval along $v,a,u$. The difference between successive ranks gives the first-edge load, at most $s$ on a true $va$ edge. For each distinct $a,u$ in one group form the **public** set $B_{a,u}$ of later vertices whose interval containing $u$ ends at $a$. The rectangle $e_G(\{u\},B_{a,u})$ gives the whole directed contribution to $au$. Add both directions and drop loops. Map singleton vertices back to their actual block labels when assembling $H$.

For each label shore, a routed path crosses at least as often as its endpoints separate and at most that separation plus twice the first-edge separation. The later-endpoint convention charges a true first edge at most $s$ in total. Summation proves `Quality G p H (1 + 2*s)`. The number of group–row incidences is $O(N+N^2/b)$ and the total number of requested ranks is $O(N+N^2/b+M/s)$. Use the same rank-and-interval specification for a direct binary-search implementation and for the batched implementation below. [Rectangle reduction](../CutQueryComplexity/Primitive/Reductions.lean) · [Separation triangle inequality](../CutQueryComplexity/UnitGlobalMinCut/Routing.lean) · [Binary search primitives](../CutQueryComplexity/Primitive/BinarySearch.lean)

## 4. Batch the rank searches

**Proposed module** `BatchedRanks.lean`. Build balanced binary splits of each ordered group. For fixed $v$ at one depth, keep one entry per nonsingleton interval containing a requested local rank, with its known mass $d_j$ and its set of ranks. Measuring the left-child count determines the ranks and masses for both children. At a singleton the label is already known. The left children are pairwise disjoint across the active parents of that row. A subset sum of their counts is therefore one rectangle from $v$ to the union of the selected children. Prove this oracle identity before invoking a decoder.

Group the positive masses into bands $2^\ell\le d_j<2^{\ell+1}$ within each row at each depth. Use $h=\lceil N^{1/4}\rceil$. For a band of $m<h$ entries query the coordinates individually. There are $O(L_N)$ possible bands and $O(L_N)$ depths, with $L_N=\lceil\log_2(2N)\rceil$. Across all rows and depths this costs $O(N^{5/4}L_N^2)=O(N^{3/2})$ **per round**. For $m\ge h$, instantiate `denseFamily` with cap $E=2^{\ell+1}$ and recover the vector by `box_decode`. Its cardinality is $O(m\log(E+1)/\log(2m))$. Here $\log(2m)=\Omega(L_N)$ and $\log(E+1)=O(\log(1+d_j))$ for each coordinate. These fixed deterministic test families give the desired bound using the existing uniform-cap theorem. [Subset-sum decoding](../CutQueryComplexity/StarContraction2022/Recovery/Separating.lean) · [Cardinality bounds](../CutQueryComplexity/StarContraction2022/Recovery/Decode.lean)

At each depth the number $P_*$ of active parents over **all** rows is at most the total number of requested ranks. Their masses sum to at most $M$ because each edge is assigned to one later endpoint and one disjoint active interval. For $s\ge1$, use $\log(1+d)\le\log(1+s)+d/s$ to obtain

$$
\sum_j\log(1+d_j)\le P_*\log(1+s)+M/s .
$$

The large bands cost $O\big((P_*\log(1+s)+M/s)/L_N\big)$ at that depth. The division by $L_N$ pays for summing over the depths. For the small-band estimate use `Real.log_le_rpow_div` with exponent $1/8$.

## 5. Sum the rounds and recover the final graph

**Proposed modules** `Budget.lean` and `Recovery.lean`. Use the following public schedule to implement the manuscript’s adaptive distortion choice. Set $B=\lceil\sqrt N\rceil$, $K=NB$, and start at $j_0=\lceil\log_2 B\rceil$. Maintain $M\le K2^j$ and $k\le B$. The initial bounds hold for the identity partition. At a nonterminal level set
$$
h_j=\lceil\sqrt{j+1}\rceil,\qquad b=B h_j,\qquad s=2^j h_j .
$$
Groups and rank lists use only their actual sizes, including when a parameter exceeds a row or group size.

| Operation at level $j$ | Bound |
| --- | --- |
| Exact block interactions, within-group edges, middle-edge rectangles and initial row counts | $O(Nk+Nb+N+N^2/b)=O(Kh_j)$ |
| Active intervals per depth | $P_*=O(N+N^2/b+M/s)=O(K/h_j)$ since $h_j\le B$ |
| Sum of $\log(1+d_j)$ per depth | $O(Kh_j)$ since $\log(1+s)=O(j+1)$ |
| All rank measurements, including small bands, plus shaving | $O(Kh_j)$ per round |
| New crossing-edge count with $a=1+2s$ | $M'\le109Nt\le436K\sqrt{s}$ |

One explicit stopping rule is $j\le80$. For $j>80$, $h_j\le j+1\le2^{\lfloor j/4\rfloor}$, hence $436\sqrt{s}\le436\,2^{5j/8}\le2^{\lfloor3j/4\rfloor}$. Recurse at $j'=\lfloor3j/4\rfloor$, using $j$ as the termination measure. This fixes every level in advance and keeps $M$ in the proof. The sum of the $h_j$ over nonterminal levels is $O(\sqrt{j_0+1})$ by a geometric series with ratio $\sqrt{3/4}$. At termination $M\le2^{80}K$. The constant 80 makes the integer recurrence explicit and can be reduced independently of the endpoint.

For each vertex $v$, query its external degree $d_v$ and set $D_v=\max(d_v,B)$. Represent its external neighbors by a binary vector on all $N$ padded vertices. A test on a set $X$ queries the rectangle from $v$ to $X$ outside its own block. `sparseFamily_card_bound` and `sparse_decode` recover the row in $O(D_v)$ rectangles, since $B\le D_v\le N$ implies $\log(2N)/\log(2D_v)\le2$. Thus $\sum_v D_v\le2M+NB$ gives $O(K)$ final cost. Use `decodeRecovered_correct` to identify the recovered graph with `G.residual p`. Query the singleton degrees and use `publicStar_correct` to obtain the explicit star with the original interblock endpoints. Milestone 1 now returns the required tree. [Residual row decoder](../CutQueryComplexity/AllPairs/Recovery.lean) · [Explicit block star](../CutQueryComplexity/AllPairs/Representation.lean)

## 6. Assemble and audit the endpoint

**Proposed module** `Endpoint.lean`. Compose in `Prog`, prove honest evaluation and total cost, and compile with `Prog.toDTree_eval`. Use finite caps for interpreting queried real numbers as integral counts, and give the program a default branch on failed decodes. The capped tree gives `DTree.cost_le` on every answer function. Substitute `paddedQuery` via `DTree.eval_substitute`. Finally use $N=3n$ and $L_N\le L+2$ to turn the integer cap $O(N\lceil\sqrt N\rceil\lceil\sqrt{1+L_N}\rceil)$ into the displayed target. All choices of partitions, test families, and offline trees depend only on public data and answers already read. [Decision-tree compilation](../CutQueryComplexity/Model/Prog.lean) · [Deterministic substitution](../CutQueryComplexity/Model/Reduction.lean)

Implement and check the milestones in this order.

1. Land the offline terminal tree and the partition pass independently. Test an edgeless graph and tied minima. On the four-cycle $0,1,2,3,0$, the path $0,2,1,3$ with every weight two has all the right pair values, yet its middle edge exposes $\{0,2\}$ of cut value four. Use this to test the fundamental-shore specification.
2. Implement interval routing with individual prefix searches first. With $b=B$, $s=2^j$, the same level decrease, and `recoverCapped` at the end, this gives a working $O(n^{3/2}L\log(2L))$ tree. Test empty and short last groups, $d=0,s,2s$, several ranks in one interval, and singleton fibers whose label differs from their vertex.
3. Plug in the batched rank implementation and the sparse final decoder. Check the rank count, mass bound, and cost for each depth. Then prove the natural-number recurrence and the final real inequality.
4. Register the new theorem in the classical imports and endpoint checks. Run `lake build CutQueryComplexity.UnitAllPairsMinCut.Endpoint`, `lake build` and `lake env lean --trust=0 CutQueryComplexityChecks/Endpoints.lean`. Update the deterministic simple-graph all-pairs coverage row after these pass. [Classical imports](../CutQueryComplexity/Classical.lean) · [Endpoint checks](../CutQueryComplexityChecks/Endpoints.lean)

### Companion result for pairs of value at most $C\delta$

Let $\delta$ be the minimum degree of the original graph. For each fixed $C\ge1$, the same manuscript section identifies exactly the pairs with $\lambda(s,t)\le C\delta$ and returns an attaining shore for each in $O_C(n^{4/3}L^2)$ queries. This can be developed independently. In the low-degree branch of the global algorithm, take $\lfloor C\delta\rfloor+1$ forests. Equality of truncated cut values and the strict threshold identify qualifying pairs, including when $\delta=0$. In the high-degree branch, adapt the two global partition passes with splitting threshold $aC\delta$, retaining $t=\lfloor\delta/16\rfloor$ and $\tau=\delta/60$. Strengthen the erased-terminal conclusion of `exists_structured_minimum` to $c_G(S\setminus\{r\})\le c_G(S)$ using `cut_erase` and $6\,\mathrm{crossing}_S(r)>5\deg(r)$. The resulting friendly cut meets the cutoff for every qualifying pair. Exact lifting gives its value and a witnessing shore, while star domination excludes all pairs above the cutoff. [Threshold certificate](../CutQueryComplexity/Primitive/Certificate.lean) · [Two-pass global algorithm](../CutQueryComplexity/UnitGlobalMinCut/Endpoint.lean) · [Minimal-shore lemmas](../CutQueryComplexity/AllPairsAudit/MinimalShore.lean)

**Verification status.** The public target elaborated, and Lean checked the partition preservation, the ordered boundary estimate and the terminal-tree transfer against `d5ec12c37ee2`. The recursive offline tree construction, the query programs and their combined budget are implementation milestones.

## Status (2026-11-20)

Formalized in `CutQueryComplexity/UnitAllPairsMinCut/`: `deterministic_gomoryHu_three_halves` is `DeterministicAllPairsTarget` (constant `budgetConst`), with `program_correct`, `program_cost` and the answer-table corollary `deterministic_allPairs_three_halves`. Modules: `TerminalTree` (milestone 1 and the transfer), `FriendlyPartition` (milestone 2), `Layout` and `IntervalRouting` (milestone 3), `BatchedRanks` and `RankCost` (milestone 4), `RoundData`, `Params`, `Rounds`, `Recovery` and `Budget` (milestone 5), `Core` and `Endpoint` (milestone 6). Departures from the text above:

* **Groups.** Group `g` is the set of singleton vertices whose public index lies in `[g b, (g+1) b)`; vertices of nonsingleton blocks are holes. A group has at most `b` singleton vertices and there are at most `N/b + 1` groups, as for consecutive lists. The group size is `b = min(B h_j, N)`, so the search depth `⌈log₂ b⌉` is at most `⌈log₂ 2N⌉`.
* **Ranks.** The requested ranks are `{r ∈ [1, d] : s ∣ r ∨ r = d}`, with predecessor `s ⌊(r-1)/s⌋`. The interval of `r` is the positions after the predecessor's endpoint up to its own. The middle set of `(a, u)` is the set of later rows with a request whose endpoint is `a` and whose interval starts at or before `u`. It is queried only for pairs `u < a` (`midPairs`), and for those pairs on honest data it is the plan's `B_{a,u}`.
* **Exact parts.** Block pairs with a nonsingleton block are learned as `e(fiber α, fiber β)` for every nonsingleton label `α` and occupied label `β ≠ α`, and assembled on labels (`pinGraph`). Group edges and routed edges are a vertex-level graph contracted by `p`. The quality proof splits `G` into these three parts.
* **Bands.** A band of `m` entries with `m⁴ < N` is measured coordinate by coordinate (`singletonFamily`), any other with `denseFamily R (2^(ℓ+1))` (`bandFamily`). With `h = ⌊√⌊√N⌋⌋ + 1` (`N < h⁴`), a band costs fewer than `3h` queries or, when `N ≤ m⁴`, at most `393216 m (ℓ + 2) / L`.
* **Decoding.** Every rectangle is accepted only as an integer in `[0, |S| |T|]` (`rectQ`, via `validateCount`) and every degree only as an integer in `[0, N − 1]` (`degreeQ`, via `decodeDegree`); malformed replies give `0`. The partition pass therefore runs its own shaving queries (validated degrees and validated rectangles to the outside of each leaf, `4N` queries) and applies the library's `shaveMap`; on a simple graph this is exactly `AllPairs.shaveProgram` (`friendlyPass_eval`).
* **Recovery.** Final recovery decodes each vertex's external row on all `N` vertices with `sparseFamily V (max(d_v, B))`, and `rowGraph` takes the place of `decodeRecovered`.
* **Constants.** The per-round cap is `2²² K h_j + 3 N h L (L + 1)`; the final cap is `4N + 6144 (2^81 + 1) K`. The level factors sum to at most `32 ⌊√j₀⌋` (`hj_add_sqrt_le`).
* **Scope.** The intermediate `O(n^{3/2} L log 2L)` program of implementation step 2 was not built separately. The companion result for pairs of value at most `Cδ` is not formalized.
