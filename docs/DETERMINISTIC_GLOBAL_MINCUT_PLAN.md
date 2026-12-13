# Lean plan for deterministic global minimum cuts in simple graphs

Formalize the first assertion of Theorem 2 in *Deterministic cut sparsification across the full distortion range*. One deterministic cut-query tree must return the minimum value and **every** minimizing shore of a simple undirected graph in $O(n^{4/3}L^2)$ queries, where $L=\lceil\log_2(2n)\rceil$. Sections 7 and 8 of `SPARSIFIER/inverse-distortion-tradeoff.tex` give the partition and recovery proof.

The manuscript invokes its weighted sparsifier theorem at distortion $n^{2/3}$ for the first pass. For Lean, use the same cut-only routing construction for both passes, with a different number of neighbors per vertex. The first pass can spend the full $O(n^{4/3}L^2)$ budget. This makes the global result independent of the weighted induction and offline spectral sparsification. The main new algorithmic lemma is the deterministic selection of representatives in milestone 3.

## The public theorem

The following proposition elaborates against library revision `01ca113fb28d` with Lean `4.35.0-rc2`. Use `UnitGlobalMinCut` for the proposed modules. Give the tree a public name `program n`, prove `program_correct`, and export the existential statement below as `deterministic_all_mincuts_four_thirds`.

```lean
open CutQueryComplexity

def FourThirdsTarget : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    ∃ q : ℕ, (q : ℝ) ≤ C * (n : ℝ) ^ (4 / 3 : ℝ) *
        (Nat.clog 2 (2 * n) : ℝ) ^ 2 ∧
      ∃ D : DTree (Finset (Fin n)) ℝ (Option (AllMinCuts.Output (Fin n))) q,
        (∀ read, D.cost read ≤ q) ∧
        ∀ G : WeightedGraph (Fin n), AllPairsAudit.Unweighted G →
          ∃ out, D.eval G.cut = some out ∧ AllMinCuts.Correct G out
```

`AllMinCuts.Correct` gives both directions of membership for every original shore, including complements. The budget applies to every answer function. A genuine simple graph must reach `some out`, including when its minimum is zero and the family is exponentially large. Selecting one member offline gives the current coverage table’s output of a shore and its exact value. [Output specification](../CutQueryComplexity/AllMinCuts/Basic.lean) · [Existing simple-graph endpoint](../CutQueryComplexity/BoundedFlowMinCut/Endpoint.lean)

## 1. Prove the forest branch and the final decoder

**Proposed module** `UnitGlobalMinCut/Decode.lean`. Query all singleton degrees and let $\delta$ be the minimum. Set $r=\lceil n^{1/3}\rceil$ and $s=rL$. If $\delta<\max(32,s)$, run `thresholdCertificate (δ + 1)` and apply `AllMinCuts.familyOf` to its explicit graph. The following proof of the transfer lemma works against this revision, with `open CutQueryComplexity` as above.

```lean
theorem strictCertificate_family {V : Type} [Fintype V] [DecidableEq V] (G H : WeightedGraph V) (r : ℕ)
    (hc : IsThresholdCertificate r G H) (hr : mincutValue G < (r : ℝ)) :
    AllMinCuts.Correct G (AllMinCuts.familyOf H) := by
  obtain ⟨hval, hcuts⟩ := AllMinCuts.familyOf_correct H
  have hmin := hc.mincut_eq hr.le
  refine ⟨hval.trans hmin, fun S => ?_⟩
  rw [hcuts, AllMinCuts.isMinCut_iff, AllMinCuts.isMinCut_iff, hmin]
  constructor
  · rintro ⟨hp, hs⟩
    refine ⟨hp, ?_⟩
    have ht := hc.2.2.2 S
    rw [min_eq_right (hs.trans_le hr.le), hs] at ht
    by_cases h : G.cut S ≤ (r : ℝ)
    · simpa [min_eq_right h] using ht.symm
    · rw [min_eq_left (le_of_not_ge h)] at ht
      exact (hr.ne ht).elim
  · rintro ⟨hp, hs⟩
    exact ⟨hp, (hc.cut_eq_of_le (hs.trans_le hr.le)).trans hs⟩
```

The certificate equates the two truncated cut values on every shore. Since $\lambda(G)\le\delta<\delta+1$, the two graphs have exactly the same minimizing shores. The strict inequality rules out spurious ties. The argument covers $\delta=0$ with one forest. The tree charges `(δ + 1) * forestBudget V`, where one forest costs $O(nL)$. [Forest certificate](../CutQueryComplexity/Primitive/Certificate.lean) · [Integrality for simple graphs](../CutQueryComplexity/BoundedFlowMinCut/LowDegree.lean) · [Offline family](../CutQueryComplexity/AllMinCuts/TwoStage.lean)

For the high-degree branch, prove a pure decoder lemma. Its inputs are a partition map $p:V\to V$, the degree table, and the recovered interblock graph $R$. Its candidates are the proper original shores respected by $p$, together with all original singletons and their complements. Score the former by $R$ and the latter by the singleton degree. If $R=G.\mathrm{residual}(p)$ and every minimizer with both sides of size at least two is respected, minimizing these exact scores and returning all ties gives `AllMinCuts.Correct`. Filter for properness on the original vertices so unused block labels never introduce an empty shore. [Block membership](../CutQueryComplexity/AllPairsAudit/Star.lean) · [Interblock graph recovery](../CutQueryComplexity/AllPairs/Recovery.lean)

## 2. Prove one partition pass

**Proposed module** `UnitGlobalMinCut/Partition.lean`. Assume $\delta\ge32$. Its inputs are an old block map $p$, an explicit weighted graph $H$ on the labels and a quality $a\ge1$. The quality contract is

$$
c_G(p^{-1}T)\ \le\ c_H(T)\ \le\ a\,c_G(p^{-1}T)
\qquad\text{for every set of labels }T.
$$

Work on the image of $p$, with each label carrying its original fiber cardinality. Split a part whenever both children have more than $t=\lfloor\delta/16\rfloor$ original vertices and the weight between the children in $H$ is at most $a\delta$. This is an offline choice on $H$. Adapt the strong induction on finite parts in `CanonicalST.Counting.exists_connectedPartition`. There are at most $n/(t+1)$ splits. The sum of their weights equals the interleaf weight in $H$. Summing the lower cut inequalities over the leaves therefore bounds the number $B$ of original interleaf edges by $a\delta n/(t+1)$. For any respected original cut of value at most $\delta$, the induced cut in each leaf of $H$ is bounded by the **global** cut in $H$. Thus one of its two original sides in that leaf has at most $t$ vertices. [Partition induction](../CutQueryComplexity/CanonicalST/Counting/Partition.lean) · [Pull and contraction](../CutQueryComplexity/Graph/Operations.lean)

Use the library’s `AllPairs.shaveProgram` on the leaf map, with $\tau=\delta/60$. Its degree test $60\tau\le d(v)$ is automatic. For a global minimizer with both sides of size at least two, moving any vertex leaves a proper shore, so `cut_erase` and complementation give $2\,\mathrm{crossing}(v)\le d(v)$. This implies the library’s one-sixth friendliness condition. Its `retained_side_card` lemma puts at least $6\tau=\delta/10>t$ original vertices on a retained vertex’s side inside its leaf. Thus all retained vertices of a leaf lie on the same side of every such minimizer respected by the old blocks. Shaved vertices become singletons. [Cut changes under a vertex move](../CutQueryComplexity/AllPairsAudit/CutAlgebra.lean) · [Public shaving program and lemmas](../CutQueryComplexity/AllPairs/Shaving.lean)

Prove the stronger edge bound from `shaved_boundary_charge` and `boundary_degree_sum`. Every removed vertex has $d(v)<24d_{\rm out}(v)$, and $\sum_v d_{\rm out}(v)=2B$. The output therefore has at most $49B\le784an$ interblock edges and at most $1+16n/\delta$ nonsingleton blocks. Package these bounds, simultaneous preservation of the target shores, and the $3n$ shaving-query cap in the pass theorem. The second split works on unions of the first blocks. Its shaving step again acts on original vertices.

## 3. Select representatives with cut queries

**Proposed module** `UnitGlobalMinCut/Representatives.lean`. Assume $2\le s\le\delta$ and choose an integer $b\ge s$. Pin each nonsingleton block to its own label. For each singleton vertex $v$, request $h_v$ distinct original neighbors, where $h_v$ is the largest power of two at most $\max(1,\lfloor d(v)/b\rfloor)$. Then

$$
s h_v\le d(v)\le2b h_v,\qquad
\sum_{\text{singleton }v}h_v\le n+2M/b,
$$

where $M$ counts the interblock edges. The second bound follows because singleton degrees sum to at most $2M$. The program computes the quotas from the degree answers. The proof uses $M$ to bound their sum.

Maintain the selected original vertices $C$ and the neighbors assigned to each singleton. A row is active until it has $h_v$ assignments. Write $j_v$ for its current count and $\Phi=\sum_{\rm active}(h_v-j_v)/h_v$. Give an unselected vertex $u$ the score $\sum_{v\ {\rm active}} G_{vu}/h_v$. Each active row has counted every neighbor in $C$, so at least $d(v)-j_v\ge s h_v/2$ neighbors remain. The sum of all scores is consequently at least $s\Phi/2$.

Find a vertex of at least the average score among unselected vertices. For a candidate set $X$, group the active rows by their dyadic quota. Each group contributes one overlapping adjacency rectangle to the score of $X$. With the cached degrees, `Discovery.overlapMass_spec` evaluates a rectangle in six queries, and `Discovery.avgSearch_spec` finds the vertex in $O(L^2)$ queries. Query its number of active neighbors and pass that count plus one as fuel to `AllPairs.recoverRows` for this single row. Assign the selected vertex to every neighbor found. This update costs $O((1+\text{new assignments})L)$. [Rectangle sums and average search](../CutQueryComplexity/Discovery/Centers.lean) · [Row enumeration](../CutQueryComplexity/AllPairs/Recovery.lean)

The score of the chosen vertex is exactly the decrease in $\Phi$, at least $s\Phi/(2n)$. Initially $\Phi\le n$, and while any row is active $\Phi\ge1/n$. Thus $T=8\lceil nL/s\rceil$ selections suffice. Return at most $T$ centers and the actual $h_v$ distinct neighbors of each singleton. The query bound is $O(TL^2+(n+M/b)L)$. Charge each recovered incidence once, when its row receives the assignment.

## 4. Learn the weighted graph on the block labels

**Proposed module** `UnitGlobalMinCut/Routing.lean`. For a singleton $v$, push the uniform measure on its $h_v$ chosen neighbors to their block labels, adding masses that acquire the same label. At a pinned vertex use point mass on its own label. Denote the resulting measures by $p_v$. If there are $k$ nonsingleton blocks, the union of the supports has size at most $k+T$.

Route each original unit edge $uv$ along $[u],a,z,[v]$ with weight $p_u(a)p_v(z)$. The outer edges $F$ are known from the degrees and assignments. For distinct labels $a,z$ the middle-edge weight is

$$
Q(a,z)=\sum_{u,v}G_{uv}\,p_u(a)p_v(z).
$$

This ordered sum supplies both orientations of each original undirected edge. Use a common power-of-two denominator for all $p_v(a)$. Expand both dyadic numerators into bits, including the bit for mass one. Each bit pair gives one overlapping adjacency rectangle, so each weight costs $O(L^2)$ original queries. Discard loops. The graph decoder can truncate negative weights to zero on arbitrary answer sequences. Prove exact decoding on genuine graphs. [Binary expansion](../CutQueryComplexity/Primitive/DyadicAggregate.lean) · [Overlapping rectangles](../CutQueryComplexity/Discovery/Centers.lean)

For a label shore, endpoint separation is bounded by the sum of the three path separations. Conversely the middle separation is bounded by the original separation plus the two outer separations. Summing gives $c_G\le c_{F+Q}\le c_G+2c_F$ on block unions. Each chosen **original edge**, before labels are identified, is charged at most $2b$ by either singleton endpoint. A pinned endpoint contributes zero. Thus $c_F\le4b\,c_G$ and the returned graph has quality $1+8b$. Prove this using `AllPairsAudit.two_cut_eq_energy` or the cut sums directly. Including degree queries, the complete routing pass costs

$$
O\!\left(n+TL^2+(n+M/b)L+(k+T)^2L^2\right).
$$

## 5. Compose the passes and audit the endpoint

**Proposed modules** `UnitGlobalMinCut/Budget.lean` and `UnitGlobalMinCut/Endpoint.lean`. Keep the integer budget in the form $CnrL^2$ until the last theorem. Use $n\le r^3$, $r\le2n^{1/3}$, $L\le4r$, and $s=rL$. On the high-degree branch $T=8\lceil n/r\rceil$.

| Operation | Input to its cost proof | Output used by the next operation |
| --- | --- | --- |
| First routing pass | Identity blocks, $k=0$, $M\le n^2/2$, $b=\max(r^2,s)$ | Quality $O(r^2)$ in $O(nrL^2)$ queries |
| First partition pass | Quality $O(r^2)$ | $M_1=O(nr^2)$, $k_1=O(1+n/\delta)$ |
| Second routing pass | $b=s$, $M=M_1$, $k=k_1$, $\delta\ge s$ | Quality $1+8s$ in $O(nrL^2)$ queries |
| Second partition pass | Quality $1+8s$ on first-block unions | $M_2\le784(1+8s)n$, with every required shore preserved |
| Recover and decode | Call `AllPairs.recoverCapped` with $M_{\rm cap}=784(1+8s)n$ | Exact interblock graph in $O((n+M_{\rm cap})L)$, then all minimizing shores offline |

For each routing pass, $k+T=O(n/r)$ and $(n/r)^2\le nr$. In the second pass $M_1/b=O(nr/L)$, and final recovery costs $O(nsL)=O(nrL^2)$. The forest branch obeys the same public cap for every $n\ge2$.

Assemble the adaptive algorithm in `Prog`. Lift existing trees with `GHReduction.liftDTree` and the search routines with `Search.Comp.toProg`. Prove correctness and actual cost on each honest graph, compile with `Prog.toDTree_eval`, and obtain the cap on every answer sequence from `DTree.cost_le`. In the internal program, return a fixed default output if a capped recovery returns `none`. The interblock bound proves that genuine inputs always recover the graph. Intermediate hidden counts such as $M_1$ appear only inside proofs. [Tree lifting](../CutQueryComplexity/GHReduction/Programs.lean) · [Search-program conversion](../CutQueryComplexity/TwoRespecting/ProgInterface.lean) · [Decision-tree compilation](../CutQueryComplexity/Model/Prog.lean)

Start with the decoder and strict-threshold lemma, then check milestones 3 and 4 on identity blocks and on a map where two chosen neighbors share a label. The partition proof can proceed independently. For the combined endpoint, check the empty graph on two vertices, a complete graph with only singleton and complementary minimizers, a cycle with both types of minimizer, and two disjoint 64-vertex cliques with positive minimum degree and minimum-cut value zero.

Add the endpoint to the classical imports and register its modules and public declarations in `CutQueryComplexityChecks/Endpoints.lean`. Run `lake build CutQueryComplexity.UnitGlobalMinCut.Endpoint`, then `lake build` and run `lake env lean --trust=0 CutQueryComplexityChecks/Endpoints.lean`. After the audit passes, update the deterministic undirected unweighted global row in the README and coverage notes with the single-shore corollary and a link to the full-family theorem. [Endpoint checks](../CutQueryComplexityChecks/Endpoints.lean) · [Coverage table](COVERAGE.md)

## Status (2026-11-20)

Formalized in `CutQueryComplexity/UnitGlobalMinCut/` (`Decode`, `Partition`, `Representatives`, `Routing`, `Budget`, `Endpoint`). The public results are `deterministic_all_mincuts_four_thirds` (the statement above, also `fourThirdsTarget : FourThirdsTarget`), `program_correct`, `program_cost`, and the single-shore corollary `deterministic_mincut_four_thirds`. The cap is `budget n = 10⁶ n r L²`, and `budget_le_real` gives `2·10⁶ n^{4/3} L²`. Differences from the plan:

* **Partition.** The split works on unions of old blocks as sets of original vertices (`Splittable`, `exists_leafPartition`), which is equivalent to labels weighted by fibre size. The strong induction follows `AllPairs.exists_expandingPartition`. With one leaf the boundary is zero; otherwise every leaf has more than `t` vertices.
* **Selection.** The fuel is `2L(⌊n/s⌋ + 1)`: `(1 − s/n)^{⌊n/s⌋+1} ≤ 1/2` by Bernoulli's inequality, and `n 2^m < 2^{2L}` for `m = ⌈log₂ n⌉`. The unselected scores sum to at least `sΦ`, not just `sΦ/2`. Neighbours are listed by `AllPairs.recoverRows` with the public fuel `n + 1` and the new actual-cost bound `recoverRows_cost`, instead of a count query.
* **Budget.** `L ≤ 4r` is not used. In the high-degree branch `s = rL ≤ δ < n` replaces it.

