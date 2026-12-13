import CutQueryComplexity.DeterministicSparsifier.Interface
import CutQueryComplexity.DeterministicSparsifier.SpectralFacts
import CutQueryComplexity.DeterministicSparsifier.ExplicitBSS
import CutQueryComplexity.Search.Subst
import CutQueryComplexity.Search.Combinators
import CutQueryComplexity.Primitive.Learn

/-! # From one distortion to an interval (det-sparsifier.tex, §4.1, Lemma 7)

`blocks` is Lemma 7 (`lem:block`): if for every `m ≥ 2` one program learns, for every graph on
`m` vertices, an explicit graph `H` with `G ⪯ H ⪯ a m^{1−t} G` using at most `b m^{1+t}` queries,
then Definition 6 holds in the form `TStatement t (Cblk * a * b)`, with the absolute constant
`Cblk = 400`.

The proof follows the paper. Let `G` have `n` vertices and target `2 ≤ β ≤ n^{1−t}`.

* `β < 16 a` (`learnProg`): learn `G` exactly with the library's `reconstruct` (every weight from
  three cuts, Lemma 3(a); `n + C(n,2) ≤ n²` queries) and compress with Proposition 4 at `d = 36`
  (`BSS.compress`, factor `49/25 ≤ 2 ≤ β`).
* `β ≥ 16 a` (`blocksProg`): `m = ⌊(β/(2a))^{1/(1−t)}⌋` satisfies `8 ≤ m ≤ n`,
  `a m^{1−t} ≤ β/2` and `m^{1−t} ≥ β/(4a)` (`params`). The labels are cut into
  `N = ⌈n/k⌉` blocks `B_i = {u : ⌊u/k⌋ = i}` of `k = ⌊m/2⌋` consecutive labels, the last one
  possibly shorter (`block`, `numBlocks`). For each pair `i ≤ j < N` the piece `G[B_i, B_j]`
  (`pieceGraph`) holds the edges with one endpoint in `B_i` and the other in `B_j` (the internal
  edges of `B_i` when `i = j`); the pieces partition the edges (`sum_pieceGraph`). Each piece has
  at most `2k ≤ m` vertices. The given program for `|B_i ∪ B_j|` vertices runs on the piece
  pulled back to `Fin |B_i ∪ B_j|` along the increasing enumeration (`pieceProg`, with
  `Search.Comp.subst`); each of its cut queries is one rectangle of `G` (internal piece) or the
  sum of two rectangles (bipartite piece), at most six queries (`pieceQuery`). Pieces with fewer
  than two vertices have no edges and use the empty program. The outputs are pushed back to
  `Fin n` and summed, `G ⪯ Σ ⪯ (β/2) G`, and the explicit sum is compressed with Proposition 4,
  `(β/2)(49/25) ≤ β` (`blocksProg_spec`). The cost is at most `6 b m^{1+t} N²` with `N m ≤ 4 n`,
  hence at most `384 a b n²/β`.

The program for `n` vertices and target `β` is `blocksT A t a n β`, with the programs `A m'` of
the pieces given as data (`blocksT_spec`: Lemma 7 for an explicit family). It depends only on `A`,
`n`, `β` and the parameters; the compression is an offline choice on the learned explicit graph.
`blocks` applies it to the programs of the hypothesis, chosen once for every size with
`Classical.choose` (`family`).
-/

set_option autoImplicit false

namespace CutQueryComplexity.DeterministicSparsifier.Blocks

open Finset

noncomputable section

/-! ### Budgeted trees as programs -/

/-- A budgeted tree as an unbudgeted program with the same queries. -/
def ofDTree {I A O : Type} : (q : ℕ) → DTree I A O q → Search.Comp I A O
  | 0, o => .pure o
  | _ + 1, Sum.inl o => .pure o
  | q + 1, Sum.inr (i, next) => .query i fun a => ofDTree q (next a)

/-- The converted program runs exactly like the tree, with the same output and cost. -/
theorem run_ofDTree {I A O : Type} (o : I → A) :
    ∀ (q : ℕ) (T : DTree I A O q), (ofDTree q T).run o = DTree.run o T
  | 0, _ => rfl
  | _ + 1, Sum.inl _ => rfl
  | q + 1, Sum.inr (i, next) => by
      simp only [ofDTree, Search.Comp.run, DTree.run, run_ofDTree o q]

theorem eval_ofDTree {I A O : Type} (o : I → A) (q : ℕ) (T : DTree I A O q) :
    (ofDTree q T).eval o = T.eval o := by
  rw [Search.Comp.eval, run_ofDTree, DTree.eval]

theorem cost_ofDTree {I A O : Type} (o : I → A) (q : ℕ) (T : DTree I A O q) :
    (ofDTree q T).cost o = T.cost o := by
  rw [Search.Comp.cost, run_ofDTree, DTree.cost]

/-! ### Rectangles -/

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The rectangle `w_G(X, Y)` of disjoint shores from three cut queries (`eq:rect`). -/
def rect (X Y : Finset V) : Search.Comp (Finset V) ℝ ℝ :=
  .query X fun a => .query Y fun b => .query (X ∪ Y) fun c => .pure ((a + b - c) / 2)

/-- On the honest oracle, `rect X Y` returns `w_G(X, Y)` for disjoint `X, Y` (`eq:rect`). -/
theorem rect_eval (G : WeightedGraph V) {X Y : Finset V} (h : Disjoint X Y) :
    (rect X Y).eval G.cut = G.cross X Y := by
  simp only [rect, Search.Comp.eval_query, Search.Comp.eval_pure]
  rw [G.cross_eq_three_cuts h]

omit [Fintype V] in
/-- A rectangle costs three queries on every oracle. -/
theorem rect_cost (o : Finset V → ℝ) (X Y : Finset V) : (rect X Y).cost o = 3 := by
  simp [rect]

/-! ### Pieces -/

/-- The piece of `G` between the blocks `X` and `Y`: the edges with one endpoint in `X` and the
other in `Y` (the internal edges of `X` when `Y = X`). -/
def pieceGraph (G : WeightedGraph V) (X Y : Finset V) : WeightedGraph V where
  w u v := if (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X) then G.w u v else 0
  symm u v := by
    rw [G.symm u v]
    congr 1
    exact propext ⟨fun h => h.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩),
      fun h => h.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)⟩
  nonneg u v := by
    split
    · exact G.nonneg u v
    · exact le_rfl
  diag v := by
    split
    · exact G.diag v
    · rfl

omit [Fintype V] in
theorem pieceGraph_w_eq_zero (G : WeightedGraph V) (X Y : Finset V) {u v : V}
    (hv : v ∉ X ∪ Y) : (pieceGraph G X Y).w u v = 0 := by
  simp only [pieceGraph]
  rw [ite_eq_right]
  intro h
  rcases h with h | h
  · exact hv (mem_union_right _ h.2) |>.elim
  · exact hv (mem_union_left _ h.2) |>.elim

/-- An internal piece: one rectangle. -/
theorem cut_pieceGraph_self (G : WeightedGraph V) (X S : Finset V) :
    (pieceGraph G X X).cut S = G.cross (S ∩ X) (X \ S) := by
  simp only [WeightedGraph.cut_eq_sum_ite, WeightedGraph.cross_eq_sum_ite, pieceGraph]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  by_cases huS : u ∈ S <;> by_cases huX : u ∈ X <;> by_cases hvS : v ∈ S <;>
    by_cases hvX : v ∈ X <;> simp [huS, huX, hvS, hvX]

/-- A bipartite piece between disjoint blocks: two rectangles. -/
theorem cut_pieceGraph_of_disjoint (G : WeightedGraph V) {X Y : Finset V} (h : Disjoint X Y)
    (S : Finset V) :
    (pieceGraph G X Y).cut S = G.cross (S ∩ X) (Y \ S) + G.cross (S ∩ Y) (X \ S) := by
  simp only [WeightedGraph.cut_eq_sum_ite, WeightedGraph.cross_eq_sum_ite, pieceGraph,
    ← sum_add_distrib]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have hu : u ∈ X → u ∉ Y := fun hx hy => disjoint_left.mp h hx hy
  have hv : v ∈ X → v ∉ Y := fun hx hy => disjoint_left.mp h hx hy
  by_cases huS : u ∈ S <;> by_cases huX : u ∈ X <;> by_cases huY : u ∈ Y <;>
    by_cases hvS : v ∈ S <;> by_cases hvX : v ∈ X <;> by_cases hvY : v ∈ Y <;>
    simp_all

/-- A cut of a piece: one rectangle for an internal piece, the sum of two rectangles for a
bipartite piece (at most six queries). -/
def pieceQuery (X Y S : Finset V) : Search.Comp (Finset V) ℝ ℝ :=
  if X = Y then rect (S ∩ X) (X \ S)
  else (rect (S ∩ X) (Y \ S)).bind fun r₁ => (rect (S ∩ Y) (X \ S)).map fun r₂ => r₁ + r₂

omit [Fintype V] in
theorem disjoint_inter_sdiff (S X Y : Finset V) : Disjoint (S ∩ X) (Y \ S) :=
  disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 (mem_inter.mp ha).1

/-- On the honest oracle, `pieceQuery X Y S` returns the cut of the piece with shore `S`, for
equal or disjoint blocks. -/
theorem pieceQuery_eval (G : WeightedGraph V) {X Y : Finset V} (hXY : X = Y ∨ Disjoint X Y)
    (S : Finset V) : (pieceQuery X Y S).eval G.cut = (pieceGraph G X Y).cut S := by
  unfold pieceQuery
  by_cases h : X = Y
  · subst h
    rw [ite_eq_left rfl, rect_eval G (disjoint_inter_sdiff S X X), cut_pieceGraph_self]
  · rw [ite_eq_right h, Search.Comp.eval_bind, Search.Comp.eval_map,
      rect_eval G (disjoint_inter_sdiff S X Y), rect_eval G (disjoint_inter_sdiff S Y X),
      cut_pieceGraph_of_disjoint G (hXY.resolve_left h)]

omit [Fintype V] in
/-- A piece cut costs at most six queries on every oracle. -/
theorem pieceQuery_cost_le (o : Finset V → ℝ) (X Y S : Finset V) :
    (pieceQuery X Y S).cost o ≤ 6 := by
  unfold pieceQuery
  split
  · rw [rect_cost]; norm_num
  · rw [Search.Comp.cost_bind, Search.Comp.cost_map, rect_cost, rect_cost]

/-! ### Running a program on a piece -/

variable {n : ℕ}

/-- The increasing enumeration `Fin |X ∪ Y| ↪ Fin n` of the vertex set of the piece. -/
def pieceEmb (X Y : Finset (Fin n)) : Fin (X ∪ Y).card ↪ Fin n :=
  ((X ∪ Y).orderEmbOfFin rfl).toEmbedding

theorem range_pieceEmb (X Y : Finset (Fin n)) : Set.range (pieceEmb X Y) = ↑(X ∪ Y) := by
  simp [pieceEmb]

theorem pieceGraph_w_of_not_range (G : WeightedGraph (Fin n)) (X Y : Finset (Fin n)) (u v : Fin n)
    (hv : v ∉ Set.range (pieceEmb X Y)) : (pieceGraph G X Y).w u v = 0 := by
  rw [range_pieceEmb] at hv
  exact pieceGraph_w_eq_zero G X Y (by exact_mod_cast hv)

/-- Run the program `A |X ∪ Y|` for graphs on `Fin |X ∪ Y|` on the piece `G[X, Y]`: each of its
queries is answered by `pieceQuery` (at most six queries to `G`) through the enumeration of
`X ∪ Y`, and the output is pushed back to `Fin n`. -/
def pieceProg (A : ∀ m : ℕ, Search.Comp (Finset (Fin m)) ℝ (WeightedGraph (Fin m)))
    (X Y : Finset (Fin n)) : Search.Comp (Finset (Fin n)) ℝ (WeightedGraph (Fin n)) :=
  ((A (X ∪ Y).card).subst fun S => pieceQuery X Y (S.map (pieceEmb X Y))).map
    (pushGraph (pieceEmb X Y))

/-- The simulated oracle answers the cut queries of the pulled-back piece exactly. -/
theorem pieceQuery_map_eval (G : WeightedGraph (Fin n)) {X Y : Finset (Fin n)}
    (hXY : X = Y ∨ Disjoint X Y) (S : Finset (Fin (X ∪ Y).card)) :
    (pieceQuery X Y (S.map (pieceEmb X Y))).eval G.cut =
      (comapGraph (pieceEmb X Y) (pieceGraph G X Y)).cut S := by
  rw [pieceQuery_eval G hXY, cut_comapGraph _ _ (pieceGraph_w_of_not_range G X Y)]

theorem pieceProg_eval (A : ∀ m : ℕ, Search.Comp (Finset (Fin m)) ℝ (WeightedGraph (Fin m)))
    (G : WeightedGraph (Fin n)) {X Y : Finset (Fin n)} (hXY : X = Y ∨ Disjoint X Y) :
    (pieceProg A X Y).eval G.cut = pushGraph (pieceEmb X Y)
      ((A (X ∪ Y).card).eval (comapGraph (pieceEmb X Y) (pieceGraph G X Y)).cut) := by
  rw [pieceProg, Search.Comp.eval_map,
    Search.Comp.eval_subst _ _ _ (pieceQuery_map_eval G hXY)]

theorem pieceProg_cost_le (A : ∀ m : ℕ, Search.Comp (Finset (Fin m)) ℝ (WeightedGraph (Fin m)))
    (G : WeightedGraph (Fin n)) {X Y : Finset (Fin n)} (hXY : X = Y ∨ Disjoint X Y) :
    (pieceProg A X Y).cost G.cut ≤
      6 * (A (X ∪ Y).card).cost (comapGraph (pieceEmb X Y) (pieceGraph G X Y)).cut := by
  rw [pieceProg, Search.Comp.cost_map]
  exact Search.Comp.cost_subst_le _ _ _ (pieceQuery_map_eval G hXY)
    (fun S => pieceQuery_cost_le _ _ _ _) _

/-- On at most one vertex every graph is zero. -/
theorem quad_eq_zero_of_card_le_one {W : Type} [Fintype W] (H : WeightedGraph W)
    (hW : Fintype.card W ≤ 1) (x : W → ℝ) : quad H x = 0 := by
  unfold quad
  have : ∀ i j : W, H.w i j = 0 := fun i j => by
    rw [Fintype.card_le_one_iff.mp hW i j, H.diag]
  simp [this]

/-- **One piece.** If every program `A m'`, `2 ≤ m' ≤ M`, approximates within `α`, and every
`A m'`, `m' ≤ M`, costs at most `κ`, then on a piece with at most `M` vertices the simulated run
approximates the piece within `α` and costs at most `6 κ` queries to `G`. -/
theorem pieceProg_spec (A : ∀ m : ℕ, Search.Comp (Finset (Fin m)) ℝ (WeightedGraph (Fin m)))
    {M : ℕ} {α κ : ℝ}
    (hspec : ∀ m', 2 ≤ m' → m' ≤ M → ∀ H : WeightedGraph (Fin m'),
      SpectralApprox H ((A m').eval H.cut) α)
    (hcost : ∀ m', m' ≤ M → ∀ H : WeightedGraph (Fin m'), ((A m').cost H.cut : ℝ) ≤ κ)
    (G : WeightedGraph (Fin n)) {X Y : Finset (Fin n)} (hXY : X = Y ∨ Disjoint X Y)
    (hM : (X ∪ Y).card ≤ M) :
    SpectralApprox (pieceGraph G X Y) ((pieceProg A X Y).eval G.cut) α ∧
      ((pieceProg A X Y).cost G.cut : ℝ) ≤ 6 * κ := by
  refine ⟨?_, ?_⟩
  · rw [pieceProg_eval A G hXY]
    by_cases h2 : 2 ≤ (X ∪ Y).card
    · exact SpectralApprox.pushGraph (pieceGraph_w_of_not_range G X Y)
        (hspec _ h2 hM _)
    · intro x
      have hc : Fintype.card (Fin (X ∪ Y).card) ≤ 1 := by simp; omega
      rw [quad_pushGraph, quad_eq_zero_of_card_le_one _ hc,
        ← quad_comapGraph (pieceEmb X Y) _ (pieceGraph_w_of_not_range G X Y) x,
        quad_eq_zero_of_card_le_one _ hc, mul_zero]
      exact ⟨le_rfl, le_rfl⟩
  · have h1 := pieceProg_cost_le A G hXY
    have h2 := hcost _ hM (comapGraph (pieceEmb X Y) (pieceGraph G X Y))
    calc ((pieceProg A X Y).cost G.cut : ℝ)
        ≤ ((6 * (A (X ∪ Y).card).cost
            (comapGraph (pieceEmb X Y) (pieceGraph G X Y)).cut : ℕ) : ℝ) := by
          exact_mod_cast h1
      _ ≤ 6 * κ := by push_cast; linarith

/-! ### Blocks and the partition of the edges into pieces -/

/-- The block `B_i = {u : ⌊u/k⌋ = i}` of `k` consecutive labels. -/
def block (n k i : ℕ) : Finset (Fin n) := univ.filter fun u => u.val / k = i

@[simp] theorem mem_block {n k i : ℕ} (u : Fin n) : u ∈ block n k i ↔ u.val / k = i := by
  simp [block]

/-- A block has at most `k` vertices. -/
theorem card_block_le (n k i : ℕ) (hk : 0 < k) : (block n k i).card ≤ k := by
  calc (block n k i).card ≤ (range k).card := by
        apply card_le_card_of_injOn (fun u => u.val % k)
        · intro u _
          simp only [coe_range, Set.mem_Iio]
          exact Nat.mod_lt _ hk
        · intro u hu u' hu' he
          simp only [coe_filter, block, mem_univ, true_and, Set.mem_ofPred_eq] at hu hu'
          apply Fin.ext
          rw [← Nat.div_add_mod u.val k, ← Nat.div_add_mod u'.val k, hu, hu']
          simp only at he
          rw [he]
    _ = k := card_range k

/-- Distinct blocks are disjoint, and equal indices give equal blocks. -/
theorem block_eq_or_disjoint (n k i j : ℕ) : block n k i = block n k j ∨
    Disjoint (block n k i) (block n k j) := by
  by_cases h : i = j
  · exact Or.inl (by rw [h])
  · refine Or.inr (disjoint_left.mpr fun u hi hj => h ?_)
    rw [mem_block] at hi hj
    rw [← hi, ← hj]

/-- The number `⌈n/k⌉` of blocks of `k` consecutive labels covering `n` vertices. -/
def numBlocks (n k : ℕ) : ℕ := (n + k - 1) / k

/-- The blocks `B_0, …, B_{⌈n/k⌉−1}` cover all vertices. -/
theorem le_mul_numBlocks {n k : ℕ} (hk : 0 < k) : n ≤ k * numBlocks n k := by
  unfold numBlocks
  have h1 := Nat.div_add_mod (n + k - 1) k
  have h2 := Nat.mod_lt (n + k - 1) hk
  omega

theorem numBlocks_le {n k : ℕ} (hk : 0 < k) (hn : 1 ≤ n) : numBlocks n k ≤ n := by
  unfold numBlocks
  apply Nat.div_le_of_le_mul
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have : k' ≤ k' * n := Nat.le_mul_of_pos_right k' hn
  rw [Nat.add_mul, one_mul]
  omega

theorem numBlocks_mul_le (n k : ℕ) : numBlocks n k * k ≤ n + k - 1 := Nat.div_mul_le_self _ _

/-- The pieces `(i, j)` with `i ≤ j < N`. -/
def pieces (N : ℕ) : Finset (ℕ × ℕ) := (range N ×ˢ range N).filter fun p => p.1 ≤ p.2

theorem card_pieces_le (N : ℕ) : (pieces N).card ≤ N * N := by
  calc (pieces N).card ≤ (range N ×ˢ range N).card := card_filter_le _ _
    _ = N * N := by rw [card_product, card_range]

/-- **The pieces partition the edges.** If every vertex lies in one of the blocks
`B_0, …, B_{N-1}`, the piece graphs `G[B_i, B_j]`, `i ≤ j < N`, sum to `G`. -/
theorem sum_pieceGraph (G : WeightedGraph (Fin n)) {k N : ℕ} (hk : 0 < k) (hN : n ≤ k * N) :
    WeightedGraph.sumGraphs ((pieces N).toList.map
      fun p => pieceGraph G (block n k p.1) (block n k p.2)) = G := by
  ext u v
  rw [WeightedGraph.sumGraphs_w, List.map_map]
  change (List.map (fun p : ℕ × ℕ => (pieceGraph G (block n k p.1) (block n k p.2)).w u v)
    (pieces N).toList).sum = G.w u v
  rw [Finset.sum_map_toList]
  have hlt : ∀ w : Fin n, w.val / k < N := fun w =>
    (Nat.div_lt_iff_lt_mul hk).mpr (by have := w.isLt; nlinarith)
  obtain ⟨i₀, hi₀⟩ : ∃ i, u.val / k = i := ⟨_, rfl⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j, v.val / k = j := ⟨_, rfl⟩
  have hi : i₀ < N := hi₀ ▸ hlt u
  have hj : j₀ < N := hj₀ ▸ hlt v
  have hmem : (min i₀ j₀, max i₀ j₀) ∈ pieces N := by
    simp only [pieces, mem_filter, mem_product, mem_range]
    exact ⟨⟨by omega, by omega⟩, min_le_max⟩
  rw [sum_eq_single (min i₀ j₀, max i₀ j₀)]
  · simp only [pieceGraph, mem_block, hi₀, hj₀]
    rw [ite_eq_left]
    rcases le_total i₀ j₀ with h | h
    · left; exact ⟨(min_eq_left h).symm, (max_eq_right h).symm⟩
    · right; exact ⟨(max_eq_left h).symm, (min_eq_right h).symm⟩
  · rintro ⟨p₁, p₂⟩ hp hne
    simp only [pieceGraph, mem_block, hi₀, hj₀]
    rw [ite_eq_right]
    intro hc
    apply hne
    simp only [pieces, mem_filter] at hp
    have hle : p₁ ≤ p₂ := hp.2
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1 h2
      rw [min_eq_left hle, max_eq_right hle]
    · subst h1 h2
      rw [min_eq_right hle, max_eq_left hle]
  · intro h; exact absurd hmem h

/-! ### The program for large targets -/

/-- The program of Lemma 7 for `β ≥ 16a`: run the piece programs on all pieces `(i, j)`,
`i ≤ j < N`, of the blocks of `k` consecutive labels, sum the pushed-back outputs, and compress
the explicit sum with Proposition 4 (`d = 36`). -/
def blocksProg (A : ∀ m : ℕ, Search.Comp (Finset (Fin m)) ℝ (WeightedGraph (Fin m)))
    (n k N : ℕ) : Search.Comp (Finset (Fin n)) ℝ (WeightedGraph (Fin n)) :=
  (Search.Comp.mapList (fun p : ℕ × ℕ => pieceProg A (block n k p.1) (block n k p.2))
    (pieces N).toList).map fun Hs => BSS.compress (WeightedGraph.sumGraphs Hs)

/-- **The program for large targets.** With blocks of size `k ≥ 1` covering the `n` vertices
(`n ≤ k N`), and programs `A m'` for every `m' ≤ M`, `2k ≤ M`, that approximate within `α` and
cost at most `κ`, the output has at most `36 (n − 1)` positive edges, approximates `G` within
`(49/25) α`, and the run costs at most `6 κ N²` queries. -/
theorem blocksProg_spec (A : ∀ m : ℕ, Search.Comp (Finset (Fin m)) ℝ (WeightedGraph (Fin m)))
    {k N M : ℕ} {α κ : ℝ} (hk : 0 < k) (hN : n ≤ k * N) (hkM : 2 * k ≤ M)
    (hspec : ∀ m', 2 ≤ m' → m' ≤ M → ∀ H : WeightedGraph (Fin m'),
      SpectralApprox H ((A m').eval H.cut) α)
    (hcost : ∀ m', m' ≤ M → ∀ H : WeightedGraph (Fin m'), ((A m').cost H.cut : ℝ) ≤ κ)
    (G : WeightedGraph (Fin n)) :
    ((blocksProg A n k N).eval G.cut).edgeCount ≤ 36 * (n - 1) ∧
      SpectralApprox G ((blocksProg A n k N).eval G.cut) (α * (49 / 25)) ∧
      ((blocksProg A n k N).cost G.cut : ℝ) ≤ ((N * N : ℕ) : ℝ) * (6 * κ) := by
  have hpiece : ∀ p : ℕ × ℕ,
      SpectralApprox (pieceGraph G (block n k p.1) (block n k p.2))
        ((pieceProg A (block n k p.1) (block n k p.2)).eval G.cut) α ∧
      ((pieceProg A (block n k p.1) (block n k p.2)).cost G.cut : ℝ) ≤ 6 * κ := fun p =>
    pieceProg_spec A hspec hcost G (block_eq_or_disjoint n k p.1 p.2)
      ((card_union_le _ _).trans (by
        have := card_block_le n k p.1 hk
        have := card_block_le n k p.2 hk
        omega))
  have heval : (blocksProg A n k N).eval G.cut = BSS.compress (WeightedGraph.sumGraphs
      ((pieces N).toList.map fun p =>
        (pieceProg A (block n k p.1) (block n k p.2)).eval G.cut)) := by
    simp only [blocksProg, Search.Comp.eval_map, Search.Comp.eval_mapList]
  refine ⟨?_, ?_, ?_⟩
  · rw [heval]
    simpa using BSS.compress_edgeCount (WeightedGraph.sumGraphs
      ((pieces N).toList.map fun p => (pieceProg A (block n k p.1) (block n k p.2)).eval G.cut))
  · rw [heval]
    have hsum := SpectralApprox.sumGraphs_map (pieces N).toList
      (F := fun p => pieceGraph G (block n k p.1) (block n k p.2))
      (F' := fun p => (pieceProg A (block n k p.1) (block n k p.2)).eval G.cut)
      (fun p _ => (hpiece p).1)
    rw [sum_pieceGraph G hk hN] at hsum
    exact hsum.trans (BSS.compress_spectral _)
  · have hκ : 0 ≤ κ := le_trans (Nat.cast_nonneg _) (hcost 0 (Nat.zero_le _) 0)
    simp only [blocksProg, Search.Comp.cost_map, Search.Comp.cost_mapList, Nat.cast_list_sum,
      List.map_map]
    rw [show (List.map (Nat.cast ∘ fun p : ℕ × ℕ =>
        (pieceProg A (block n k p.1) (block n k p.2)).cost G.cut) (pieces N).toList).sum =
        ∑ p ∈ pieces N, ((pieceProg A (block n k p.1) (block n k p.2)).cost G.cut : ℝ) from
      Finset.sum_map_toList _ _]
    calc (∑ p ∈ pieces N, ((pieceProg A (block n k p.1) (block n k p.2)).cost G.cut : ℝ))
        ≤ (pieces N).card • (6 * κ) := sum_le_card_nsmul _ _ _ fun p _ => (hpiece p).2
      _ = ((pieces N).card : ℝ) * (6 * κ) := nsmul_eq_mul _ _
      _ ≤ ((N * N : ℕ) : ℝ) * (6 * κ) := by
        gcongr
        exact_mod_cast card_pieces_le N

/-! ### The program for small targets -/

/-- Exact learning followed by compression: the library's `reconstruct` learns every weight from
three cuts (Lemma 3(a)) with `n + C(n, 2)` queries, and Proposition 4 with `d = 36` compresses the
learned graph offline. -/
def learnProg (n : ℕ) : Search.Comp (Finset (Fin n)) ℝ (WeightedGraph (Fin n)) :=
  (ofDTree _ (reconstruct (V := Fin n))).map BSS.compress

/-- On the honest oracle, `learnProg` returns the compression of `G` itself. -/
theorem learnProg_eval (G : WeightedGraph (Fin n)) :
    (learnProg n).eval G.cut = BSS.compress G := by
  rw [learnProg, Search.Comp.eval_map, eval_ofDTree, DTree.eval, reconstruct_run]

/-- `learnProg` makes `n + C(n, 2)` queries. -/
theorem learnProg_cost (G : WeightedGraph (Fin n)) :
    (learnProg n).cost G.cut = n + n.choose 2 := by
  rw [learnProg, Search.Comp.cost_map, cost_ofDTree, DTree.cost, reconstruct_run,
    Fintype.card_fin]

/-- `n + C(n, 2) ≤ n²`. -/
theorem add_choose_two_le (n : ℕ) : n + n.choose 2 ≤ n * n := by
  rw [Nat.choose_two_right]
  have := Nat.div_le_self (n * (n - 1)) 2
  rcases n with _ | n
  · simp
  · simp only [Nat.add_sub_cancel] at this ⊢
    nlinarith

/-! ### Parameters -/

/-- The choice `m = ⌊(β/(2a))^{1/(1−t)}⌋` of the proof of Lemma 7: for `16 a ≤ β ≤ n^{1−t}`,
`8 ≤ m ≤ n`, `a m^{1−t} ≤ β/2` and `m^{1−t} ≥ β/(4a)`. -/
theorem params {t a β : ℝ} {n : ℕ} (ht0 : 0 < t) (ht : t ≤ 1 / 2) (ha : 1 ≤ a)
    (h16 : 16 * a ≤ β) (hβn : β ≤ (n : ℝ) ^ (1 - t)) :
    8 ≤ ⌊(β / (2 * a)) ^ (1 / (1 - t))⌋₊ ∧ ⌊(β / (2 * a)) ^ (1 / (1 - t))⌋₊ ≤ n ∧
      a * (⌊(β / (2 * a)) ^ (1 / (1 - t))⌋₊ : ℝ) ^ (1 - t) ≤ β / 2 ∧
      β / (4 * a) ≤ (⌊(β / (2 * a)) ^ (1 / (1 - t))⌋₊ : ℝ) ^ (1 - t) := by
  have ha0 : 0 < a := by linarith
  have h1t : 0 < 1 - t := by linarith
  set y := β / (2 * a) with hy
  set e := 1 / (1 - t) with he
  set X := y ^ e with hX
  have hy8 : 8 ≤ y := by rw [hy, le_div_iff₀ (by positivity)]; linarith
  have he1 : 1 ≤ e := by rw [he, le_div_iff₀ h1t]; linarith
  have hXy : y ≤ X := by
    calc y = y ^ (1 : ℝ) := (Real.rpow_one y).symm
      _ ≤ y ^ e := Real.rpow_le_rpow_of_exponent_le (by linarith) he1
  have hX8 : 8 ≤ X := le_trans hy8 hXy
  have hXpow : X ^ (1 - t) = y := by
    rw [hX, ← Real.rpow_mul (by linarith), he, one_div, inv_mul_cancel₀ h1t.ne', Real.rpow_one]
  have hmX : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hXm : X < ⌊X⌋₊ + 1 := Nat.lt_floor_add_one X
  refine ⟨Nat.le_floor (by norm_num; linarith), ?_, ?_, ?_⟩
  · have hyn : y ≤ (n : ℝ) ^ (1 - t) := by
      have := Real.rpow_nonneg (Nat.cast_nonneg n) (1 - t)
      rw [hy, div_le_iff₀ (by positivity)]
      nlinarith
    have hXn : X ≤ n := by
      calc X = y ^ e := rfl
        _ ≤ ((n : ℝ) ^ (1 - t)) ^ e := Real.rpow_le_rpow (by linarith) hyn (by positivity)
        _ = n := by
          rw [← Real.rpow_mul (Nat.cast_nonneg n), he, one_div, mul_inv_cancel₀ h1t.ne',
            Real.rpow_one]
    exact_mod_cast hmX.trans hXn
  · have h := Real.rpow_le_rpow (Nat.cast_nonneg _) hmX h1t.le
    rw [hXpow, hy] at h
    calc a * (⌊X⌋₊ : ℝ) ^ (1 - t) ≤ a * (β / (2 * a)) := mul_le_mul_of_nonneg_left h ha0.le
      _ = β / 2 := by field_simp
  · have hXm2 : X / 2 ≤ ⌊X⌋₊ := by linarith
    have h2 : (X / 2) ^ (1 - t) ≤ (⌊X⌋₊ : ℝ) ^ (1 - t) :=
      Real.rpow_le_rpow (by linarith) hXm2 h1t.le
    rw [Real.div_rpow (by linarith) (by norm_num), hXpow] at h2
    have h22 : (2 : ℝ) ^ (1 - t) ≤ 2 := by
      calc (2 : ℝ) ^ (1 - t) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    have h2pos : 0 < (2 : ℝ) ^ (1 - t) := by positivity
    calc β / (4 * a) = y / 2 := by rw [hy]; field_simp; ring
      _ ≤ y / 2 ^ (1 - t) := div_le_div_of_nonneg_left (by linarith) h2pos h22
      _ ≤ (⌊X⌋₊ : ℝ) ^ (1 - t) := h2

/-! ### Lemma 7 -/

/-- The absolute constant of Lemma 7 (`lem:block`). -/
def Cblk : ℝ := 400

theorem Cblk_eq : Cblk = 400 := rfl

/-- The hypothesis of Lemma 7 for one size `m`: a program for graphs on `m` vertices with factor
`a m^{1−t}` and at most `b m^{1+t}` queries. -/
def GoodProg (t a b : ℝ) (m : ℕ) (P : Search.Comp (Finset (Fin m)) ℝ (WeightedGraph (Fin m))) :
    Prop :=
  ∀ G : WeightedGraph (Fin m), SpectralApprox G (P.eval G.cut) (a * (m : ℝ) ^ (1 - t)) ∧
    (P.cost G.cut : ℝ) ≤ b * (m : ℝ) ^ (1 + t)

/-- The programs of the hypothesis of Lemma 7, chosen once for every size (`Classical.choose`
of the hypothesis, which does not mention the hidden graph), and the empty program below two
vertices. -/
def family {t a b : ℝ} (hP : ∀ m : ℕ, 2 ≤ m → ∃ P, GoodProg t a b m P) (m : ℕ) :
    Search.Comp (Finset (Fin m)) ℝ (WeightedGraph (Fin m)) :=
  if h : 2 ≤ m then Classical.choose (hP m h) else .pure 0

theorem family_good {t a b : ℝ} (hP : ∀ m : ℕ, 2 ≤ m → ∃ P, GoodProg t a b m P) {m : ℕ}
    (h : 2 ≤ m) : GoodProg t a b m (family hP m) := by
  rw [family, dite_eq_left h]
  exact Classical.choose_spec (hP m h)

/-- **The program of Lemma 7** for `n` vertices and target `β`, with the programs `A m'` for the
pieces given as data: if `β < 16 a`, exact learning followed by compression (`learnProg`);
otherwise the block program `blocksProg A n k N` with `m = ⌊(β/(2a))^{1/(1−t)}⌋`, blocks of
`k = ⌊m/2⌋` consecutive labels and `N = ⌈n/k⌉` blocks. It depends only on `A`, `t`, `a`, `n`
and `β`. -/
def blocksT (A : ∀ m : ℕ, Search.Comp (Finset (Fin m)) ℝ (WeightedGraph (Fin m))) (t a : ℝ)
    (n : ℕ) (β : ℝ) : Search.Comp (Finset (Fin n)) ℝ (WeightedGraph (Fin n)) :=
  if β < 16 * a then learnProg n
  else blocksProg A n (⌊(β / (2 * a)) ^ (1 / (1 - t))⌋₊ / 2)
    (numBlocks n (⌊(β / (2 * a)) ^ (1 / (1 - t))⌋₊ / 2))

/-- **Lemma 7 for an explicit family of programs** (det-sparsifier.tex, `lem:block`). Let
`0 < t ≤ 1/2` and `a, b ≥ 1`, and let `A m'` be programs such that `A m'` satisfies the hypothesis
of Lemma 7 (`GoodProg`: factor `a m'^{1−t}`, at most `b m'^{1+t}` queries on every honest oracle)
for every `m' ≥ 2`, and makes no query for `m' < 2` (e.g. the empty program). Then for every
`n ≥ 2` and `2 ≤ β ≤ n^{1−t}`, the program `blocksT A t a n β` returns on every honest oracle a
graph with at most `36 (n − 1)` positive edges and `G ⪯ H ⪯ β G`, with at most
`Cblk a b n²/β` queries, `Cblk = 400`.

Proof as in the paper. If `β < 16 a`, learn `G` exactly with `n + C(n, 2) ≤ n²` queries and
compress with Proposition 4 (`d = 36`, factor `49/25 ≤ 2 ≤ β`). Otherwise put
`m = ⌊(β/(2a))^{1/(1−t)}⌋` (`8 ≤ m ≤ n`, `a m^{1−t} ≤ β/2`, `m^{1−t} ≥ β/(4a)`), cut the labels
into `N = ⌈n/k⌉` blocks of `k = ⌊m/2⌋` consecutive labels (the last one possibly shorter), run
the given program of the piece's size on each internal and each bipartite piece through simulated
queries (at most six per piece cut), sum the outputs (`G ⪯ Σ ⪯ (β/2) G`) and compress
(`(β/2)(49/25) ≤ β`). The cost is at most `6 b m^{1+t} N² ≤ 384 a b n²/β` since `N m ≤ 4 n`. -/
theorem blocksT_spec (A : ∀ m : ℕ, Search.Comp (Finset (Fin m)) ℝ (WeightedGraph (Fin m)))
    (t a b : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hA : ∀ m : ℕ, 2 ≤ m → GoodProg t a b m (A m))
    (hA0 : ∀ m : ℕ, m < 2 → ∀ H : WeightedGraph (Fin m), (A m).cost H.cut = 0)
    {n : ℕ} (hn : 2 ≤ n) {β : ℝ} (hβ2 : 2 ≤ β) (hβn : β ≤ (n : ℝ) ^ (1 - t))
    (G : WeightedGraph (Fin n)) :
    ((blocksT A t a n β).eval G.cut).edgeCount ≤ 36 * (n - 1) ∧
      SpectralApprox G ((blocksT A t a n β).eval G.cut) β ∧
      ((blocksT A t a n β).cost G.cut : ℝ) ≤ Cblk * a * b * (n : ℝ) ^ 2 / β := by
  have hβ0 : 0 < β := by linarith
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  by_cases hsmall : β < 16 * a
  · -- small targets: learn exactly and compress
    rw [blocksT, ite_eq_left hsmall, learnProg_eval, learnProg_cost]
    refine ⟨by simpa using BSS.compress_edgeCount G,
      (BSS.compress_spectral G).mono (by linarith), ?_⟩
    have h1 : ((n + n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast add_choose_two_le n
    have hβC : β ≤ Cblk * a * b := by
      unfold Cblk
      nlinarith
    calc ((n + n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := h1
      _ = β * (n : ℝ) ^ 2 / β := by field_simp
      _ ≤ Cblk * a * b * (n : ℝ) ^ 2 / β := by gcongr
  · -- large targets: blocks
    rw [blocksT, ite_eq_right hsmall]
    push Not at hsmall
    obtain ⟨hm8, hmn, hup, hlow⟩ := params ht0 ht ha hsmall hβn
    set m := ⌊(β / (2 * a)) ^ (1 / (1 - t))⌋₊
    have hk0 : 0 < m / 2 := by omega
    have hkN : n ≤ m / 2 * numBlocks n (m / 2) := le_mul_numBlocks hk0
    have hkM : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
    have h1t : 0 ≤ 1 - t := by linarith
    have h1t' : 0 ≤ 1 + t := by linarith
    -- the given programs, for sizes at most `m`
    have hspec : ∀ m', 2 ≤ m' → m' ≤ m → ∀ H : WeightedGraph (Fin m'),
        SpectralApprox H ((A m').eval H.cut) (β / 2) := by
      intro m' h2 hle H
      refine ((hA m' h2) H).1.mono ?_
      calc a * (m' : ℝ) ^ (1 - t) ≤ a * (m : ℝ) ^ (1 - t) := by gcongr
        _ ≤ β / 2 := hup
    have hcost : ∀ m', m' ≤ m → ∀ H : WeightedGraph (Fin m'),
        ((A m').cost H.cut : ℝ) ≤ b * (m : ℝ) ^ (1 + t) := by
      intro m' hle H
      by_cases h2 : 2 ≤ m'
      · calc ((A m').cost H.cut : ℝ) ≤ b * (m' : ℝ) ^ (1 + t) := ((hA m' h2) H).2
          _ ≤ b * (m : ℝ) ^ (1 + t) := by gcongr
      · rw [hA0 m' (by omega) H, Nat.cast_zero]
        positivity
    obtain ⟨hE, hS, hC⟩ := blocksProg_spec A hk0 hkN hkM hspec hcost G
    refine ⟨hE, hS.mono (by linarith), ?_⟩
    -- the cost: `6 b m^{1+t} N² ≤ 384 a b n²/β`
    set N := numBlocks n (m / 2)
    have hNm : N * m ≤ 4 * n := by
      have h1 : N * (m / 2) ≤ n + m / 2 - 1 := numBlocks_mul_le n (m / 2)
      have h2 : N ≤ n := numBlocks_le hk0 (by omega)
      have hm : m ≤ 2 * (m / 2) + 1 := by omega
      calc N * m ≤ N * (2 * (m / 2) + 1) := Nat.mul_le_mul_left _ hm
        _ = 2 * (N * (m / 2)) + N := by ring
        _ ≤ 4 * n := by omega
    have hNm' : (N : ℝ) * m ≤ 4 * n := by exact_mod_cast hNm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hPQ : (m : ℝ) ^ (1 - t) * (m : ℝ) ^ (1 + t) = (m : ℝ) ^ 2 := by
      rw [← Real.rpow_add hm0, show (1 - t) + (1 + t) = ((2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    have hβP : β ≤ 4 * a * (m : ℝ) ^ (1 - t) := by
      rw [div_le_iff₀ (by positivity)] at hlow
      linarith
    have hQ : 0 ≤ (m : ℝ) ^ (1 + t) := by positivity
    have hNN : (0 : ℝ) ≤ (N : ℝ) * m := by positivity
    refine hC.trans ?_
    rw [le_div_iff₀ hβ0]
    calc ((N * N : ℕ) : ℝ) * (6 * (b * (m : ℝ) ^ (1 + t))) * β
        ≤ ((N * N : ℕ) : ℝ) * (6 * (b * (m : ℝ) ^ (1 + t))) * (4 * a * (m : ℝ) ^ (1 - t)) := by
          gcongr
      _ = 24 * a * b * (N : ℝ) ^ 2 * ((m : ℝ) ^ (1 - t) * (m : ℝ) ^ (1 + t)) := by
          push_cast; ring
      _ = 24 * a * b * ((N : ℝ) * m) ^ 2 := by rw [hPQ]; ring
      _ ≤ 24 * a * b * (4 * n) ^ 2 := by gcongr
      _ = 384 * a * b * (n : ℝ) ^ 2 := by ring
      _ ≤ Cblk * a * b * (n : ℝ) ^ 2 := by
          unfold Cblk
          gcongr
          norm_num

/-- **Lemma 7** of det-sparsifier.tex (`lem:block`). Let `0 < t ≤ 1/2` and `a, b ≥ 1`. If for
every `m ≥ 2` some program learns, for every graph on `m` vertices, an explicit graph within factor
`a m^{1−t}` in the Loewner order using at most `b m^{1+t}` queries, then `𝒯(t, C a b)` holds
with the absolute constant `C = Cblk = 400`: the program for `n` vertices and target `β` is
`blocksT (family hP) t a n β` (`blocksT_spec`), with the programs of the hypothesis chosen once
for every size (`family`). A use that has an explicit family of programs should call `blocksT`
and `blocksT_spec` directly, so that the program run on the blocks is that family. -/
theorem blocks (t a b : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hP : ∀ m : ℕ, 2 ≤ m → ∃ P : Search.Comp (Finset (Fin m)) ℝ (WeightedGraph (Fin m)),
      ∀ G : WeightedGraph (Fin m), SpectralApprox G (P.eval G.cut) (a * (m : ℝ) ^ (1 - t)) ∧
        (P.cost G.cut : ℝ) ≤ b * (m : ℝ) ^ (1 + t)) :
    TStatement t (Cblk * a * b) := by
  intro n hn β hβ2 hβn
  refine ⟨blocksT (family hP) t a n β, fun G => ?_⟩
  refine blocksT_spec (family hP) t a b ht0 ht ha hb (fun m hm => family_good hP hm)
    (fun m hm H => ?_) hn hβ2 hβn G
  have hpure : family hP m = .pure 0 := by
    unfold family
    exact dite_eq_right (by omega)
  rw [hpure, Search.Comp.cost_pure]

end
end CutQueryComplexity.DeterministicSparsifier.Blocks
