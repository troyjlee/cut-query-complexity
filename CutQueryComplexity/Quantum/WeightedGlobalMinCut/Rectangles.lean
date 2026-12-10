import CutQueryComplexity.Quantum.WeightedGlobalMinCut.Basic
import CutQueryComplexity.TwoRespecting.Main

set_option autoImplicit false

/-! # Rectangles of candidate shores, chosen offline from `H` (plan, step 2)

For a rooted spanning tree `T` and an explicit graph `H`, a list of **rectangles** of shores,
chosen without any query:

* every one-edge shore `A_e` (a `1 × 1` rectangle);
* for each ordered pair `(P, Q)` of distinct heavy paths, the nested and the independent
  rectangle of the existing two-respecting search (`TwoRespecting.rect1_monge`,
  `TwoRespecting.rect3_monge`), with the interest sets computed from `H`: `f` is
  *interesting* to `e` when `3 I^H_{ef} ≥ c^H_e`, where `I_{ef}` is the weight crossing both
  fundamental cuts (`Interesting`);
* the same-path pairs, by halving each heavy path (`halving`).

Every rectangle is **valid** (`Rect.Valid`): at least one row and one column, every cell a
proper shore, and the true cut values Monge for *every* weighted graph. If `G` is approximated
by `H` and a minimum cut `S` of `G` is a root-avoiding two-respecting shore of `T`
(`T.IsTwoRespShore S`: a subtree, or the symmetric difference of two subtrees), then `S` is a
cell (`treeRects_cover`); the endpoint applies this to `S` or to its complement. When the
fundamental cut of `e` has positive `H`-weight, the interest set of `e` has size `O(log n)`
(`card_interestH_le`): the endpoint masses of the `H`-edges crossing `e` total `2 c^H_e`, and
the inclusion-minimal subtrees holding a third of `c^H_e` are disjoint, so at most six; every
interesting edge lies above one of them or above `e`. (With a zero fundamental cut every edge is
interesting.) Hence, when every fundamental cut of `T` has positive `H`-weight, the rows and
columns of all rectangles of one tree add up to `O(n log n)` (`sum_size_treeRects_le`).
-/

namespace CutQueryComplexity.Quantum.WeightedGlobalMinCut

open TwoRespecting RootedTree WeightedGraph

noncomputable section

/-- A rectangle of candidate shores: cell `(i, j)` for `i < rows`, `j < cols`. -/
structure Rect (V : Type) where
  rows : ℕ
  cols : ℕ
  cell : ℕ → ℕ → Finset V

namespace Rect

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The true cut values are Monge, for every weighted graph. -/
def Monge (R : Rect V) : Prop :=
  ∀ G : WeightedGraph V, ∀ i i' j j', i < i' → i' < R.rows → j < j' → j' < R.cols →
    G.cut (R.cell i j) + G.cut (R.cell i' j') ≤ G.cut (R.cell i j') + G.cut (R.cell i' j)

/-- Every cell is a proper shore. -/
def Proper (R : Rect V) : Prop := ∀ i < R.rows, ∀ j < R.cols, ProperShore (R.cell i j)

/-- A valid rectangle: nonempty, Monge and proper. -/
def Valid (R : Rect V) : Prop := 0 < R.rows ∧ 0 < R.cols ∧ R.Monge ∧ R.Proper

/-- Rows plus columns. -/
def size (R : Rect V) : ℕ := R.rows + R.cols

end Rect

variable {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]

/-! ## Rectangles from sorted lists of tree edges -/

section ListRect

variable (T : RootedTree V)

/-- The rectangle of pair shores `A_r ∆ A_c` for rows `r` and columns `c`. -/
def listRect {κ : Type} (toV : κ → V) (rows : List (Pre T)) (cols : List κ) : Rect V where
  rows := rows.length
  cols := cols.length
  cell i j := match rows[i]?, cols[j]? with
    | some r, some c => T.pairShore r.val (toV c)
    | _, _ => ∅

variable {T}

omit [LinearOrder V] in
theorem listRect_cell {κ : Type} (toV : κ → V) (rows : List (Pre T)) (cols : List κ) {i j : ℕ}
    (hi : i < rows.length) (hj : j < cols.length) :
    (listRect T toV rows cols).cell i j = T.pairShore rows[i].val (toV cols[j]) := by
  simp [listRect, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]

/-- The list form of the Monge property (`Search.IsMonge`) gives the index form. -/
theorem listRect_monge {κ : Type} [LinearOrder κ] (toV : κ → V) {rows : List (Pre T)}
    {cols : List κ} (hR : rows.Pairwise (· < ·)) (hC : cols.Pairwise (· < ·))
    (hM : ∀ G : WeightedGraph V, Search.IsMonge (fun r c => T.pairCut G r.val (toV c)) rows cols) :
    (listRect T toV rows cols).Monge := by
  intro G i i' j j' hii hi' hjj hj'
  have hi : i < rows.length := lt_trans hii hi'
  have hj : j < cols.length := lt_trans hjj hj'
  simp only [listRect] at hi' hj'
  rw [listRect_cell toV rows cols hi hj, listRect_cell toV rows cols hi' hj',
    listRect_cell toV rows cols hi hj', listRect_cell toV rows cols hi' hj]
  exact hM G _ (List.getElem_mem hi) _ (List.getElem_mem hi') _ (List.getElem_mem hj) _
    (List.getElem_mem hj') (List.pairwise_iff_getElem.mp hR i i' hi hi' hii)
    (List.pairwise_iff_getElem.mp hC j j' hj hj' hjj)

omit [LinearOrder V] in
/-- Cells of distinct non-root edges are proper shores. -/
theorem listRect_proper {κ : Type} (toV : κ → V) {rows : List (Pre T)} {cols : List κ}
    (h : ∀ r ∈ rows, ∀ c ∈ cols, r.val ≠ T.root ∧ toV c ≠ T.root ∧ r.val ≠ toV c) :
    (listRect T toV rows cols).Proper := by
  intro i hi j hj
  simp only [listRect] at hi hj
  rw [listRect_cell toV rows cols hi hj]
  obtain ⟨h1, h2, h3⟩ := h _ (List.getElem_mem hi) _ (List.getElem_mem hj)
  exact isTwoRespShore_nonempty (Or.inr ⟨_, _, h1, h2, h3, rfl⟩)

omit [LinearOrder V] in
/-- A cell for every row member and every column member. -/
theorem listRect_mem_cell {κ : Type} (toV : κ → V) {rows : List (Pre T)} {cols : List κ}
    {r : Pre T} {c : κ} (hr : r ∈ rows) (hc : c ∈ cols) :
    ∃ i < (listRect T toV rows cols).rows, ∃ j < (listRect T toV rows cols).cols,
      (listRect T toV rows cols).cell i j = T.pairShore r.val (toV c) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  exact ⟨i, hi, j, hj, listRect_cell toV rows cols hi hj⟩

end ListRect

/-! ## The three families -/

section Families

variable (T : RootedTree V)

/-- One-edge shores, as `1 × 1` rectangles. -/
def oneEdgeRects : List (Rect V) :=
  T.edgeList.map fun e => ⟨1, 1, fun _ _ => T.subtree e⟩

/-- The nested rectangle of an ordered pair of heavy paths. -/
def nestedRect (I : V → Finset V) (P Q : V) : Rect V :=
  listRect T (fun c : (Pre T)ᵒᵈ => (OrderDual.ofDual c).val)
    (T.sortPre ((T.lpq I P Q).filter fun e => T.IsAnc e Q)) (T.sortDual (T.lpq I Q P))

/-- The independent rectangle of an ordered pair of heavy paths. -/
def indepRect (I : V → Finset V) (P Q : V) : Rect V :=
  listRect T (fun c : Pre T => c.val)
    (T.sortPre ((T.lpq I P Q).filter fun e => ¬ T.IsAnc e Q))
    (T.sortPre ((T.lpq I Q P).filter fun f => ¬ T.IsAnc f P))

/-- The rectangles of all ordered pairs of distinct heavy paths. -/
def diffRects (I : V → Finset V) : List (Rect V) :=
  T.headPairs.flatMap fun pq => [nestedRect T I pq.1 pq.2, indepRect T I pq.1 pq.2]

/-- Same-path pairs by halving: the upper half against the lower half, then recursion. -/
def halving (L : List (Pre T)) : List (Rect V) :=
  if L.length < 2 then [] else
    listRect T (fun c : (Pre T)ᵒᵈ => (OrderDual.ofDual c).val) (L.take (L.length / 2))
        ((L.drop (L.length / 2)).reverse.map OrderDual.toDual) ::
      (halving (L.take (L.length / 2)) ++ halving (L.drop (L.length / 2)))
termination_by L.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]
  all_goals omega

/-- The same-path rectangles of every heavy path. -/
def sameRects : List (Rect V) :=
  T.heads.toList.flatMap fun P => halving T (T.sortPre (T.pathEdges P))

/-- All rectangles of the tree for the interest sets `I`, the empty ones dropped. -/
def treeRectsOf (I : V → Finset V) : List (Rect V) :=
  (oneEdgeRects T ++ diffRects T I ++ sameRects T).filter fun R => 0 < R.rows ∧ 0 < R.cols

end Families

/-! ## Validity -/

section Valid

variable {T : RootedTree V}

theorem oneEdgeRects_valid {R : Rect V} (hR : R ∈ oneEdgeRects T) : R.Monge ∧ R.Proper := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hR
  refine ⟨fun G i i' j j' hii hi' _ _ => by simp at hi'; omega, fun i _ j _ => ?_⟩
  exact ⟨subtree_nonempty e, subtree_ne_univ (mem_edgeList.mp he)⟩

theorem nestedRect_valid (I : V → Finset V) {P Q : V} (hPQ : P ≠ Q) :
    (nestedRect T I P Q).Monge ∧ (nestedRect T I P Q).Proper := by
  classical
  refine ⟨listRect_monge _ (sortPre_pairwise _) (sortDual_pairwise _)
    fun G => rect1_monge G I P Q, listRect_proper _ fun r hr c hc => ?_⟩
  rw [mem_sortPre, Finset.mem_filter, mem_lpq] at hr
  rw [mem_sortDual, mem_lpq] at hc
  exact ⟨hr.1.1.1, hc.1.1, fun h => hPQ (hr.1.1.2.symm.trans (h ▸ hc.1.2))⟩

theorem indepRect_valid (I : V → Finset V) {P Q : V} (hPQ : P ≠ Q) :
    (indepRect T I P Q).Monge ∧ (indepRect T I P Q).Proper := by
  classical
  refine ⟨listRect_monge _ (sortPre_pairwise _) (sortPre_pairwise _)
    fun G => rect3_monge G I hPQ, listRect_proper _ fun r hr c hc => ?_⟩
  rw [mem_sortPre, Finset.mem_filter, mem_lpq] at hr hc
  exact ⟨hr.1.1.1, hc.1.1.1, fun h => hPQ (hr.1.1.2.symm.trans (h ▸ hc.1.1.2))⟩

theorem diffRects_valid (I : V → Finset V) {R : Rect V} (hR : R ∈ diffRects T I) :
    R.Monge ∧ R.Proper := by
  obtain ⟨⟨P, Q⟩, hPQ, hR⟩ := List.mem_flatMap.mp hR
  have hne := (mem_headPairs.mp hPQ).2.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl
  · exact nestedRect_valid I hne
  · exact indepRect_valid I hne

/-- The halving recursion: validity, coverage of every ordered pair of a chain, size, rows. -/
theorem halving_spec : ∀ (n : ℕ) (L : List (Pre T)), L.length ≤ n → IsChainList L →
    (∀ x ∈ L, x.val ≠ T.root) →
    (∀ R ∈ halving T L, R.Monge ∧ R.Proper) ∧
      (∀ x ∈ L, ∀ y ∈ L, x < y → ∃ R ∈ halving T L, ∃ i < R.rows, ∃ j < R.cols,
        R.cell i j = T.pairShore x.val y.val) ∧
      ((halving T L).map Rect.size).sum ≤ L.length * Nat.clog 2 L.length ∧
      (∀ R ∈ halving T L, R.rows ≤ L.length) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L hn hL hroot
  by_cases hk : L.length < 2
  · rw [halving, ite_eq_left hk]
    refine ⟨by simp, fun x hx y hy hxy => ?_, by simp, by simp⟩
    exfalso
    have hlen : L.length ≤ 1 := by omega
    have : x = y := by
      match L, hlen, hx, hy with
      | [a], _, hx, hy => rw [List.mem_singleton.mp hx, List.mem_singleton.mp hy]
    exact lt_irrefl _ (this ▸ hxy)
  · rw [halving, ite_eq_right hk]
    set m := L.length / 2 with hm
    set U := L.take m
    set W := L.drop m
    have hUW : U ++ W = L := List.take_append_drop m L
    have hUs : U.Sublist L := List.take_sublist _ _
    have hWs : W.Sublist L := List.drop_sublist _ _
    have hUlen : U.length = m := by simp [U, List.length_take]; omega
    have hWlen : W.length = L.length - m := by simp [W]
    have hpw := hUW ▸ hL.1
    rw [List.pairwise_append] at hpw
    have hcols : (W.reverse.map OrderDual.toDual).Pairwise (· < ·) := by
      rw [List.pairwise_map, List.pairwise_reverse]
      exact hpw.2.1.imp fun h => OrderDual.toDual_lt_toDual.mpr h
    -- the rectangle between the two halves is nested and Monge
    have hMonge : ∀ G : WeightedGraph V,
        Search.IsMonge (fun r (c : (Pre T)ᵒᵈ) => T.pairCut G r.val (OrderDual.ofDual c).val)
          U (W.reverse.map OrderDual.toDual) := by
      intro G r hr r' hr' c hc c' hc' hrr hcc
      simp only [List.mem_map, List.mem_reverse] at hc hc'
      obtain ⟨c, hc, rfl⟩ := hc
      obtain ⟨c', hc', rfl⟩ := hc'
      rw [OrderDual.toDual_lt_toDual] at hcc
      have hr'L := hUs.subset hr'
      exact pairCut_monge_nested G
        (isAnc_of_lt_of_chain (hL.2 r (hUs.subset hr) r' hr'L) hrr)
        (isAnc_of_lt_of_chain (hL.2 c' (hWs.subset hc') c (hWs.subset hc)) hcc)
        (isAnc_of_lt_of_chain (hL.2 r' hr'L c' (hWs.subset hc')) (hpw.2.2 r' hr' c' hc'))
    obtain ⟨hU1, hU2, hU3, hU4⟩ := ih U.length (by omega) U le_rfl (hL.sublist hUs)
      fun x hx => hroot x (hUs.subset hx)
    obtain ⟨hW1, hW2, hW3, hW4⟩ := ih W.length (by omega) W le_rfl (hL.sublist hWs)
      fun x hx => hroot x (hWs.subset hx)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro R hR
      rcases List.mem_cons.mp hR with rfl | hR
      · refine ⟨listRect_monge _ hpw.1 hcols hMonge, listRect_proper _ fun r hr c hc => ?_⟩
        simp only [List.mem_map, List.mem_reverse] at hc
        obtain ⟨c, hc, rfl⟩ := hc
        refine ⟨hroot r (hUs.subset hr), hroot c (hWs.subset hc), fun h => ?_⟩
        have hrc : r = c := h
        exact lt_irrefl _ (hrc ▸ hpw.2.2 r hr c hc)
      · rcases List.mem_append.mp hR with hR | hR
        · exact hU1 R hR
        · exact hW1 R hR
    · intro x hx y hy hxy
      rw [← hUW] at hx hy
      rcases List.mem_append.mp hx with hx | hx <;> rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨R, hR, h⟩ := hU2 x hx y hy hxy
        exact ⟨R, List.mem_cons_of_mem _ (List.mem_append_left _ hR), h⟩
      · obtain ⟨i, hi, j, hj, h⟩ := listRect_mem_cell (T := T)
          (fun c : (Pre T)ᵒᵈ => (OrderDual.ofDual c).val) hx
          (List.mem_map.mpr ⟨y, List.mem_reverse.mpr hy, rfl⟩)
        exact ⟨_, List.mem_cons_self, i, hi, j, hj, h⟩
      · exact absurd (lt_trans hxy (hpw.2.2 y hy x hx)) (lt_irrefl _)
      · obtain ⟨R, hR, h⟩ := hW2 x hx y hy hxy
        exact ⟨R, List.mem_cons_of_mem _ (List.mem_append_right _ hR), h⟩
    · -- `S(k) ≤ k + S(⌊k/2⌋) + S(⌈k/2⌉)` and `clog` drops by one on each half
      have hk2 : 2 ≤ L.length := by omega
      have hhead : (listRect T (fun c : (Pre T)ᵒᵈ => (OrderDual.ofDual c).val) U
          (W.reverse.map OrderDual.toDual)).size = L.length := by
        simp only [Rect.size, listRect, List.length_map, List.length_reverse]
        omega
      simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append, hhead]
      have hclog : Nat.clog 2 L.length = Nat.clog 2 ((L.length + 1) / 2) + 1 := by
        have := Nat.clog_of_two_le (b := 2) (n := L.length) (by decide) hk2
        rwa [show L.length + 2 - 1 = L.length + 1 by omega] at this
      have hcU : Nat.clog 2 U.length ≤ Nat.clog 2 ((L.length + 1) / 2) :=
        Nat.clog_mono_right 2 (by omega)
      have hcW : Nat.clog 2 W.length ≤ Nat.clog 2 ((L.length + 1) / 2) :=
        Nat.clog_mono_right 2 (by omega)
      set c := Nat.clog 2 ((L.length + 1) / 2)
      have h1 : U.length * Nat.clog 2 U.length ≤ U.length * c := Nat.mul_le_mul_left _ hcU
      have h2 : W.length * Nat.clog 2 W.length ≤ W.length * c := Nat.mul_le_mul_left _ hcW
      have h3 : U.length * c + W.length * c = L.length * c := by
        rw [← Nat.add_mul, hUlen, hWlen]; congr 1; omega
      have h4 : L.length * Nat.clog 2 L.length = L.length * c + L.length := by
        rw [hclog, Nat.mul_succ]
      omega
    · intro R hR
      rcases List.mem_cons.mp hR with rfl | hR
      · simp only [listRect]; omega
      · rcases List.mem_append.mp hR with hR | hR
        · have := hU4 R hR; omega
        · have := hW4 R hR; omega

theorem pathEdges_root {P : V} : ∀ x ∈ T.sortPre (T.pathEdges P), x.val ≠ T.root := by
  intro x hx
  rw [mem_sortPre, mem_pathEdges] at hx
  exact hx.1

theorem sameRects_valid {R : Rect V} (hR : R ∈ sameRects T) : R.Monge ∧ R.Proper := by
  obtain ⟨P, -, hR⟩ := List.mem_flatMap.mp hR
  exact (halving_spec _ _ le_rfl (pathEdges_chain P) pathEdges_root).1 R hR

/-- **Every rectangle of a tree is valid.** -/
theorem treeRectsOf_valid (I : V → Finset V) {R : Rect V} (hR : R ∈ treeRectsOf T I) :
    R.Valid := by
  obtain ⟨hR, hne⟩ := List.mem_filter.mp hR
  simp only [decide_eq_true_eq] at hne
  refine ⟨hne.1, hne.2, ?_⟩
  rcases List.mem_append.mp hR with hR | hR
  · rcases List.mem_append.mp hR with hR | hR
    · exact oneEdgeRects_valid hR
    · exact diffRects_valid I hR
  · exact sameRects_valid hR

end Valid

/-! ## Interest computed from `H` -/

section Interest

variable (H : WeightedGraph V) (T : RootedTree V)

/-- `f` is *interesting* to `e` in `H`: `2 c^H_e ≤ 3 (c^H_e + c^H_f − c^H(A_e ∆ A_f))`. The
right side is `6 I^H_{ef}`, so this says `3 I^H_{ef} ≥ c^H_e`. -/
def Interesting (e f : V) : Prop :=
  2 * H.cut (T.subtree e) ≤
    3 * (H.cut (T.subtree e) + H.cut (T.subtree f) - H.cut (T.pairShore e f))

open Classical in
/-- The tree edges interesting to `e`. -/
def eligible (e : V) : Finset V := T.nonroot.filter fun f => f ≠ e ∧ Interesting H T e f

/-- The heavy paths containing an edge interesting to `e`. -/
def interestH (e : V) : Finset V := (eligible H T e).image T.head

/-- **All rectangles of the tree `T`**, with interest computed from `H`. -/
def treeRects : List (Rect V) := treeRectsOf T (interestH H T)

/-- The endpoint mass at `x` of the `H`-edges crossing the tree edge above `e`. -/
def endMass (e x : V) : ℝ :=
  if x ∈ T.subtree e then ∑ y ∈ (T.subtree e)ᶜ, H.w x y else ∑ y ∈ T.subtree e, H.w x y

open Classical in
/-- Vertices whose subtree holds a third of `c^H_e` of the endpoint mass. -/
def heavySet (e : V) : Finset V :=
  Finset.univ.filter fun v => H.cut (T.subtree e) ≤ 3 * ∑ x ∈ T.subtree v, endMass H T e x

open Classical in
/-- The inclusion-minimal subtrees among them. -/
def minimalSet (e : V) : Finset V :=
  (heavySet H T e).filter fun v => ∀ w ∈ heavySet H T e, T.IsAnc v w → w = v

variable {H T}

omit [LinearOrder V] in
theorem endMass_nonneg (e x : V) : 0 ≤ endMass H T e x := by
  unfold endMass
  split_ifs <;> exact Finset.sum_nonneg fun _ _ => H.nonneg _ _

omit [LinearOrder V] in
/-- The total endpoint mass is `2 c^H_e`. -/
theorem sum_endMass (e : V) : ∑ x, endMass H T e x = 2 * H.cut (T.subtree e) := by
  rw [← Finset.sum_add_sum_compl (T.subtree e)]
  have h1 : ∑ x ∈ T.subtree e, endMass H T e x = H.cut (T.subtree e) :=
    Finset.sum_congr rfl fun x hx => by simp [endMass, hx]
  have h2 : ∑ x ∈ (T.subtree e)ᶜ, endMass H T e x = H.cross (T.subtree e)ᶜ (T.subtree e) :=
    Finset.sum_congr rfl fun x hx => by simp [endMass, Finset.mem_compl.mp hx]
  rw [h1, h2, H.cross_comm, cross_compl]
  ring

omit [LinearOrder V] in
/-- For an edge `f` below or independent of `e`, interest means that the subtree of `f` holds
a third of `c^H_e` of the endpoint mass. -/
theorem third_le_of_interesting {e f : V} (hfe : ¬ T.IsAnc f e) (h : Interesting H T e f) :
    H.cut (T.subtree e) ≤ 3 * ∑ x ∈ T.subtree f, endMass H T e x := by
  unfold Interesting at h
  by_cases hef : T.IsAnc e f
  · have hsub := subtree_subset hef
    rw [pairShore_of_isAnc hef, cut_sdiff_of_subset H hsub] at h
    have hm : ∑ x ∈ T.subtree f, endMass H T e x = H.cross (T.subtree f) (T.subtree e)ᶜ :=
      Finset.sum_congr rfl fun x hx => by simp [endMass, hsub hx]
    rw [hm]
    linarith
  · have hd := disjoint_subtree hef hfe
    rw [pairShore_of_indep hef hfe, cut_union_of_disjoint H hd] at h
    have hm : ∑ x ∈ T.subtree f, endMass H T e x = H.cross (T.subtree f) (T.subtree e) :=
      Finset.sum_congr rfl fun x hx => by
        have : x ∉ T.subtree e := Finset.disjoint_right.mp hd hx
        simp [endMass, this]
    rw [hm, H.cross_comm]
    linarith

omit [LinearOrder V] in
theorem exists_minimal {e v : V} (hv : v ∈ heavySet H T e) :
    ∃ u ∈ minimalSet H T e, T.IsAnc v u := by
  classical
  set C := (heavySet H T e).filter fun w => T.IsAnc v w
  have hC : C.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨hv, isAnc_refl v⟩⟩
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image C T.depth hC
  rw [Finset.mem_filter] at hu
  refine ⟨u, ?_, hu.2⟩
  unfold minimalSet
  rw [Finset.mem_filter]
  refine ⟨hu.1, fun w hw huw => ?_⟩
  have hdw := hmax w (Finset.mem_filter.mpr ⟨hw, isAnc_trans hu.2 huw⟩)
  exact (eq_of_isAnc_of_depth_le huw hdw).symm

omit [LinearOrder V] in
/-- At most six minimal heavy subtrees: they are disjoint, each holds a third of `c^H_e`, and
the total mass is `2 c^H_e`. -/
theorem card_minimalSet_le {e : V} (hpos : 0 < H.cut (T.subtree e)) :
    (minimalSet H T e).card ≤ 6 := by
  classical
  set M := minimalSet H T e with hM
  have hmemM : ∀ v ∈ M, v ∈ heavySet H T e ∧ ∀ w ∈ heavySet H T e, T.IsAnc v w → w = v :=
    fun v hv => by rw [hM, minimalSet, Finset.mem_filter] at hv; exact hv
  have hdisj : (M : Set V).PairwiseDisjoint T.subtree := by
    intro u hu v hv huv
    obtain ⟨hu1, hu2⟩ := hmemM u hu
    obtain ⟨hv1, hv2⟩ := hmemM v hv
    exact disjoint_subtree (fun h => huv (hu2 v hv1 h).symm) (fun h => huv (hv2 u hu1 h))
  have hsum : ∑ v ∈ M, ∑ x ∈ T.subtree v, endMass H T e x ≤ 2 * H.cut (T.subtree e) := by
    rw [← Finset.sum_biUnion hdisj, ← sum_endMass]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ =>
      endMass_nonneg e x
  have hlow : (M.card : ℝ) * H.cut (T.subtree e) ≤
      3 * ∑ v ∈ M, ∑ x ∈ T.subtree v, endMass H T e x := by
    have hc : ∑ _v ∈ M, H.cut (T.subtree e) = (M.card : ℝ) * H.cut (T.subtree e) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [← hc, Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    have := (hmemM v hv).1
    unfold heavySet at this
    exact (Finset.mem_filter.mp this).2
  have h6 : (M.card : ℝ) * H.cut (T.subtree e) ≤ 6 * H.cut (T.subtree e) := by linarith
  have := le_of_mul_le_mul_right h6 hpos
  exact_mod_cast this

/-- **The interest sets have logarithmic size** when the fundamental cut of `e` has positive
`H`-weight: every interesting edge lies above `e` or above one of at most six minimal heavy
subtrees, and every root path meets `≤ log₂ n + 1` heavy paths. -/
theorem card_interestH_le {e : V} (hpos : 0 < H.cut (T.subtree e)) :
    (interestH H T e).card ≤ 7 * (Nat.log 2 (Fintype.card V) + 1) := by
  classical
  have hsub : interestH H T e ⊆ T.headsAbove e ∪ (minimalSet H T e).biUnion T.headsAbove := by
    intro Q hQ
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hQ
    unfold eligible at hf
    rw [Finset.mem_filter, mem_nonroot] at hf
    obtain ⟨hfr, -, hI⟩ := hf
    have hmemHA : ∀ v, T.IsAnc f v → T.head f ∈ T.headsAbove v := fun v hfv => by
      unfold headsAbove
      exact Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfr, hfv⟩, rfl⟩
    by_cases hfa : T.IsAnc f e
    · exact Finset.mem_union_left _ (hmemHA e hfa)
    · have hv : f ∈ heavySet H T e := by
        unfold heavySet
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, third_le_of_interesting hfa hI⟩
      obtain ⟨u, hu, hfu⟩ := exists_minimal hv
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu, hmemHA u hfu⟩)
  have hbi : ((minimalSet H T e).biUnion T.headsAbove).card ≤
      6 * (Nat.log 2 (Fintype.card V) + 1) := by
    refine le_trans Finset.card_biUnion_le (le_trans (Finset.sum_le_card_nsmul _ _
      (Nat.log 2 (Fintype.card V) + 1) fun v _ => card_headsAbove_le v) ?_)
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_minimalSet_le hpos)
  calc (interestH H T e).card
      ≤ (T.headsAbove e ∪ (minimalSet H T e).biUnion T.headsAbove).card :=
        Finset.card_le_card hsub
    _ ≤ (T.headsAbove e).card + ((minimalSet H T e).biUnion T.headsAbove).card :=
        Finset.card_union_le _ _
    _ ≤ (Nat.log 2 (Fintype.card V) + 1) + 6 * (Nat.log 2 (Fintype.card V) + 1) :=
        Nat.add_le_add (card_headsAbove_le e) hbi
    _ = 7 * (Nat.log 2 (Fintype.card V) + 1) := by ring

end Interest

/-! ## Coverage -/

section Cover

variable {T : RootedTree V}

theorem mem_treeRectsOf_of_cell {I : V → Finset V} {R : Rect V}
    (hR : R ∈ oneEdgeRects T ++ diffRects T I ++ sameRects T) {i j : ℕ} (hi : i < R.rows)
    (hj : j < R.cols) : R ∈ treeRectsOf T I :=
  List.mem_filter.mpr ⟨hR, by simp only [decide_eq_true_eq]; omega⟩

/-- A pair `e ∈ L(P, Q)`, `f ∈ L(Q, P)` with `f` not above the head of `P` is a cell of one of
the two rectangles of `(P, Q)`. -/
theorem diffRects_cover {I : V → Finset V} {P Q e f : V} (hPQ : (P, Q) ∈ T.headPairs)
    (he : e ∈ T.lpq I P Q) (hf : f ∈ T.lpq I Q P) (hfP : ¬ T.IsAnc f P) :
    ∃ R ∈ diffRects T I, ∃ i < R.rows, ∃ j < R.cols, R.cell i j = T.pairShore e f := by
  classical
  by_cases heQ : T.IsAnc e Q
  · obtain ⟨i, hi, j, hj, h⟩ := listRect_mem_cell (T := T)
      (fun c : (Pre T)ᵒᵈ => (OrderDual.ofDual c).val)
      (rows := T.sortPre ((T.lpq I P Q).filter fun e => T.IsAnc e Q))
      (cols := T.sortDual (T.lpq I Q P)) (r := Pre.of T e) (c := OrderDual.toDual (Pre.of T f))
      (mem_sortPre.mpr (Finset.mem_filter.mpr ⟨he, heQ⟩)) (mem_sortDual.mpr hf)
    exact ⟨nestedRect T I P Q, List.mem_flatMap.mpr ⟨(P, Q), hPQ, by simp⟩, i, hi, j, hj, h⟩
  · obtain ⟨i, hi, j, hj, h⟩ := listRect_mem_cell (T := T) (fun c : Pre T => c.val)
      (rows := T.sortPre ((T.lpq I P Q).filter fun e => ¬ T.IsAnc e Q))
      (cols := T.sortPre ((T.lpq I Q P).filter fun f => ¬ T.IsAnc f P)) (r := Pre.of T e)
      (c := Pre.of T f) (mem_sortPre.mpr (Finset.mem_filter.mpr ⟨he, heQ⟩))
      (mem_sortPre.mpr (Finset.mem_filter.mpr ⟨hf, hfP⟩))
    exact ⟨indepRect T I P Q, List.mem_flatMap.mpr ⟨(P, Q), hPQ, by simp⟩, i, hi, j, hj, h⟩

/-- **Coverage.** If `H` approximates `G` and a minimum cut `S` of `G` is a root-avoiding
two-respecting shore of `T` (`T.IsTwoRespShore S`: a subtree `A_e`, or `A_e ∆ A_f` for distinct
non-root `e, f`), then `S` is a cell of a rectangle of `T`. A shore containing the root is
covered through its complement. -/
theorem treeRects_cover {G H : WeightedGraph V} (hGH : ApproximatesCuts G H) {S : Finset V}
    (hS : IsMinCut G S) (hT : T.IsTwoRespShore S) :
    ∃ R ∈ treeRects H T, ∃ i < R.rows, ∃ j < R.cols, R.cell i j = S := by
  classical
  rcases hT with ⟨e, he, rfl⟩ | ⟨e, f, he, hf, hef, rfl⟩
  · refine ⟨⟨1, 1, fun _ _ => T.subtree e⟩, ?_, 0, Nat.one_pos, 0, Nat.one_pos, rfl⟩
    refine mem_treeRectsOf_of_cell (List.mem_append_left _ (List.mem_append_left _ ?_))
      (i := 0) (j := 0) Nat.one_pos Nat.one_pos
    exact List.mem_map.mpr ⟨e, mem_edgeList.mpr he, rfl⟩
  · have hAe := hS.2 _ ⟨subtree_nonempty e, subtree_ne_univ he⟩
    have hAf := hS.2 _ ⟨subtree_nonempty f, subtree_ne_univ hf⟩
    have hIe : Interesting H T e f := hGH.interest hAe hAf
    have hIf : Interesting H T f e := by
      unfold Interesting
      rw [pairShore_comm]
      exact hGH.interest hAf hAe
    by_cases hh : T.head e = T.head f
    · -- the same heavy path: the halving recursion
      have hePE : e ∈ T.pathEdges (T.head e) := mem_pathEdges.mpr ⟨he, rfl⟩
      have hfPE : f ∈ T.pathEdges (T.head e) := mem_pathEdges.mpr ⟨hf, hh.symm⟩
      obtain ⟨-, hcov, -, -⟩ := halving_spec (T := T) _ _ le_rfl
        (pathEdges_chain (T.head e)) pathEdges_root
      have hmemS : ∀ R ∈ halving T (T.sortPre (T.pathEdges (T.head e))),
          R ∈ oneEdgeRects T ++ diffRects T (interestH H T) ++ sameRects T := fun R hR =>
        List.mem_append_right _
          (List.mem_flatMap.mpr ⟨T.head e, Finset.mem_toList.mpr (head_mem_heads he), hR⟩)
      rcases lt_or_gt_of_ne (show Pre.of T e ≠ Pre.of T f from hef) with hlt | hlt
      · obtain ⟨R, hR, i, hi, j, hj, h⟩ := hcov (Pre.of T e) (mem_sortPre.mpr hePE)
          (Pre.of T f) (mem_sortPre.mpr hfPE) hlt
        exact ⟨R, mem_treeRectsOf_of_cell (hmemS R hR) hi hj, i, hi, j, hj, h⟩
      · obtain ⟨R, hR, i, hi, j, hj, h⟩ := hcov (Pre.of T f) (mem_sortPre.mpr hfPE)
          (Pre.of T e) (mem_sortPre.mpr hePE) hlt
        exact ⟨R, mem_treeRectsOf_of_cell (hmemS R hR) hi hj, i, hi, j, hj,
          h.trans (pairShore_comm f e)⟩
    · -- distinct heavy paths: mutual interest puts the pair in a rectangle
      have hQe : T.head f ∈ interestH H T e := by
        unfold interestH eligible
        exact Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr
          ⟨mem_nonroot.mpr hf, fun h => hef h.symm, hIe⟩, rfl⟩
      have hPf : T.head e ∈ interestH H T f := by
        unfold interestH eligible
        exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨mem_nonroot.mpr he, hef, hIf⟩, rfl⟩
      have heL : e ∈ T.lpq (interestH H T) (T.head e) (T.head f) := mem_lpq.mpr ⟨⟨he, rfl⟩, hQe⟩
      have hfL : f ∈ T.lpq (interestH H T) (T.head f) (T.head e) := mem_lpq.mpr ⟨⟨hf, rfl⟩, hPf⟩
      have hPQ : (T.head e, T.head f) ∈ T.headPairs :=
        mem_headPairs.mpr ⟨head_mem_heads he, head_mem_heads hf, hh⟩
      have hQP : (T.head f, T.head e) ∈ T.headPairs :=
        mem_headPairs.mpr ⟨head_mem_heads hf, head_mem_heads he, Ne.symm hh⟩
      have hmemD : ∀ R ∈ diffRects T (interestH H T),
          R ∈ oneEdgeRects T ++ diffRects T (interestH H T) ++ sameRects T :=
        fun R hR => List.mem_append_left _ (List.mem_append_right _ hR)
      by_cases hfP : T.IsAnc f (T.head e)
      · have heQ : ¬ T.IsAnc e (T.head f) := by
          intro heQ
          have h1 : T.IsAnc (T.head e) (T.head f) := isAnc_trans (isAnc_head he) heQ
          have h2 : T.IsAnc (T.head f) (T.head e) := isAnc_trans (isAnc_head hf) hfP
          exact hh (isAnc_antisymm h1 h2)
        obtain ⟨R, hR, i, hi, j, hj, h⟩ := diffRects_cover hQP hfL heL heQ
        exact ⟨R, mem_treeRectsOf_of_cell (hmemD R hR) hi hj, i, hi, j, hj,
          h.trans (pairShore_comm f e)⟩
      · obtain ⟨R, hR, i, hi, j, hj, h⟩ := diffRects_cover hPQ heL hfL hfP
        exact ⟨R, mem_treeRectsOf_of_cell (hmemD R hR) hi hj, i, hi, j, hj, h⟩

end Cover

/-! ## Sizes -/

section Size

variable {T : RootedTree V}

omit [Fintype V] [DecidableEq V] [LinearOrder V] in
theorem sum_map_flatMap {α β : Type} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  simp [List.flatMap_def, List.sum_flatten]; rfl

omit [Fintype V] [DecidableEq V] [LinearOrder V] in
theorem sum_size_filter_le (L : List (Rect V)) (p : Rect V → Bool) :
    ((L.filter p).map Rect.size).sum ≤ (L.map Rect.size).sum :=
  ((List.filter_sublist (p := p) (l := L)).map _).sum_le_sum fun _ _ => Nat.zero_le _

theorem sum_size_oneEdgeRects : ((oneEdgeRects T).map Rect.size).sum = 2 * T.nonroot.card := by
  have h : (Rect.size ∘ fun e => (⟨1, 1, fun _ _ => T.subtree e⟩ : Rect V)) = fun _ => 2 := by
    funext e; rfl
  rw [oneEdgeRects, List.map_map, h]
  simp [length_edgeList, mul_comm]

theorem size_nested_add_indep (I : V → Finset V) (P Q : V) :
    (nestedRect T I P Q).size + (indepRect T I P Q).size ≤
      (T.lpq I P Q).card + 2 * (T.lpq I Q P).card := by
  classical
  simp only [Rect.size, nestedRect, indepRect, listRect, length_sortPre, length_sortDual]
  have h1 := Finset.card_filter_add_card_filter_not (s := T.lpq I P Q) (p := fun e => T.IsAnc e Q)
  have h2 := Finset.card_filter_le (T.lpq I Q P) (fun f => ¬ T.IsAnc f P)
  omega

theorem sum_size_diffRects_le (I : V → Finset V) :
    ((diffRects T I).map Rect.size).sum ≤ 3 * ∑ e ∈ T.nonroot, (I e).card := by
  classical
  rw [diffRects, sum_map_flatMap]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [RootedTree.headPairs, Finset.sum_map_toList]
  calc ∑ pq ∈ (T.heads ×ˢ T.heads).filter (fun p => p.1 ≠ p.2),
        ((nestedRect T I pq.1 pq.2).size + (indepRect T I pq.1 pq.2).size)
      ≤ ∑ pq ∈ (T.heads ×ˢ T.heads).filter (fun p => p.1 ≠ p.2),
          ((T.lpq I pq.1 pq.2).card + 2 * (T.lpq I pq.2 pq.1).card) :=
        Finset.sum_le_sum fun pq _ => size_nested_add_indep I pq.1 pq.2
    _ ≤ ∑ pq ∈ T.heads ×ˢ T.heads, ((T.lpq I pq.1 pq.2).card + 2 * (T.lpq I pq.2 pq.1).card) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = ∑ P ∈ T.heads, ∑ Q ∈ T.heads, (T.lpq I P Q).card +
          2 * ∑ P ∈ T.heads, ∑ Q ∈ T.heads, (T.lpq I Q P).card := by
        rw [Finset.sum_product, Finset.mul_sum]
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ = 3 * ∑ P ∈ T.heads, ∑ Q ∈ T.heads, (T.lpq I P Q).card := by
        rw [Finset.sum_comm (s := T.heads) (t := T.heads) (f := fun P Q => (T.lpq I Q P).card)]
        ring
    _ ≤ 3 * ∑ e ∈ T.nonroot, (I e).card := Nat.mul_le_mul_left _ (sum_card_lpq_le I)

theorem sum_size_sameRects_le :
    ((sameRects T).map Rect.size).sum ≤ T.nonroot.card * Nat.clog 2 (Fintype.card V) := by
  rw [sameRects, sum_map_flatMap, Finset.sum_map_toList]
  calc ∑ P ∈ T.heads, ((halving T (T.sortPre (T.pathEdges P))).map Rect.size).sum
      ≤ ∑ P ∈ T.heads, (T.pathEdges P).card * Nat.clog 2 (Fintype.card V) :=
        Finset.sum_le_sum fun P _ => by
          have := (halving_spec (T := T) _ _ le_rfl (pathEdges_chain P) pathEdges_root).2.2.1
          rw [length_sortPre] at this
          exact this.trans (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (Finset.card_le_univ _)))
    _ = T.nonroot.card * Nat.clog 2 (Fintype.card V) := by
        rw [← Finset.sum_mul, sum_card_pathEdges]

/-- **The rectangles of one tree have `O(n log n)` rows and columns in total**, when every
fundamental cut of `T` has positive `H`-weight. -/
theorem sum_size_treeRects_le (H : WeightedGraph V) (T : RootedTree V)
    (hpos : ∀ e, e ≠ T.root → 0 < H.cut (T.subtree e)) :
    ((treeRects H T).map Rect.size).sum ≤
      24 * Fintype.card V * (Nat.clog 2 (Fintype.card V) + 1) := by
  have h1 := sum_size_oneEdgeRects (T := T)
  have h2 := sum_size_diffRects_le (T := T) (interestH H T)
  have h3 := sum_size_sameRects_le (T := T)
  have h4 : ∑ e ∈ T.nonroot, (interestH H T e).card ≤
      T.nonroot.card * (7 * (Nat.log 2 (Fintype.card V) + 1)) := by
    have := Finset.sum_le_card_nsmul T.nonroot (fun e => (interestH H T e).card)
      (7 * (Nat.log 2 (Fintype.card V) + 1)) fun e he => card_interestH_le (hpos e (mem_nonroot.mp he))
    rwa [smul_eq_mul] at this
  have h5 := sum_size_filter_le (oneEdgeRects T ++ diffRects T (interestH H T) ++ sameRects T)
    fun R => decide (0 < R.rows ∧ 0 < R.cols)
  have hN : T.nonroot.card ≤ Fintype.card V := Finset.card_le_univ _
  have hlog := Nat.log_le_clog 2 (Fintype.card V)
  simp only [List.map_append, List.sum_append] at h5
  have e1 : T.nonroot.card * (7 * (Nat.log 2 (Fintype.card V) + 1)) ≤
      Fintype.card V * (7 * (Nat.clog 2 (Fintype.card V) + 1)) :=
    Nat.mul_le_mul hN (by omega)
  have e2 : T.nonroot.card * Nat.clog 2 (Fintype.card V) ≤
      Fintype.card V * Nat.clog 2 (Fintype.card V) := Nat.mul_le_mul_right _ hN
  have e3 : Fintype.card V * (7 * (Nat.clog 2 (Fintype.card V) + 1)) =
      7 * (Fintype.card V * Nat.clog 2 (Fintype.card V)) + 7 * Fintype.card V := by ring
  have e4 : 24 * Fintype.card V * (Nat.clog 2 (Fintype.card V) + 1) =
      24 * (Fintype.card V * Nat.clog 2 (Fintype.card V)) + 24 * Fintype.card V := by ring
  unfold treeRects treeRectsOf
  omega

/-- Every rectangle has at most `n` rows. -/
theorem rows_le_of_mem_treeRectsOf {I : V → Finset V} {R : Rect V} (hR : R ∈ treeRectsOf T I) :
    R.rows ≤ Fintype.card V := by
  classical
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨T.root⟩
  obtain ⟨hR, -⟩ := List.mem_filter.mp hR
  rcases List.mem_append.mp hR with hR | hR
  · rcases List.mem_append.mp hR with hR | hR
    · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hR
      exact hn
    · obtain ⟨⟨P, Q⟩, -, hR⟩ := List.mem_flatMap.mp hR
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
      rcases hR with rfl | rfl <;>
        simp only [nestedRect, indepRect, listRect, length_sortPre] <;> exact Finset.card_le_univ _
  · obtain ⟨P, -, hR⟩ := List.mem_flatMap.mp hR
    have := (halving_spec (T := T) _ _ le_rfl (pathEdges_chain P) pathEdges_root).2.2.2 R hR
    rw [length_sortPre] at this
    exact this.trans (Finset.card_le_univ _)

end Size

end

end CutQueryComplexity.Quantum.WeightedGlobalMinCut
