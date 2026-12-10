import CutQueryComplexity.Quantum.WeightedGlobalMinCut.Monge
import CutQueryComplexity.Quantum.WeightedGlobalMinCut.Rectangles
import CutQueryComplexity.Quantum.WeightedGlobalMinCut.BinarySearch
import CutQueryComplexity.Quantum.ClassicalCompiler
import QuantumQueryComplexity.Quantum.UniformExtraction

set_option autoImplicit false

/-! # Exact search given an approximating graph (the plan's first deliverable)

For an explicit graph `H` on `Fin n`, one native quantum cut-query algorithm, chosen from
`n, W, H` alone, returns a minimum cut of `G` and its exact value with probability at least
`9/10` on every `G : CapacityGraph (Fin n) W` with `ApproximatesCuts G.toWeighted H`, within
`C √n (logP n W)³` queries (`exactFromApprox_upper`).

* If `H` has a proper zero cut, it is a zero cut of `G`: output it, with its value read by one
  native query.
* Otherwise take the rectangles of every tree of the deterministic cover of `H`
  (`allRects`). Every cell is a proper shore and some cell is a minimum cut of `G`
  (`allRects_cover`). Cell `(i, j)` of rectangle `k` gets the score
  `D · c_G(cell) + ((k B + i) B + j)` with `D = N B²`: the rank part is a row term plus a column
  term, so the scores of a rectangle are Monge, and they are distinct.
* The threshold decision "some score `≤ θ`" is the OR over rectangles of the Monge decisions
  (`hasDualOn_or`, `hasDualOn_mongeDecide`): cost `√(∑ₖ aₖ²)`.
* Binary search on `θ` is a descriptor chain of `m = ⌈log₂ (D (W n² + 1))⌉` decisions
  (`hasDualOn_bsTranscript`). One application of the uniform extraction
  (`exists_algorithm_of_dualPairOn_uniform`, error `1/16`, `8192 (1 + cost)` queries) gives an
  algorithm for the transcript. The least score is decoded into its cell (`shoreOf`; a
  transcript whose score is out of range or whose digits name no cell gives a fixed proper
  singleton, so every returned shore is proper), and one final native query reads the cut value
  of that shore.

All values come from `capacityRead G`; `H`, the trees, the rectangles and the decoding are
public data.
-/

namespace CutQueryComplexity.Quantum.WeightedGlobalMinCut

open QuantumQueryComplexity TwoRespecting RootedTree

noncomputable section

/-! ## Rectangles of all trees -/

section AllRects

variable {n : ℕ}

/-- The rectangles of every tree of the deterministic cover of `H`. -/
def allRects (H : WeightedGraph (Fin n)) : List (Rect (Fin n)) :=
  (coverTrees H).flatMap (treeRects H)

theorem allRects_valid {H : WeightedGraph (Fin n)} {R : Rect (Fin n)} (hR : R ∈ allRects H) :
    R.Valid := by
  obtain ⟨T, -, hR⟩ := List.mem_flatMap.mp hR
  exact treeRectsOf_valid _ hR

theorem allRects_rows_le {H : WeightedGraph (Fin n)} {R : Rect (Fin n)} (hR : R ∈ allRects H) :
    R.rows ≤ n := by
  obtain ⟨T, -, hR⟩ := List.mem_flatMap.mp hR
  simpa using rows_le_of_mem_treeRectsOf hR

theorem isMinCut_compl {G : WeightedGraph (Fin n)} {S : Finset (Fin n)} (hS : IsMinCut G S) :
    IsMinCut G Sᶜ := by
  refine ⟨⟨?_, (Finset.compl_ne_univ_iff_nonempty S).mpr hS.1.1⟩, fun T hT => ?_⟩
  · rw [Finset.nonempty_iff_ne_empty]
    intro h
    refine hS.1.2 (Finset.eq_univ_of_forall fun v => ?_)
    by_contra hv
    have : v ∈ Sᶜ := Finset.mem_compl.mpr hv
    rw [h] at this
    simp at this
  · rw [G.cut_compl]
    exact hS.2 T hT

/-- **Coverage over all trees**: if `H` approximates `G` and has positive minimum cut, some
cell is a minimum cut of `G`. -/
theorem allRects_cover {G H : WeightedGraph (Fin n)} (hn : 2 ≤ n) (hGH : ApproximatesCuts G H)
    (hpos : 0 < mincutValue H) :
    ∃ R ∈ allRects H, ∃ i < R.rows, ∃ j < R.cols, IsMinCut G (R.cell i j) := by
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨S, hS⟩ := exists_isMinCut_of_two_le_card G (by simpa using hn)
  have hspec := Classical.choose_spec (exists_tree_cover H hpos)
  have htrees : coverTrees H = Classical.choose (exists_tree_cover H hpos) := by
    unfold coverTrees
    split_ifs with h
    · rfl
    · exact absurd ⟨hpos, hne⟩ h
  obtain ⟨T, hT, hcov⟩ := hspec.2 S (hGH.mem_nearMin hS)
  rw [← htrees] at hT
  have hmem : ∀ R ∈ treeRects H T, R ∈ allRects H := fun R hR =>
    List.mem_flatMap.mpr ⟨T, hT, hR⟩
  rcases hcov with h | h
  · obtain ⟨R, hR, i, hi, j, hj, hc⟩ := treeRects_cover hGH hS h
    exact ⟨R, hmem R hR, i, hi, j, hj, hc ▸ hS⟩
  · obtain ⟨R, hR, i, hi, j, hj, hc⟩ := treeRects_cover hGH (isMinCut_compl hS) h
    exact ⟨R, hmem R hR, i, hi, j, hj, hc ▸ isMinCut_compl hS⟩

/-- **Total size over all trees**: `O(n log² n)` rows and columns. -/
theorem sum_size_allRects_le (H : WeightedGraph (Fin n)) (hpos : 0 < mincutValue H) :
    ((allRects H).map Rect.size).sum ≤ coverSize n * (24 * n * (Nat.clog 2 n + 1)) := by
  rw [allRects, sum_map_flatMap]
  have hT : ∀ T ∈ coverTrees H, ((treeRects H T).map Rect.size).sum ≤
      24 * n * (Nat.clog 2 n + 1) := by
    intro T _
    have h := sum_size_treeRects_le H T fun e he =>
      lt_of_lt_of_le hpos (mincutValue_le H ⟨subtree_nonempty e, subtree_ne_univ he⟩)
    simpa using h
  have hsum := List.sum_le_length_nsmul
    ((coverTrees H).map fun T => ((treeRects H T).map Rect.size).sum)
    (24 * n * (Nat.clog 2 n + 1)) (by
      intro x hx
      obtain ⟨T, hT', rfl⟩ := List.mem_map.mp hx
      exact hT T hT')
  rw [List.length_map, smul_eq_mul] at hsum
  have hlen : (coverTrees H).length ≤ coverSize n := by simpa using length_coverTrees H
  exact hsum.trans (Nat.mul_le_mul_right _ hlen)

end AllRects

/-! ## Readout maps and sums over list positions -/

section Aux

theorem sum_fin_get {α : Type} (l : List α) (g : α → ℝ) :
    ∑ k : Fin l.length, g (l.get k) = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      calc ∑ k : Fin (a :: l).length, g ((a :: l).get k)
          = g a + ∑ k : Fin l.length, g (l.get k) := Fin.sum_univ_succ _
        _ = (List.map g (a :: l)).sum := by rw [ih]; simp

variable {ι σ O O' Wk X : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  [Fintype Wk] [DecidableEq Wk] [Fintype X] [DecidableEq O] [DecidableEq O']

omit [Fintype X] in
/-- Post-processing the measured output preserves the success lower bound (merging output
labels can only raise the probability of the image label). -/
theorem computes_mapReadout {T : QAlg ι σ O Wk} {q : ℕ} {read : X → ι → σ} {f : X → O}
    {ε : ℝ} (h : ComputesWithErrorOn T q read f ε) (g : O → O') :
    ComputesWithErrorOn { T with readout := g ∘ T.readout } q read (fun x => g (f x)) ε := by
  intro x
  refine (h x).trans ?_
  simp only [QAlg.prob, qProb]
  have hstate : ∀ t, ({ T with readout := g ∘ T.readout } : QAlg ι σ O' Wk).state (read x) t =
      T.state (read x) t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [QAlg.state_succ, QAlg.state_succ, ih]
  rw [hstate q]
  refine Finset.sum_le_sum fun b _ => ?_
  by_cases hb : T.readout b = f x
  · simp [hb]
  · rw [ite_eq_right hb]
    split <;> first | exact Complex.normSq_nonneg _ | exact le_rfl

omit [Fintype X] in
/-- Computing a valid output solves the relation (for any decidability instances). -/
theorem solves_of_computes {T : QAlg ι σ O Wk} {q : ℕ} {read : X → ι → σ} {f : X → O}
    {Good : X → O → Prop} [∀ x, DecidablePred (Good x)] {ε : ℝ}
    (hT : ComputesWithErrorOn T q read f ε) (hf : ∀ x, Good x (f x)) :
    SolvesWithErrorOn T q read Good ε := by
  intro x
  refine (hT x).trans ?_
  rw [QAlg.prob, qProb, successProbOn, goodProb_eq_sum_ite]
  refine Finset.sum_le_sum fun b _ => ?_
  by_cases hb : T.readout b = f x
  · rw [ite_eq_left hb, hb, ite_eq_left (hf x)]
  · rw [ite_eq_right hb]
    split <;> first | exact Complex.normSq_nonneg _ | exact le_rfl

theorem length_le_sum_size {V : Type} (l : List (Rect V)) (h : ∀ R ∈ l, 1 ≤ R.size) :
    l.length ≤ (l.map Rect.size).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have h1 := h a List.mem_cons_self
      have h2 := ih fun R hR => h R (List.mem_cons_of_mem _ hR)
      omega

end Aux

/-! ## Scores -/

section Scores

variable {n W : ℕ} (H : WeightedGraph (Fin n))

/-- The number of rectangles. -/
def numRects : ℕ := (allRects H).length

/-- The total number of rows and columns. -/
def totSize : ℕ := ((allRects H).map Rect.size).sum

/-- The base of the rank digits: larger than every row and column count. -/
def base : ℕ := totSize H + 1

/-- The multiplier of the cut value in a score: larger than every rank. -/
def scale : ℕ := numRects H * base H * base H

/-- The rank of cell `(i, j)` of rectangle `k`: a row term plus a column term. -/
def rank (B k i j : ℕ) : ℕ := (k * B + i) * B + j

/-- The rectangle at position `k`. -/
def rectAt (k : Fin (numRects H)) : Rect (Fin n) := (allRects H).get k

/-- The score of cell `(i, j)` of rectangle `k`, from the answer `s` to its query. -/
def cellVal (k : Fin (numRects H)) (i j : ℕ) (s : CutAnswer n W) : ℕ :=
  scale H * s.val + rank (base H) k i j

/-- The promise: capacity graphs approximated by `H`. -/
abbrev Promise (n W : ℕ) (H : WeightedGraph (Fin n)) : Type :=
  {G : CapacityGraph (Fin n) W // ApproximatesCuts G.toWeighted H}

noncomputable instance (n W : ℕ) (H : WeightedGraph (Fin n)) : Fintype (Promise n W H) := by
  classical
  exact Subtype.fintype _

noncomputable instance (n W : ℕ) (H : WeightedGraph (Fin n)) : DecidableEq (Promise n W H) :=
  Classical.decEq _

/-- The native cut oracle on the promise. -/
def pread (x : Promise n W H) (S : Finset (Fin n)) : CutAnswer n W := capacityRead x.val S

/-- The threshold decision over all rectangles. -/
def thr (x : Promise n W H) (θ : ℕ) : Bool :=
  decide (∃ k : Fin (numRects H), ∃ i < (rectAt H k).rows, ∃ j < (rectAt H k).cols,
    cellVal H k i j (pread H x ((rectAt H k).cell i j)) ≤ θ)

/-- The dual cost of one rectangle (`hasDualOn_mongeDecide`). -/
def rectCost (R : Rect (Fin n)) : ℝ :=
  32 * (1 + Nat.log 2 R.rows) * Real.sqrt (R.rows + R.cols - 1)

/-- The dual cost of one threshold decision. -/
def decCost : ℝ := Real.sqrt (∑ k : Fin (numRects H), rectCost (rectAt H k) ^ 2)

/-- The number of binary-search levels. -/
def levels (n W : ℕ) (H : WeightedGraph (Fin n)) : ℕ :=
  Nat.clog 2 (scale H * (W * n * n + 1))

variable {H}

theorem rectAt_mem (k : Fin (numRects H)) : rectAt H k ∈ allRects H := List.get_mem _ _

theorem size_le_totSize (k : Fin (numRects H)) : (rectAt H k).size ≤ totSize H :=
  List.le_sum_of_mem (List.mem_map_of_mem (rectAt_mem k))

theorem rows_lt_base (k : Fin (numRects H)) : (rectAt H k).rows < base H := by
  have := size_le_totSize k
  unfold Rect.size at this
  unfold base
  omega

theorem cols_lt_base (k : Fin (numRects H)) : (rectAt H k).cols < base H := by
  have := size_le_totSize k
  unfold Rect.size at this
  unfold base
  omega

theorem rank_lt_scale (k : Fin (numRects H)) {i j : ℕ} (hi : i < base H) (hj : j < base H) :
    rank (base H) k i j < scale H := by
  unfold rank scale
  have hk : (k : ℕ) + 1 ≤ numRects H := k.isLt
  have h1 : (k * base H + i) * base H + j < (k * base H + i + 1) * base H := by nlinarith
  have h2 : k * base H + i + 1 ≤ numRects H * base H := by nlinarith
  calc (k * base H + i) * base H + j < (k * base H + i + 1) * base H := h1
    _ ≤ numRects H * base H * base H := Nat.mul_le_mul_right _ h2

theorem rank_digits (B k i j : ℕ) (hi : i < B) (hj : j < B) :
    rank B k i j / (B * B) = k ∧ (rank B k i j / B) % B = i ∧ rank B k i j % B = j := by
  have hB : 0 < B := by omega
  unfold rank
  have e1 : (k * B + i) * B + j = (i * B + j) + k * (B * B) := by ring
  have e2 : (k * B + i) * B + j = j + (k * B + i) * B := by ring
  have hlt : i * B + j < B * B := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
  · rw [e2, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hj, zero_add]
    rw [show k * B + i = i + k * B by ring, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  · rw [e2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

/-- The scores of a rectangle are Monge on every promise input. -/
theorem cellVal_monge (k : Fin (numRects H)) (x : Promise n W H) :
    ∀ i i' j j', i < i' → i' < (rectAt H k).rows → j < j' → j' < (rectAt H k).cols →
      cellVal H k i j (pread H x ((rectAt H k).cell i j)) +
          cellVal H k i' j' (pread H x ((rectAt H k).cell i' j')) ≤
        cellVal H k i j' (pread H x ((rectAt H k).cell i j')) +
          cellVal H k i' j (pread H x ((rectAt H k).cell i' j)) := by
  intro i i' j j' hii hi' hjj hj'
  have hM := (allRects_valid (rectAt_mem k)).2.2.1 x.val.toWeighted i i' j j' hii hi' hjj hj'
  simp only [CapacityGraph.toWeighted_cut] at hM
  have hN : x.val.cut ((rectAt H k).cell i j) + x.val.cut ((rectAt H k).cell i' j') ≤
      x.val.cut ((rectAt H k).cell i j') + x.val.cut ((rectAt H k).cell i' j) := by
    exact_mod_cast hM
  have h := Nat.mul_le_mul_left (scale H) hN
  rw [Nat.mul_add, Nat.mul_add] at h
  simp only [cellVal, pread, capacityRead_val, rank]
  nlinarith

/-- **One threshold decision costs `decCost H`**, for every threshold. -/
theorem hasDualOn_thr (θ : ℕ) :
    HasDualOn (pread (W := W) H) (fun x => thr H x θ) (decCost H) := by
  have hpos : ∀ k, 0 < rectCost (rectAt H k) := by
    intro k
    obtain ⟨hr, hb, -⟩ := allRects_valid (rectAt_mem k)
    unfold rectCost
    have : (1 : ℝ) ≤ (rectAt H k).rows + (rectAt H k).cols - 1 := by
      have h1 : (1 : ℝ) ≤ (rectAt H k).rows := by exact_mod_cast hr
      have h2 : (1 : ℝ) ≤ (rectAt H k).cols := by exact_mod_cast hb
      linarith
    have := Real.sqrt_pos.mpr (lt_of_lt_of_le one_pos this)
    positivity
  have h := hasDualOn_or (read := pread (W := W) H) (P := Fin (numRects H))
    (f := fun k x => decide (∃ i < (rectAt H k).rows, ∃ j < (rectAt H k).cols,
      cellVal H k i j (pread H x ((rectAt H k).cell i j)) ≤ θ))
    (a := fun k => rectCost (rectAt H k)) hpos fun k => by
      obtain ⟨hr, hb, -⟩ := allRects_valid (rectAt_mem k)
      exact hasDualOn_mongeDecide (pread H) (rectAt H k).cell (cellVal H k) _ _ hr hb
        (cellVal_monge k) θ
  refine h.ofEq fun x => ?_
  simp [thr]

/-! ## The least score -/

/-- The valid cells, as triples of digits. -/
def cells : Finset (Fin (numRects H) × Fin (base H) × Fin (base H)) :=
  Finset.univ.filter fun c => (c.2.1 : ℕ) < (rectAt H c.1).rows ∧ (c.2.2 : ℕ) < (rectAt H c.1).cols

/-- The score of a valid cell on input `x`. -/
def score (x : Promise n W H) (c : Fin (numRects H) × Fin (base H) × Fin (base H)) : ℕ :=
  cellVal H c.1 c.2.1 c.2.2 (pread H x ((rectAt H c.1).cell c.2.1 c.2.2))

theorem thr_eq (x : Promise n W H) (θ : ℕ) :
    thr H x θ = decide (∃ c ∈ cells (H := H), score x c ≤ θ) := by
  unfold thr cells score
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, i, hi, j, hj, hle⟩
    exact ⟨(k, ⟨i, lt_trans hi (rows_lt_base k)⟩, ⟨j, lt_trans hj (cols_lt_base k)⟩),
      ⟨hi, hj⟩, hle⟩
  · rintro ⟨c, ⟨hi, hj⟩, hle⟩
    exact ⟨c.1, c.2.1, hi, c.2.2, hj, hle⟩

theorem score_lt (x : Promise n W H) (c : Fin (numRects H) × Fin (base H) × Fin (base H)) :
    score x c < scale H * (W * n * n + 1) := by
  unfold score cellVal
  have h1 := rank_lt_scale c.1 c.2.1.isLt c.2.2.isLt
  have h2 : (pread H x ((rectAt H c.1).cell c.2.1 c.2.2)).val ≤ W * n * n :=
    Nat.lt_succ_iff.mp (pread H x _).isLt
  have h3 := Nat.mul_le_mul_left (scale H) h2
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- A fixed proper singleton (for `n ≥ 2`), returned when a transcript does not decode to a cell. -/
def fallbackShore (n : ℕ) : Finset (Fin n) := if hn : 0 < n then {⟨0, hn⟩} else ∅

/-- The shore decoded from a transcript: if the decoded score is below
`scale H · (W n² + 1)` (every honest score is, `score_lt`), its remainder modulo the scale is a
rank, and if the rank's digits name a cell of a rectangle, that cell; in every other case the
fixed singleton. -/
def shoreOf (tr : Fin (levels n W H) → Bool) : Finset (Fin n) :=
  let s := bsDecode (levels n W H) tr
  let u := s % scale H
  if s < scale H * (W * n * n + 1) then
    if hk : u / (base H * base H) < numRects H then
      if (u / base H) % base H < (rectAt H ⟨_, hk⟩).rows ∧
          u % base H < (rectAt H ⟨_, hk⟩).cols then
        (rectAt H ⟨_, hk⟩).cell ((u / base H) % base H) (u % base H)
      else fallbackShore n
    else fallbackShore n
  else fallbackShore n

/-- An out-of-range decoded score gives the fixed singleton. -/
theorem shoreOf_of_not_lt {tr : Fin (levels n W H) → Bool}
    (h : ¬ bsDecode (levels n W H) tr < scale H * (W * n * n + 1)) :
    shoreOf (H := H) tr = fallbackShore n := by
  unfold shoreOf
  dsimp only
  rw [ite_eq_right h]

/-- **Every decoded shore is proper**, on every transcript. -/
theorem shoreOf_proper (hn : 2 ≤ n) (tr : Fin (levels n W H) → Bool) :
    ProperShore (shoreOf (H := H) tr) := by
  have hfb : ProperShore (fallbackShore n) := by
    rw [fallbackShore, dite_eq_left (show 0 < n by omega)]
    exact properShore_singleton _ (by simpa using hn)
  unfold shoreOf
  dsimp only
  split_ifs with hs hk hc
  · exact (allRects_valid (rectAt_mem _)).2.2.2 _ hc.1 _ hc.2
  all_goals exact hfb

/-- **Correct decoding.** On every promise input, the transcript of the true answers decodes
to a minimum cut of `G`. -/
theorem isMinCut_shoreOf (hn : 2 ≤ n) (hpos : 0 < mincutValue H) (x : Promise n W H) :
    IsMinCut x.val.toWeighted (shoreOf (H := H) (bsTranscript (levels n W H) (thr H) x)) := by
  -- some cell is a minimum cut of `G`
  obtain ⟨R, hR, i₀, hi₀, j₀, hj₀, hmin⟩ := allRects_cover hn x.2 hpos
  obtain ⟨k₀, hk₀⟩ := List.mem_iff_get.mp hR
  have hk₀' : rectAt H k₀ = R := hk₀
  set c₀ : Fin (numRects H) × Fin (base H) × Fin (base H) :=
    (k₀, ⟨i₀, lt_trans hi₀ (hk₀' ▸ rows_lt_base k₀)⟩, ⟨j₀, lt_trans hj₀ (hk₀' ▸ cols_lt_base k₀)⟩)
  have hc₀ : c₀ ∈ cells (H := H) := by
    simp only [cells, Finset.mem_filter, Finset.mem_univ, true_and, c₀, hk₀']
    exact ⟨hi₀, hj₀⟩
  -- the least score and its cell
  obtain ⟨c, hc, hcmin⟩ := Finset.exists_min_image (cells (H := H)) (score x) ⟨c₀, hc₀⟩
  set s := score x c with hs
  have hthr : ∀ θ, thr H x θ = decide (s ≤ θ) := by
    intro θ
    rw [thr_eq]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun ⟨c', hc', h⟩ => le_trans (hcmin c' hc') h, fun h => ⟨c, hc, h⟩⟩
  have hslt : s < 2 ^ levels n W H :=
    lt_of_lt_of_le (score_lt x c) (Nat.le_pow_clog (by norm_num) _)
  have hdec : bsDecode (levels n W H) (bsTranscript (levels n W H) (thr H) x) = s := by
    rw [bsDecode_bsTranscript, bsLo_correct _ _ s hslt hthr]
  -- decode the digits of the least score
  have hcv : c.2.1.val < (rectAt H c.1).rows ∧ c.2.2.val < (rectAt H c.1).cols := by
    simpa [cells] using hc
  set v := x.val.cut ((rectAt H c.1).cell c.2.1 c.2.2) with hv
  have hsform : s = rank (base H) c.1 c.2.1 c.2.2 + v * scale H := by
    rw [hs, score, cellVal, pread, capacityRead_val, ← hv]
    ring
  have hrank := rank_lt_scale c.1 c.2.1.isLt c.2.2.isLt
  have hmod : s % scale H = rank (base H) c.1 c.2.1 c.2.2 := by
    rw [hsform, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrank]
  obtain ⟨d1, d2, d3⟩ := rank_digits (base H) c.1 c.2.1 c.2.2 c.2.1.isLt c.2.2.isLt
  have hout : shoreOf (H := H) (bsTranscript (levels n W H) (thr H) x) =
      (rectAt H c.1).cell c.2.1 c.2.2 := by
    have hrange : s < scale H * (W * n * n + 1) := score_lt x c
    simp only [shoreOf, hdec, hrange, hmod, d1, d2, d3, c.1.isLt, dite_true, Fin.eta, hcv,
      and_self, ite_true]
  rw [hout]
  refine ⟨(allRects_valid (rectAt_mem c.1)).2.2.2 _ hcv.1 _ hcv.2, fun T hT => ?_⟩
  -- the least score has the least cut value, which is the minimum
  have hle := hcmin c₀ hc₀
  have hval : v ≤ x.val.cut ((rectAt H k₀).cell i₀ j₀) := by
    have hr0 := rank_lt_scale k₀ (lt_trans hi₀ (hk₀' ▸ rows_lt_base k₀))
      (lt_trans hj₀ (hk₀' ▸ cols_lt_base k₀))
    simp only [score, cellVal, pread, capacityRead_val, c₀] at hle
    rw [hsform] at hle
    by_contra hgt
    push Not at hgt
    have := Nat.mul_le_mul_left (scale H) hgt
    rw [Nat.mul_succ] at this
    nlinarith
  have hmin' := hmin.2 T hT
  rw [← hk₀'] at hmin'
  simp only [CapacityGraph.toWeighted_cut] at hmin' ⊢
  rw [← hv]
  exact le_trans (by exact_mod_cast hval) hmin'

end Scores

/-! ## The algorithm -/

section Algorithm

open scoped Classical in
/-- **The search with positive minimum cut**: an algorithm with at most
`8192 (1 + m · decCost H) + 1` queries, error `1/16` on the promise. The transcript algorithm
comes from one uniform extraction; one final native query reads the value of the decoded
shore. -/
theorem exists_search (n W : ℕ) (hn : 2 ≤ n) (H : WeightedGraph (Fin n))
    (hpos : 0 < mincutValue H) :
    ∃ (q : ℕ) (Work : Type) (_ : Fintype Work) (_ : DecidableEq Work)
      (T : CutQAlg n W (Finset (Fin n) × CutAnswer n W) Work),
      (q : ℝ) ≤ 8192 * (1 + (levels n W H : ℝ) * decCost H) + 1 ∧
      SolvesWithErrorOn T q (pread (W := W) H) (fun x => Good x.val) (1 / 16) := by
  have hc : 0 ≤ decCost H := Real.sqrt_nonneg _
  have hdual := hasDualOn_bsTranscript (pread (W := W) H) (thr H) (hasDualOn_thr (W := W))
    (levels n W H)
  obtain ⟨K, hK, P, hP⟩ := hdual
  obtain ⟨q, ⟨Work, hWork, hWorkEq, A, hA⟩, hq⟩ :=
    exists_algorithm_of_dualPairOn_uniform P hP (mul_nonneg (Nat.cast_nonneg _) hc)
  -- one native query at the decoded shore; the output is that shore and the answer read
  let sel : (Fin (levels n W H) → Bool) → Fin 1 → Option (Finset (Fin n)) :=
    fun tr _ => some (shoreOf (H := H) tr)
  let dec : (Fin (levels n W H) → Bool) → (Fin 1 → Option (CutAnswer n W)) →
      Finset (Fin n) × CutAnswer n W :=
    fun tr ans => (shoreOf (H := H) tr, (ans 0).getD 0)
  refine ⟨q + 1, _, inferInstance, inferInstance, A.postQuery sel q dec, ?_, ?_⟩
  · have hq' : (q : ℝ) ≤ 8192 * (1 + (levels n W H : ℝ) * decCost H) := by
      simpa [uniformExtractionConstant] using hq
    push_cast
    linarith
  · refine solves_of_computes (computes_postQuery hA sel dec
      (g := fun x => (shoreOf (H := H) (bsTranscript (levels n W H) (thr H) x),
        pread H x (shoreOf (H := H) (bsTranscript (levels n W H) (thr H) x))))
      fun x => rfl) fun x => ⟨isMinCut_shoreOf hn hpos x, rfl⟩

open scoped Classical in
/-- **The zero-cut case**: a proper zero cut of `H` is a zero cut of `G`; one native query reads
its value. -/
theorem exists_search_zero (n W : ℕ) (H : WeightedGraph (Fin n)) {S : Finset (Fin n)}
    (hS : ProperShore S) (hzero : H.cut S = 0) :
    ∃ (Work : Type) (_ : Fintype Work) (_ : DecidableEq Work)
      (T : CutQAlg n W (Finset (Fin n) × CutAnswer n W) Work),
      SolvesWithErrorOn T 1 (pread (W := W) H) (fun x => Good x.val) (1 / 16) := by
  have h0 : ComputesWithErrorOn (constAlg (Finset (Fin n)) (CutAnswer n W) S) 0
      (pread (W := W) H) (fun _ => S) (1 / 16) :=
    computesWithErrorOn_const _ _ (fun _ => rfl) (by norm_num)
  refine ⟨_, inferInstance, inferInstance,
    (constAlg (Finset (Fin n)) (CutAnswer n W) S).postQuery (fun S' (_ : Fin 1) => some S') 0
      (fun S' ans => (S', (ans 0).getD 0)),
    solves_of_computes (computes_postQuery h0 _ _ (g := fun x => (S, pread H x S))
      fun x => rfl) fun x => ⟨⟨hS, fun T _ => ?_⟩, rfl⟩⟩
  have hG : x.val.cut S = 0 := by
    have := x.2.cut_eq_zero hzero
    simpa using this
  simp only [CapacityGraph.toWeighted_cut, hG, Nat.cast_zero]
  exact Nat.cast_nonneg _

end Algorithm

/-! ## The query bound -/

section Bound

variable {n W : ℕ}

theorem two_le_pow_logP (n W : ℕ) : 2 * n * (W + 1) ≤ 2 ^ (logP n W - 1) := by
  unfold logP
  simpa using Nat.le_pow_clog (by norm_num : 1 < 2) (2 * n * (W + 1))

theorem one_le_logP (n W : ℕ) : 1 ≤ logP n W := by unfold logP; omega

theorem n_le_pow_logP (n W : ℕ) : n ≤ 2 ^ logP n W := by
  have h := two_le_pow_logP n W
  have h2 : 2 ^ (logP n W - 1) ≤ 2 ^ logP n W := Nat.pow_le_pow_right (by norm_num) (by omega)
  nlinarith

theorem clog_le_logP (n W : ℕ) : Nat.clog 2 n ≤ logP n W := by
  have : n ≤ 2 * n * (W + 1) := by nlinarith
  unfold logP
  have := Nat.clog_mono_right 2 this
  omega

theorem log_le_logP (n W : ℕ) : Nat.log 2 n ≤ logP n W :=
  (Nat.log_le_clog 2 n).trans (clog_le_logP n W)

/-- The total size is at most `960 n L²`. -/
theorem totSize_le (H : WeightedGraph (Fin n)) (hpos : 0 < mincutValue H) :
    totSize H ≤ 960 * n * logP n W ^ 2 := by
  have h := sum_size_allRects_le H hpos
  have hc := clog_le_logP n W
  have hL := one_le_logP n W
  unfold totSize
  unfold coverSize at h
  calc ((allRects H).map Rect.size).sum ≤ 5 * (Nat.clog 2 n + 3) * (24 * n * (Nat.clog 2 n + 1)) := h
    _ ≤ 5 * (4 * logP n W) * (24 * n * (2 * logP n W)) := by
        gcongr <;> omega
    _ = 960 * n * logP n W ^ 2 := by ring

/-- The number of rectangles is at most the total size. -/
theorem numRects_le_totSize (H : WeightedGraph (Fin n)) : numRects H ≤ totSize H :=
  length_le_sum_size _ fun R hR => by
    have := (allRects_valid hR).1
    unfold Rect.size
    omega

/-- **`m = O(L)`**: at most `42 L` binary-search levels. -/
theorem levels_le (hn : 2 ≤ n) (H : WeightedGraph (Fin n)) (hpos : 0 < mincutValue H) :
    levels n W H ≤ 42 * logP n W := by
  unfold levels
  apply Nat.clog_le_of_le_pow
  have hL := one_le_logP n W
  have hK := two_le_pow_logP n W
  have hP : 2 ^ (logP n W - 1) ≤ 2 ^ logP n W := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hnK : n ≤ 2 ^ logP n W := by nlinarith
  have hWK : W + 1 ≤ 2 ^ logP n W := by nlinarith
  have hLL : logP n W ≤ 2 ^ logP n W := Nat.lt_two_pow_self.le
  have hT := totSize_le (W := W) H hpos
  have hN := numRects_le_totSize H
  generalize logP n W = L at hL hK hP hnK hWK hLL hT ⊢
  have hpow1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have h3 : 2 ^ (3 * L) = 2 ^ L * 2 ^ L * 2 ^ L := by
    rw [show 3 * L = L + L + L by ring, pow_add, pow_add]
  have hB : base H ≤ 1024 * 2 ^ (3 * L) := by
    unfold base
    have h1 : L ^ 2 ≤ 2 ^ L * 2 ^ L := by rw [sq]; exact Nat.mul_le_mul hLL hLL
    have h2 : n * L ^ 2 ≤ 2 ^ L * (2 ^ L * 2 ^ L) := Nat.mul_le_mul hnK h1
    have h4 : 1 ≤ 2 ^ L * 2 ^ L * 2 ^ L := by nlinarith
    nlinarith
  have hN' : numRects H ≤ 1024 * 2 ^ (3 * L) := by
    unfold base at hB
    omega
  have hscale : scale H ≤ 2 ^ 30 * 2 ^ (9 * L) := by
    unfold scale
    calc numRects H * base H * base H
        ≤ (1024 * 2 ^ (3 * L)) * (1024 * 2 ^ (3 * L)) * (1024 * 2 ^ (3 * L)) := by gcongr
      _ = 2 ^ 30 * 2 ^ (9 * L) := by
          rw [show 9 * L = 3 * L + 3 * L + 3 * L by ring, pow_add, pow_add]
          norm_num
          ring
  have hval : W * n * n + 1 ≤ 2 ^ (3 * L) := by
    have h1 : 1 ≤ n * n := by nlinarith
    have h2 : W * n * n + 1 ≤ (W + 1) * n * n := by nlinarith
    have h4 : (W + 1) * n * n ≤ 2 ^ L * 2 ^ L * 2 ^ L :=
      Nat.mul_le_mul (Nat.mul_le_mul hWK hnK) hnK
    omega
  calc scale H * (W * n * n + 1) ≤ (2 ^ 30 * 2 ^ (9 * L)) * 2 ^ (3 * L) := by gcongr
    _ = 2 ^ (30 + 12 * L) := by
        rw [show 30 + 12 * L = 30 + 9 * L + 3 * L by ring, pow_add, pow_add]
    _ ≤ 2 ^ (42 * L) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **`decCost H ≤ 64 · 31 · L² √n`**. -/
theorem decCost_le (H : WeightedGraph (Fin n)) (hpos : 0 < mincutValue H) :
    decCost H ≤ 64 * 31 * (logP n W : ℝ) ^ 2 * Real.sqrt n := by
  have hL : (1 : ℝ) ≤ (logP n W : ℝ) := by exact_mod_cast one_le_logP n W
  have hlogn : ((Nat.log 2 n : ℕ) : ℝ) ≤ (logP n W : ℝ) := by exact_mod_cast log_le_logP n W
  have hT : (totSize H : ℝ) ≤ 960 * n * (logP n W : ℝ) ^ 2 := by
    exact_mod_cast totSize_le (W := W) H hpos
  generalize (logP n W : ℝ) = L at hL hlogn hT ⊢
  -- each rectangle: `a_k² ≤ (64 L)² size_k`
  have hk : ∀ k : Fin (numRects H), rectCost (rectAt H k) ^ 2 ≤
      (64 * L) ^ 2 * ((rectAt H k).size : ℝ) := by
    intro k
    have hrows := allRects_rows_le (rectAt_mem k)
    have hlog : ((Nat.log 2 (rectAt H k).rows : ℕ) : ℝ) ≤ L :=
      le_trans (by exact_mod_cast Nat.log_mono_right hrows) hlogn
    obtain ⟨hr, hb, -⟩ := allRects_valid (rectAt_mem k)
    have hr' : (1 : ℝ) ≤ (rectAt H k).rows := by exact_mod_cast hr
    have hsz : ((rectAt H k).rows : ℝ) + (rectAt H k).cols - 1 ≤ ((rectAt H k).size : ℝ) := by
      unfold Rect.size; push_cast; linarith
    have hnn : (0 : ℝ) ≤ ((rectAt H k).rows : ℝ) + (rectAt H k).cols - 1 := by
      have h2 : (0 : ℝ) ≤ (rectAt H k).cols := Nat.cast_nonneg _
      linarith
    unfold rectCost
    rw [mul_pow, mul_pow, Real.sq_sqrt hnn]
    have h1 : (1 + ((Nat.log 2 (rectAt H k).rows : ℕ) : ℝ)) ≤ 2 * L := by linarith
    have h0 : (0 : ℝ) ≤ 1 + ((Nat.log 2 (rectAt H k).rows : ℕ) : ℝ) := by positivity
    have h2 : (1 + ((Nat.log 2 (rectAt H k).rows : ℕ) : ℝ)) ^ 2 ≤ (2 * L) ^ 2 :=
      pow_le_pow_left₀ h0 h1 2
    have hsz0 : (0 : ℝ) ≤ ((rectAt H k).size : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hsumeq : ∑ k : Fin (numRects H), ((rectAt H k).size : ℝ) = (totSize H : ℝ) := by
    have h1 : ((totSize H : ℕ) : ℝ) = ((allRects H).map (fun R => (R.size : ℝ))).sum := by
      unfold totSize
      rw [Nat.cast_list_sum, List.map_map]
      rfl
    rw [h1, ← sum_fin_get]
    rfl
  have hsum : ∑ k : Fin (numRects H), rectCost (rectAt H k) ^ 2 ≤
      (64 * L) ^ 2 * (totSize H : ℝ) := by
    calc ∑ k : Fin (numRects H), rectCost (rectAt H k) ^ 2
        ≤ ∑ k : Fin (numRects H), (64 * L) ^ 2 * ((rectAt H k).size : ℝ) :=
          Finset.sum_le_sum fun k _ => hk k
      _ = (64 * L) ^ 2 * (totSize H : ℝ) := by rw [← Finset.mul_sum, hsumeq]
  unfold decCost
  calc Real.sqrt (∑ k : Fin (numRects H), rectCost (rectAt H k) ^ 2)
      ≤ Real.sqrt ((64 * L) ^ 2 * (960 * n * L ^ 2)) := by
        apply Real.sqrt_le_sqrt
        exact hsum.trans (mul_le_mul_of_nonneg_left hT (sq_nonneg _))
    _ = 64 * L * L * Real.sqrt 960 * Real.sqrt n := by
        rw [show (64 * L) ^ 2 * (960 * n * L ^ 2) = (64 * L * L) ^ 2 * (960 * n) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
          Real.sqrt_mul (by norm_num)]
        ring
    _ ≤ 64 * L * L * 31 * Real.sqrt n := by
        have : Real.sqrt 960 ≤ 31 := by
          rw [Real.sqrt_le_left (by norm_num)]
          norm_num
        have h0 : 0 ≤ 64 * L * L := by positivity
        have h1 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
        nlinarith [mul_nonneg h0 h1]
    _ = 64 * 31 * L ^ 2 * Real.sqrt n := by ring

end Bound

/-! ## The first deliverable -/

open scoped Classical in
/-- The first deliverable with its constants `C = 8192 · 83329 + 1` and `d = 3`
(`exactFromApprox_upper`): for `n ≥ 2`, `W` and an explicit graph `H` on `Fin n`, one native
algorithm with `q ≤ (8192 · 83329 + 1) √n (logP n W)³` queries returns, with probability at least
`9/10` on every `G` that `H` approximates, a minimum proper shore of `G` and its exact cut value. -/
theorem exactFromApprox_explicit (n W : ℕ) (hn : 2 ≤ n) (H : WeightedGraph (Fin n)) :
    ∃ (q : ℕ) (Work : Type) (_ : Fintype Work) (_ : DecidableEq Work)
      (T : CutQAlg n W (Finset (Fin n) × CutAnswer n W) Work),
      (q : ℝ) ≤ (8192 * 83329 + 1) * Real.sqrt n * (logP n W : ℝ) ^ 3 ∧
      ∀ G : CapacityGraph (Fin n) W, ApproximatesCuts G.toWeighted H →
        9 / 10 ≤ successProbOn T q capacityRead Good G := by
  have hsqrt : (1 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    exact_mod_cast (show 1 ≤ n by omega)
  have hL : (1 : ℝ) ≤ (logP n W : ℝ) := by exact_mod_cast one_le_logP n W
  have hconv : ∀ {Work : Type} [Fintype Work] [DecidableEq Work]
      {T : CutQAlg n W (Finset (Fin n) × CutAnswer n W) Work} {q : ℕ},
      SolvesWithErrorOn T q (pread (W := W) H) (fun x => Good x.val) (1 / 16) →
      ∀ G : CapacityGraph (Fin n) W, ApproximatesCuts G.toWeighted H →
        9 / 10 ≤ successProbOn T q capacityRead Good G := by
    intro Work _ _ T q h G hG
    have := h ⟨G, hG⟩
    exact le_trans (by norm_num) this
  by_cases hpos : 0 < mincutValue H
  · obtain ⟨q, Work, hWork, hWorkEq, T, hq, hT⟩ := exists_search n W hn H hpos
    refine ⟨q, Work, hWork, hWorkEq, T, ?_, hconv hT⟩
    have hm : (levels n W H : ℝ) ≤ 42 * (logP n W : ℝ) := by
      exact_mod_cast levels_le (W := W) hn H hpos
    have hc := decCost_le (W := W) H hpos
    have hc0 : 0 ≤ decCost H := Real.sqrt_nonneg _
    have hm0 : (0 : ℝ) ≤ levels n W H := Nat.cast_nonneg _
    set L : ℝ := (logP n W : ℝ)
    have hprod : (levels n W H : ℝ) * decCost H ≤
        42 * L * (64 * 31 * L ^ 2 * Real.sqrt n) :=
      mul_le_mul hm hc hc0 (by positivity)
    have hone : (1 : ℝ) ≤ Real.sqrt n * L ^ 3 := by
      have : (1 : ℝ) ≤ L ^ 3 := one_le_pow₀ hL
      nlinarith
    calc (q : ℝ) ≤ 8192 * (1 + (levels n W H : ℝ) * decCost H) + 1 := hq
      _ ≤ 8192 * (Real.sqrt n * L ^ 3 + 42 * L * (64 * 31 * L ^ 2 * Real.sqrt n)) +
          Real.sqrt n * L ^ 3 := by
          linarith
      _ = (8192 * 83329 + 1) * Real.sqrt n * L ^ 3 := by ring
  · have hzero : mincutValue H = 0 := le_antisymm (not_lt.mp hpos) (mincutValue_nonneg H)
    obtain ⟨S, hS, hSval⟩ := exists_isMinCut H
      ⟨{⟨0, by omega⟩}, (mem_properShores _).mpr
        (properShore_singleton _ (by simpa using hn))⟩
    obtain ⟨Work, hWork, hWorkEq, T, hT⟩ := exists_search_zero n W H hS.1 (hSval.trans hzero)
    refine ⟨1, Work, hWork, hWorkEq, T, ?_, hconv hT⟩
    have hone : (1 : ℝ) ≤ Real.sqrt n * (logP n W : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ (logP n W : ℝ) ^ 3 := one_le_pow₀ hL
      nlinarith
    push_cast
    nlinarith

open scoped Classical in
/-- **Exact search given an approximating graph** (the plan's first deliverable). There are
universal constants `C > 0` and `d` such that for all `n ≥ 2`, `W` and every explicit graph `H`
on `Fin n`, one native quantum cut-query algorithm with `q ≤ C √n (logP n W)^d` queries returns,
with probability at least `9/10` on every `G : CapacityGraph (Fin n) W` that `H` approximates
(`97 c_G ≤ 100 c_H ≤ 103 c_G` on every shore), a minimum proper shore of `G` and its exact cut
value. The algorithm depends on `n, W, H` only. Constants: `C = 8192 · 83329 + 1`, `d = 3`
(`exactFromApprox_explicit`). -/
theorem exactFromApprox_upper :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ (n W : ℕ), 2 ≤ n → ∀ H : WeightedGraph (Fin n),
      ∃ (q : ℕ) (Work : Type) (_ : Fintype Work) (_ : DecidableEq Work)
        (T : CutQAlg n W (Finset (Fin n) × CutAnswer n W) Work),
        (q : ℝ) ≤ C * Real.sqrt n * (logP n W : ℝ) ^ d ∧
        ∀ G : CapacityGraph (Fin n) W, ApproximatesCuts G.toWeighted H →
          9 / 10 ≤ successProbOn T q capacityRead Good G :=
  ⟨8192 * 83329 + 1, 3, by norm_num, exactFromApprox_explicit⟩

end

end CutQueryComplexity.Quantum.WeightedGlobalMinCut
