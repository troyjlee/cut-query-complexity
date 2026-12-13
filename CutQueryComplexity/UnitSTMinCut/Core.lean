import CutQueryComplexity.CanonicalST.Core
import CutQueryComplexity.Recovery.BoundedCounts
import CutQueryComplexity.StarContraction2022.Common.Basic
import CutQueryComplexity.BoundedFlowMinCut.Basic
import CutQueryComplexity.Search.BinarySearch
import CutQueryComplexity.Search.Combinators
import CutQueryComplexity.UnitSTMinCut.Guard
import CutQueryComplexity.TwoRespecting.ProgInterface

/-!
# Candidate-shore preprocessing with `O(nD)` queries (det-sparsifier.tex, Section 8)

This module implements the preprocessing of `\subsection{Candidate shores}` of det-sparsifier.tex
(Section 8, before Lemma 31 `lem:shore-count`) as a public program
`Core.prepProgram D : Search.Comp (Finset V) ℝ (CanonicalST.CoreData V)`:

1. Query every degree once (validated singleton cuts, `degreeQ`).
2. Peel: while the cached induced degree of some current vertex `v` is below `D`, learn its
   remaining row and delete it (`peelLoop`). The row is the indicator of the neighbours of `v`
   among the other current vertices `T`, a binary vector on the `N = n` coordinates `V` (zero
   outside `T`) with fewer than `D` ones; since `D ≥ n^{1/4}` it is recovered by Lemma 18(ii)
   (`lem:counts`) from the public family `Recovery.sparseCountFamily V D`. Every measurement is
   the subset sum over a test `X` restricted to `T`, which is one rectangle `e({v}, X ∩ T)`
   (`rectQ`, three cut queries) (`rowDecode`).
3. For every surviving core vertex `v`, binary-search (`Search.findFirst`) the public order of
   the core (`Split.left j C`, the first `j` core vertices) for the shortest prefix containing
   `D` neighbours of `v`, and recover these `D` neighbours by Lemma 18(ii) in the same way
   (`seedRow`).

The peeling state, the degree cache and the assembly of the output are those of the library's
earlier canonical-terminal development (`CanonicalST.PeelState`, `peelStep`, `assembleCore`), so
the output satisfies the existing specification `CanonicalST.CoreSpec G D` (`prep_spec`): the
learned graph `K` is exactly the set of edges with an endpoint outside the core `C`, the seed
graph `J₀` lies in `G[C]` and has minimum degree at least `D` on `C`, and both have the stated
sizes. The core may be empty (then `K = G`, `prep_empty_core`), and a terminal may be peeled; the
fixed canonical family of `CanonicalST.Extension` keeps the terminal labels
(`prep_candidate_terminal`) and contains a minimum `t`–`s` shore of `K + L` for every graph `L`
supported in the core (`prep_canonical_optimum`), in particular of `G` itself
(`prep_canonical_optimum_input`). `prep_stDegree` packages the specification and the cost at the
paper's `D = ⌈√n L⌉`; `prepTree` is the same program as a budgeted `DTree`.

**Cost.** On *every* answer function, the program asks at most
`n + 3 n |F| + 3 n (⌊log₂ (n + 1)⌋ + 1)` cut queries, `F = sparseCountFamily V D`
(`prepProgram_cost_le`): each peeled vertex costs `3 |F|`, each core vertex at most
`3 (⌊log₂ (n + 1)⌋ + 1)` for its binary search plus `3 |F|`, and peeled and core vertices
together number `n` (`peelLoop_cost_add`). When `n ≤ D⁴`, Lemma 18(ii) gives `|F| ≤ 4096 D`
(`Recovery.sparseCountFamily_card_le`). For the paper's parameter `D = ⌈√n L⌉`,
`L = ⌈log₂ (2n)⌉` (`stDegree`), this is at most `12295 n D` (`prep_cost_stDegree`).

**Bounded branch.** The paper learns the graph exactly when `n` is bounded (so that
`2 ≤ D ≤ n`). Here no separate branch is needed: if `n ≤ D`, every vertex has degree below `D`, so
the same program peels every vertex, the core is empty and `K = G` (`prep_exact_of_card_le`);
the family `F` is then the singleton family, and the cost bound above still holds.

**Malformed replies.** The program is a total function of the answers. Rectangles and degrees are
validated (`rectQ`, `degreeQ`): each of the three raw replies of a rectangle must pass the raw-cut
check `Guard.rawOk` (an integer in `[0, |X| |Xᶜ|]` for the queried set `X`), and the rectangle
must be an integer in `[0, |S| |T|]`, otherwise it is the public default `0` (`rectDecode`,
`rectQ_raw`); a degree must be an integer in `[0, n − 1]`, otherwise `0`. The Lemma 18(ii)
decoder returns a binary vector with at most `D` ones or the public zero vector
(`Recovery.sparseCountDecode_sound`), every recovered row is a subset of the measured set, and
both loops have public fuel. The output graphs are unit graphs by construction
(`CanonicalST.decodeRecovered_unit`).

**Imports.** The validated queries `rectQ` and `degreeQ` are defined here (with the semantics of
`UnitAllPairsMinCut.Rect`), so the import closure of this module and of `UnitSTMinCut/Lemmas.lean`
contains no `UnitAllPairsMinCut` module; the Remark 35 endpoint may import both.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CutQueryComplexity.UnitSTMinCut.Core

open Finset WeightedGraph Search
open CutQueryComplexity.StarContraction2022.Recovery
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Validated rectangles and degrees

Local copies of the validated queries of the all-pairs development (`UnitAllPairsMinCut.Rect`),
with the same semantics, so that this module and every module importing it (in particular the
Remark 35 endpoint `UnitSTMinCut/Direct.lean`) does not depend on any `UnitAllPairsMinCut`
module. `rectQ S T` measures the number of edges between disjoint `S` and `T` with three cut
queries, `(c(S) + c(T) − c(S ∪ T)) / 2`, and accepts it only if it is an integer in
`[0, |S| |T|]` (`StarContraction2022.validateCount`), returning the public default `0`
otherwise. `degreeQ v` queries `{v}` and accepts a degree only if it is an integer in
`[0, n − 1]` (`BoundedFlowMinCut.decodeDegree`), returning `0` otherwise. On a simple graph both
return the true counts (`rectQ_eval`, `degreeQ_eval`). -/

/-- The neighbours of `v`. -/
def adj (G : WeightedGraph V) (v : V) : Finset V := univ.filter fun x => 0 < G.w v x

@[simp] theorem mem_adj {G : WeightedGraph V} {v x : V} : x ∈ adj G v ↔ 0 < G.w v x := by
  simp [adj]

/-- The number of ordered pairs of `S × T` joined by an edge. -/
def crossNat (G : WeightedGraph V) (S T : Finset V) : ℕ :=
  ((S ×ˢ T).filter fun e => 0 < G.w e.1 e.2).card

theorem crossNat_le (G : WeightedGraph V) (S T : Finset V) : crossNat G S T ≤ S.card * T.card :=
  (card_filter_le _ _).trans (card_product _ _).le

theorem cross_eq_crossNat {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G)
    (S T : Finset V) : G.cross S T = crossNat G S T := by
  unfold WeightedGraph.cross crossNat
  rw [← sum_product' (f := fun u v => G.w u v), card_filter]
  push_cast
  apply sum_congr rfl
  intro e _
  rcases hG e.1 e.2 with h | h <;> simp [h]

theorem crossNat_singleton (G : WeightedGraph V) (v : V) (T : Finset V) :
    crossNat G {v} T = (T ∩ adj G v).card := by
  unfold crossNat
  apply card_bij (fun e _ => e.2)
  · intro e he
    simp only [mem_filter, mem_product, mem_singleton] at he
    simp only [mem_inter, mem_adj]
    obtain ⟨⟨h1, h2⟩, h3⟩ := he
    rw [h1] at h3
    exact ⟨h2, h3⟩
  · intro e he e' he' h
    simp only [mem_filter, mem_product, mem_singleton] at he he'
    exact Prod.ext (he.1.1.trans he'.1.1.symm) h
  · intro u hu
    simp only [mem_inter, mem_adj] at hu
    exact ⟨(v, u), by simp [hu.1, hu.2], rfl⟩

/-- Accept a count only if it is an integer in `[0, bound]`; otherwise the default `0`. -/
def decodeCount (bound : ℕ) (a : ℝ) : ℕ :=
  ((StarContraction2022.validateCount bound a).map fun k => (k : ℕ)).getD 0

theorem decodeCount_natCast {bound k : ℕ} (hk : k ≤ bound) : decodeCount bound k = k := by
  simp [decodeCount, StarContraction2022.validateCount_of_nat bound k hk]

theorem decodeCount_le (bound : ℕ) (a : ℝ) : decodeCount bound a ≤ bound := by
  unfold decodeCount
  cases h : StarContraction2022.validateCount bound a with
  | none => simp
  | some k => simpa using (StarContraction2022.validateCount_spec h).2

/-- The decoding of the three raw replies `a, b, c` to `S`, `T`, `S ∪ T`: each must pass the
raw-cut check (`Guard.rawOk`: an integer in `[0, |X| |Xᶜ|]` for the queried set `X`), and the
rectangle `(a + b − c)/2` is accepted only as an integer in `[0, |S| |T|]`; otherwise the public
default `0`. -/
def rectDecode (S T : Finset V) (a b c : ℝ) : ℕ :=
  if Guard.rawOk S a && Guard.rawOk T b && Guard.rawOk (S ∪ T) c then
    decodeCount (S.card * T.card) ((a + b - c) / 2)
  else 0

/-- A validated rectangle `e(S, T)` for disjoint `S`, `T`: three cut queries, decoded by
`rectDecode` (raw replies checked, rectangle validated, public default `0` otherwise;
`rectQ_raw`). For overlapping sets the value is not an edge count (`rectQ_eval` assumes
`Disjoint S T`, which every call in this module satisfies). -/
def rectQ (S T : Finset V) : Comp (Finset V) ℝ ℕ :=
  (Comp.ask S).bind fun a => (Comp.ask T).bind fun b => (Comp.ask (S ∪ T)).bind fun c =>
    Comp.pure (rectDecode S T a b c)

theorem rectQ_eval {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G) {S T : Finset V}
    (h : Disjoint S T) : (rectQ S T).eval G.cut = crossNat G S T := by
  simp only [rectQ, Comp.eval_bind, Comp.eval_ask, Comp.eval_pure, rectDecode,
    Guard.rawOk_cut hG, Bool.and_self, ↓reduceIte]
  rw [← G.cross_eq_three_cuts h, cross_eq_crossNat hG, decodeCount_natCast (crossNat_le G S T)]

/-- **Rejection of impossible replies**: a nonzero rectangle means that all three raw replies
passed the raw-cut check; any failure gives the public default `0`. -/
theorem rectQ_raw (S T : Finset V) (o : Finset V → ℝ) (h : (rectQ S T).eval o ≠ 0) :
    Guard.rawOk S (o S) = true ∧ Guard.rawOk T (o T) = true ∧
      Guard.rawOk (S ∪ T) (o (S ∪ T)) = true := by
  simp only [rectQ, Comp.eval_bind, Comp.eval_ask, Comp.eval_pure] at h
  unfold rectDecode at h
  split_ifs at h with hok
  · simp only [Bool.and_eq_true] at hok
    exact ⟨hok.1.1, hok.1.2, hok.2⟩
  · exact absurd rfl h

@[simp] theorem rectQ_cost (S T : Finset V) (o : Finset V → ℝ) : (rectQ S T).cost o = 3 := by
  simp [rectQ]

/-- On a simple graph, the degree is the number of neighbours, at most `n − 1`. -/
theorem degree_eq_card_adj {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G) (v : V) :
    G.degree v = (adj G v).card ∧ (adj G v).card ≤ Fintype.card V - 1 := by
  constructor
  · unfold WeightedGraph.degree
    rw [card_eq_sum_ones, Nat.cast_sum]
    simp only [Nat.cast_one]
    rw [adj, sum_filter]
    apply sum_congr rfl
    intro u _
    rcases hG v u with h | h <;> simp [h]
  · have hv : v ∉ adj G v := by simp [mem_adj, G.diag]
    have hsub : adj G v ⊆ univ.erase v :=
      fun u hu => mem_erase.mpr ⟨fun h => hv (h ▸ hu), mem_univ u⟩
    have := card_le_card hsub
    rw [card_erase_of_mem (mem_univ v), card_univ] at this
    exact this

/-- A validated degree query: one cut query, accepted only as an integer in `[0, n − 1]`. -/
def degreeQ (v : V) : Comp (Finset V) ℝ ℕ :=
  (Comp.ask ({v} : Finset V)).map (BoundedFlowMinCut.decodeDegree (Fintype.card V))

theorem degreeQ_eval {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G) (v : V) :
    (((degreeQ v).eval G.cut : ℕ) : ℝ) = G.degree v := by
  obtain ⟨h1, h2⟩ := degree_eq_card_adj hG v
  simp only [degreeQ, Comp.eval_map, Comp.eval_ask, G.cut_singleton, h1,
    BoundedFlowMinCut.decodeDegree_natCast h2]

@[simp] theorem degreeQ_cost (v : V) (o : Finset V → ℝ) : (degreeQ v).cost o = 1 := by
  simp [degreeQ]

/-- On every answer function the validated degree lies in `[0, n − 1]`. -/
theorem degreeQ_le (v : V) (o : Finset V → ℝ) : (degreeQ v).eval o ≤ Fintype.card V - 1 := by
  simp only [degreeQ, Comp.eval_map, Comp.eval_ask]
  exact BoundedFlowMinCut.decodeDegree_le _ _

/-- On every answer function the validated rectangle lies in `[0, |S| |T|]`. -/
theorem rectQ_le (S T : Finset V) (o : Finset V → ℝ) : (rectQ S T).eval o ≤ S.card * T.card := by
  simp only [rectQ, Comp.eval_bind, Comp.eval_ask, Comp.eval_pure]
  unfold rectDecode
  split_ifs
  · exact decodeCount_le _ _
  · exact Nat.zero_le _

/-! ## Rows by Lemma 18(ii) -/

/-- The public measurement family of Lemma 18(ii) on the coordinates `V`, with support bound `D`:
every coordinate when `|V| ≤ D`, and otherwise the library's sparse family. -/
abbrev rowFamily (V : Type) [Fintype V] [DecidableEq V] (D : ℕ) : TestFamily V :=
  Recovery.sparseCountFamily V D

/-- **Row recovery by Lemma 18(ii)** (det-sparsifier.tex, `lem:counts`(ii)): measure the row of
`v` restricted to `T` on every test `X` of the public family, each measurement being the
rectangle `e({v}, X ∩ T)` (three cut queries), and decode the binary vector with at most `D` ones.
The output is the set of coordinates of `T` decoded as `1`. -/
def rowDecode (D : ℕ) (v : V) (T : Finset V) : Comp (Finset V) ℝ (Finset V) :=
  (Comp.tabulate (fun X : Finset V => rectQ {v} (X ∩ T))
      (rowFamily V D).toList).map fun ans =>
    T.filter fun u => Recovery.sparseCountDecode D (fun X => (ans X.1).getD 0) u = 1

/-- The row of `v` on `T` as a binary vector on all of `V`. -/
def rowVector (G : WeightedGraph V) (v : V) (T : Finset V) : V → ℕ :=
  fun u => if u ∈ T ∧ 0 < G.w v u then 1 else 0

theorem rowVector_le_one (G : WeightedGraph V) (v : V) (T : Finset V) (u : V) :
    rowVector G v T u ≤ 1 := by
  unfold rowVector; split_ifs <;> omega

theorem filter_rowVector (G : WeightedGraph V) (v : V) (T : Finset V) :
    T.filter (fun u => rowVector G v T u = 1) = AllPairs.rowSupport G v T := by
  unfold AllPairs.rowSupport
  apply filter_congr
  intro u hu
  unfold rowVector
  by_cases hp : 0 < G.w v u <;> simp [hu, hp]

theorem measure_rowVector (G : WeightedGraph V) (v : V) (T X : Finset V) :
    StarContraction2022.Recovery.measure X (rowVector G v T) =
      crossNat G {v} (X ∩ T) := by
  rw [crossNat_singleton]
  unfold StarContraction2022.Recovery.measure rowVector
  rw [sum_boole, Nat.cast_id]
  congr 1
  ext u
  simp [mem_adj]

theorem sum_rowVector (G : WeightedGraph V) (v : V) (T : Finset V) :
    ∑ u, rowVector G v T u = (AllPairs.rowSupport G v T).card := by
  unfold rowVector
  rw [sum_boole, Nat.cast_id]
  congr 1
  ext u
  simp [AllPairs.rowSupport]

/-- The honest answers to the row measurements are the signature of the row vector. -/
theorem rowDecode_answers {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G) (D : ℕ)
    {v : V} {T : Finset V} (hv : v ∉ T) :
    (fun X : rowFamily V D => (((Comp.tabulate
        (fun X : Finset V => rectQ {v} (X ∩ T))
        (rowFamily V D).toList).eval G.cut) X.1).getD 0) =
      signature (rowFamily V D) (rowVector G v T) := by
  funext X
  rw [Comp.eval_tabulate, ite_eq_left (mem_toList.mpr X.2),
    Option.getD_some, rectQ_eval hG
      (disjoint_singleton_left.mpr fun h => hv (mem_inter.mp h).2)]
  exact (measure_rowVector G v T X.1).symm

/-- **Lemma 18(ii) applied to a row**: on an honest unit graph, if `v ∉ T` and `v` has at most
`D` neighbours in `T`, the decoder returns exactly these neighbours. -/
theorem rowDecode_eval {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G) {D : ℕ}
    {v : V} {T : Finset V} (hv : v ∉ T) (hD : (AllPairs.rowSupport G v T).card ≤ D) :
    (rowDecode D v T).eval G.cut = AllPairs.rowSupport G v T := by
  simp only [rowDecode, Comp.eval_map]
  rw [rowDecode_answers hG D hv,
    Recovery.sparseCountDecode_correct (rowVector_le_one G v T)
      (by rw [sum_rowVector]; exact hD)]
  exact filter_rowVector G v T

/-- On every answer function the decoded row is a subset of the measured set. -/
theorem rowDecode_subset (o : Finset V → ℝ) (D : ℕ) (v : V) (T : Finset V) :
    (rowDecode D v T).eval o ⊆ T := by
  simp only [rowDecode, Comp.eval_map]
  exact filter_subset _ _

/-- On every answer function the decoded row has at most `D` elements: the validated decoder
returns a binary vector with at most `D` ones, or zero. -/
theorem rowDecode_card_le (o : Finset V → ℝ) (D : ℕ) (v : V) (T : Finset V) :
    ((rowDecode D v T).eval o).card ≤ D := by
  simp only [rowDecode, Comp.eval_map]
  set ans := (Comp.tabulate (fun X : Finset V => rectQ {v} (X ∩ T))
      (rowFamily V D).toList).eval o
  set y := Recovery.sparseCountDecode D (fun X : rowFamily V D => (ans X.1).getD 0)
  rcases Recovery.sparseCountDecode_sound D (fun X : rowFamily V D => (ans X.1).getD 0) with
    h0 | ⟨h1, h2, -⟩
  · have hy : y = 0 := h0
    have he : T.filter (fun u => y u = 1) = ∅ := by
      ext u
      simp [hy]
    rw [he, card_empty]
    exact Nat.zero_le _
  · calc (T.filter fun u => y u = 1).card ≤ (univ.filter fun u => y u = 1).card :=
          card_le_card (filter_subset_filter _ (subset_univ T))
      _ = ∑ u, y u := Recovery.card_ones_eq_sum h1
      _ ≤ D := h2

/-- Each row costs exactly three queries per test of the public family, on every answer
function. -/
theorem rowDecode_cost (o : Finset V → ℝ) (D : ℕ) (v : V) (T : Finset V) :
    (rowDecode D v T).cost o = 3 * (rowFamily V D).card := by
  simp only [rowDecode, Comp.cost_map, Comp.cost_tabulate, rectQ_cost,
    List.map_const', List.sum_replicate, length_toList, smul_eq_mul]
  ring

/-! ## Peeling -/

/-- **Degree peeling** (det-sparsifier.tex, Section 8, candidate shores): while some current
vertex has cached induced degree below `D`, recover its row among the other current vertices by
Lemma 18(ii) (`rowDecode`) and delete it, updating the cache (`CanonicalST.peelStep`). The low
vertex is a fixed choice from the public state. The public fuel bounds the number of steps. -/
def peelLoop (D : ℕ) : ℕ → CanonicalST.PeelState V → Comp (Finset V) ℝ (CanonicalST.PeelState V)
  | 0, P => Comp.pure P
  | fuel + 1, P =>
      if h : (CanonicalST.lowVertices D P).Nonempty then
        (rowDecode D h.choose (P.C.erase h.choose)).bind fun nb =>
          peelLoop D fuel (CanonicalST.peelStep P h.choose nb)
      else Comp.pure P

/-- The row of a low current vertex among the other current vertices is its whole current row,
and the decoder recovers it. -/
theorem rowDecode_peel {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G) {D : ℕ}
    {P : CanonicalST.PeelState V} (hP : CanonicalST.PeelInvariant G D P) {v : V}
    (hv : v ∈ P.C) (hlow : P.coreDegrees v < D) :
    (rowDecode D v (P.C.erase v)).eval G.cut = AllPairs.rowSupport G v P.C := by
  have hnot : v ∉ AllPairs.rowSupport G v P.C := by
    intro h
    have hp := (mem_filter.mp h).2
    simp only [G.diag, lt_self_iff_false] at hp
  have hrow : AllPairs.rowSupport G v (P.C.erase v) = AllPairs.rowSupport G v P.C := by
    rw [AllPairs.rowSupport_erase, erase_eq_of_notMem hnot]
  have hcard : (AllPairs.rowSupport G v P.C).card ≤ D := by
    have h := hlow
    rw [hP.degrees_eq, ← CanonicalST.rowSupport_card_induce_degree G hG P.C hv] at h
    exact_mod_cast h.le
  rw [rowDecode_eval hG (fun h => (mem_erase.mp h).1 rfl) (by rw [hrow]; exact hcard), hrow]

/-- **Correctness of peeling.** On an honest unit graph the loop keeps the peeling invariant
(exact outside edges, exact cached induced degrees, fewer than `D` learned incidences per deleted
vertex) and stops with every current vertex of induced degree at least `D`. -/
theorem peelLoop_correct (G : WeightedGraph V) (hG : AllPairsAudit.Unweighted G) (D : ℕ) :
    ∀ (fuel : ℕ) (P : CanonicalST.PeelState V), CanonicalST.PeelInvariant G D P →
      P.C.card ≤ fuel →
      CanonicalST.PeelInvariant G D ((peelLoop D fuel P).eval G.cut) ∧
        ∀ v ∈ ((peelLoop D fuel P).eval G.cut).C,
          (D : ℝ) ≤ (G.induce ((peelLoop D fuel P).eval G.cut).C).degree v := by
  intro fuel
  induction fuel with
  | zero =>
      intro P hP hfuel
      have hc : P.C = ∅ := card_eq_zero.mp (by omega)
      simp only [peelLoop, Comp.eval_pure]
      refine ⟨hP, ?_⟩
      simp [hc]
  | succ fuel ih =>
      intro P hP hfuel
      by_cases hlo : (CanonicalST.lowVertices D P).Nonempty
      · obtain ⟨hv, hl⟩ := mem_filter.mp hlo.choose_spec
        simp only [peelLoop, dite_eq_left hlo, Comp.eval_bind]
        rw [rowDecode_peel hG hP hv hl]
        apply ih _ (CanonicalST.peelStep_invariant G hG hP hv hl)
        change (P.C.erase hlo.choose).card ≤ fuel
        rw [card_erase_of_mem hv]
        omega
      · simp only [peelLoop, dite_eq_right hlo, Comp.eval_pure]
        exact ⟨hP, CanonicalST.no_low_min_degree hP hlo⟩

/-- On every answer function peeling only deletes vertices. -/
theorem peelLoop_C_subset (o : Finset V → ℝ) (D : ℕ) :
    ∀ (fuel : ℕ) (P : CanonicalST.PeelState V), ((peelLoop D fuel P).eval o).C ⊆ P.C := by
  intro fuel
  induction fuel with
  | zero => intro P; simp [peelLoop]
  | succ fuel ih =>
      intro P
      by_cases hlo : (CanonicalST.lowVertices D P).Nonempty
      · simp only [peelLoop, dite_eq_left hlo, Comp.eval_bind]
        exact (ih _).trans (erase_subset _ _)
      · simp [peelLoop, dite_eq_right hlo]

/-- **Exact cost of peeling, on every answer function**: each deleted vertex costs one row,
`3 |F|` queries, so the cost plus `3 |F|` times the final number of current vertices equals
`3 |F|` times the initial number. -/
theorem peelLoop_cost_add (o : Finset V → ℝ) (D : ℕ) :
    ∀ (fuel : ℕ) (P : CanonicalST.PeelState V),
      (peelLoop D fuel P).cost o + 3 * (rowFamily V D).card * ((peelLoop D fuel P).eval o).C.card =
        3 * (rowFamily V D).card * P.C.card := by
  intro fuel
  induction fuel with
  | zero => intro P; simp [peelLoop]
  | succ fuel ih =>
      intro P
      by_cases hlo : (CanonicalST.lowVertices D P).Nonempty
      · have hv : hlo.choose ∈ P.C := (mem_filter.mp hlo.choose_spec).1
        simp only [peelLoop, dite_eq_left hlo, Comp.eval_bind, Comp.cost_bind, rowDecode_cost]
        have h := ih (CanonicalST.peelStep P hlo.choose
          ((rowDecode D hlo.choose (P.C.erase hlo.choose)).eval o))
        have hc : (CanonicalST.peelStep P hlo.choose
            ((rowDecode D hlo.choose (P.C.erase hlo.choose)).eval o)).C.card + 1 = P.C.card := by
          change (P.C.erase hlo.choose).card + 1 = P.C.card
          exact card_erase_add_one hv
        rw [← hc, Nat.mul_succ]
        omega
      · simp [peelLoop, dite_eq_right hlo]

/-! ## Seeds: shortest prefixes with `D` neighbours -/

/-- The neighbours of `v` among the first `j` vertices of the public order of `C`
(`Split.left j C`), other than `v` itself. -/
def prefixRow (G : WeightedGraph V) (C : Finset V) (v : V) (j : ℕ) : Finset V :=
  AllPairs.rowSupport G v ((Split.left j C).erase v)

/-- The monotone test of the binary search: does the prefix of length `j` contain at least `D`
neighbours of `v`? One rectangle `e({v}, prefix ∖ {v})`. -/
def prefixTest (D : ℕ) (C : Finset V) (v : V) (j : ℕ) : Comp (Finset V) ℝ Bool :=
  (rectQ {v} ((Split.left j C).erase v)).map fun a => decide (D ≤ a)

/-- **Seed row of a core vertex** (det-sparsifier.tex, Section 8, candidate shores):
binary-search the prefix lengths `0, …, |C|` for the shortest prefix of the ordered core
containing `D` neighbours of `v`, then recover these neighbours by Lemma 18(ii) (`rowDecode`).
If the search fails (only on a malformed reply), no seed is taken. -/
def seedRow (D : ℕ) (C : Finset V) (v : V) : Comp (Finset V) ℝ (Finset V) :=
  (findFirst (prefixTest D C v) (List.range (C.card + 1))).bind fun r =>
    match r with
    | none => Comp.pure ∅
    | some j => rowDecode D v ((Split.left j C).erase v)

/-- The seed incidences `(v, u)` of all core vertices. -/
def seedEdges (D : ℕ) (C : Finset V) : Comp (Finset V) ℝ (Finset (V × V)) :=
  (Comp.tabulate (seedRow D C) C.toList).map fun rows =>
    C.biUnion fun v => ((rows v).getD ∅).image (Prod.mk v)

omit [Fintype V] in
theorem inter_adj_eq_rowSupport [Fintype V] (G : WeightedGraph V) (v : V) (T : Finset V) :
    T ∩ adj G v = AllPairs.rowSupport G v T := by
  ext u
  simp [mem_adj, AllPairs.rowSupport]

theorem prefixTest_eval {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G) (D : ℕ)
    (C : Finset V) (v : V) (j : ℕ) :
    (prefixTest D C v j).eval G.cut = decide (D ≤ (prefixRow G C v j).card) := by
  simp only [prefixTest, Comp.eval_map]
  rw [rectQ_eval hG
      (disjoint_singleton_left.mpr fun h => (mem_erase.mp h).1 rfl),
    crossNat_singleton, inter_adj_eq_rowSupport]
  rfl

@[simp] theorem prefixTest_cost (o : Finset V → ℝ) (D : ℕ) (C : Finset V) (v : V) (j : ℕ) :
    (prefixTest D C v j).cost o = 3 := by
  simp [prefixTest]

omit [Fintype V] in
theorem left_mono (C : Finset V) {i j : ℕ} (h : i ≤ j) : Split.left i C ⊆ Split.left j C := by
  intro u hu
  exact List.mem_toFinset.mpr (List.take_subset_take_left _ h (List.mem_toFinset.mp hu))

omit [Fintype V] in
theorem left_zero (C : Finset V) : Split.left 0 C = ∅ := by
  simp [Split.left]

omit [Fintype V] in
theorem left_card (C : Finset V) : Split.left C.card C = C := by
  apply eq_of_subset_of_card_le (Split.left_subset _ _)
  rw [Split.card_left, min_self]

theorem prefixRow_mono (G : WeightedGraph V) (C : Finset V) (v : V) {i j : ℕ} (h : i ≤ j) :
    prefixRow G C v i ⊆ prefixRow G C v j :=
  filter_subset_filter _ (erase_subset_erase _ (left_mono C h))

theorem prefixRow_zero (G : WeightedGraph V) (C : Finset V) (v : V) :
    prefixRow G C v 0 = ∅ := by
  simp [prefixRow, left_zero, AllPairs.rowSupport]

theorem not_mem_rowSupport_self (G : WeightedGraph V) (v : V) (T : Finset V) :
    v ∉ AllPairs.rowSupport G v T := by
  intro h
  have hp := (mem_filter.mp h).2
  simp only [G.diag, lt_self_iff_false] at hp

theorem prefixRow_card (G : WeightedGraph V) (C : Finset V) (v : V) :
    prefixRow G C v C.card = AllPairs.rowSupport G v C := by
  rw [prefixRow, left_card, AllPairs.rowSupport_erase,
    erase_eq_of_notMem (not_mem_rowSupport_self G v C)]

/-- One more prefix vertex adds at most one neighbour. -/
theorem prefixRow_card_succ_le (G : WeightedGraph V) (C : Finset V) (v : V) (j : ℕ) :
    (prefixRow G C v (j + 1)).card ≤ (prefixRow G C v j).card + 1 := by
  have hsub : Split.left j C ⊆ Split.left (j + 1) C := left_mono C (Nat.le_succ j)
  have hcard : (Split.left (j + 1) C \ Split.left j C).card ≤ 1 := by
    rw [card_sdiff_of_subset hsub, Split.card_left, Split.card_left]
    omega
  have hcover : prefixRow G C v (j + 1) ⊆
      prefixRow G C v j ∪ (Split.left (j + 1) C \ Split.left j C) := by
    intro u hu
    obtain ⟨hu, hp⟩ := mem_filter.mp hu
    obtain ⟨hne, hu⟩ := mem_erase.mp hu
    by_cases hj : u ∈ Split.left j C
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hj⟩, hp⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hu, hj⟩)
  calc (prefixRow G C v (j + 1)).card
      ≤ (prefixRow G C v j ∪ (Split.left (j + 1) C \ Split.left j C)).card := card_le_card hcover
    _ ≤ (prefixRow G C v j).card + (Split.left (j + 1) C \ Split.left j C).card :=
        card_union_le _ _
    _ ≤ (prefixRow G C v j).card + 1 := by omega

/-- In `range m` split as `L₁ ++ y :: L₂`, every smaller element lies in `L₁`. -/
theorem mem_left_of_lt_of_range_eq {m y z : ℕ} {L₁ L₂ : List ℕ}
    (hL : List.range m = L₁ ++ y :: L₂) (hz : z < y) (hy : y < m) : z ∈ L₁ := by
  have hzL : z ∈ L₁ ++ y :: L₂ := by
    rw [← hL]
    exact List.mem_range.mpr (by omega)
  have hpw : List.Pairwise (fun a b => a < b) (L₁ ++ y :: L₂) := by
    rw [← hL]
    exact List.pairwise_lt_range
  rcases List.mem_append.mp hzL with h | h
  · exact h
  · rcases List.mem_cons.mp h with h | h
    · omega
    · have := List.rel_of_pairwise_cons (List.pairwise_append.mp hpw).2.1 h
      omega

/-- **Correctness of a seed row.** On an honest unit graph, for a core vertex `v` with at least
`D ≥ 1` neighbours in `C`, the binary search finds the shortest prefix with `D` neighbours and
the decoder returns exactly these `D` neighbours of `v` in `C`. -/
theorem seedRow_eval {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G) {D : ℕ}
    (hD : 1 ≤ D) {C : Finset V} {v : V} (hdeg : D ≤ (AllPairs.rowSupport G v C).card) :
    (seedRow D C v).eval G.cut ⊆ AllPairs.rowSupport G v C ∧
      ((seedRow D C v).eval G.cut).card = D := by
  set p : ℕ → Prop := fun j => D ≤ (prefixRow G C v j).card with hp_def
  have hspec := findFirst_spec G.cut (prefixTest D C v) p 3 (C.card + 1)
    (List.range (C.card + 1)) (by simp)
    (fun j _ => ⟨prefixTest_eval hG D C v j, (prefixTest_cost G.cut D C v j).le⟩)
    (List.pairwise_lt_range.imp fun {i j} hij hi =>
      hi.trans (card_le_card (prefixRow_mono G C v hij.le)))
  have hlast : p C.card := by
    change D ≤ (prefixRow G C v C.card).card
    rw [prefixRow_card]
    exact hdeg
  obtain ⟨L₁, y, L₂, hL, hpy, hL₁, hfind⟩ :=
    hspec.2.1 C.card (List.mem_range.mpr (Nat.lt_succ_self _)) hlast
  have hyrange : y < C.card + 1 := by
    have : y ∈ List.range (C.card + 1) := by rw [hL]; simp
    exact List.mem_range.mp this
  have hy0 : y ≠ 0 := by
    rintro rfl
    change D ≤ (prefixRow G C v 0).card at hpy
    rw [prefixRow_zero, card_empty] at hpy
    omega
  have hprev : ¬ p (y - 1) := hL₁ (y - 1) (mem_left_of_lt_of_range_eq hL (by omega) hyrange)
  have hcard : (prefixRow G C v y).card = D := by
    have h1 := prefixRow_card_succ_le G C v (y - 1)
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hy0)] at h1
    change ¬ D ≤ (prefixRow G C v (y - 1)).card at hprev
    change D ≤ (prefixRow G C v y).card at hpy
    omega
  have hdec : (rowDecode D v ((Split.left y C).erase v)).eval G.cut = prefixRow G C v y :=
    rowDecode_eval hG (fun h => (mem_erase.mp h).1 rfl) hcard.le
  have heval : (seedRow D C v).eval G.cut = prefixRow G C v y := by
    simp only [seedRow, Comp.eval_bind, hfind]
    exact hdec
  rw [heval]
  refine ⟨?_, hcard⟩
  calc prefixRow G C v y ⊆ prefixRow G C v C.card := prefixRow_mono G C v (by omega)
    _ = AllPairs.rowSupport G v C := prefixRow_card G C v

/-- On every answer function a seed row is a set of other core vertices. -/
theorem seedRow_subset (o : Finset V → ℝ) (D : ℕ) (C : Finset V) (v : V) :
    (seedRow D C v).eval o ⊆ C.erase v := by
  simp only [seedRow, Comp.eval_bind]
  split
  · simp
  · exact (rowDecode_subset o D v _).trans (erase_subset_erase _ (Split.left_subset _ _))

/-- On every answer function a seed row has at most `D` vertices. -/
theorem seedRow_card_le (o : Finset V → ℝ) (D : ℕ) (C : Finset V) (v : V) :
    ((seedRow D C v).eval o).card ≤ D := by
  simp only [seedRow, Comp.eval_bind]
  split
  · simp
  · exact rowDecode_card_le o D v _

/-- **Cost of a seed row, on every answer function**: the binary search over `|C| + 1` prefix
lengths costs at most `3 (⌊log₂ (|C| + 1)⌋ + 1)` queries, and the decoding `3 |F|`. -/
theorem seedRow_cost_le (o : Finset V → ℝ) (D : ℕ) (C : Finset V) (v : V) :
    (seedRow D C v).cost o ≤ 3 * (Nat.log 2 (C.card + 1) + 1) + 3 * (rowFamily V D).card := by
  have hsearch := findFirst_cost o (prefixTest D C v) 3 (C.card + 1)
    (List.range (C.card + 1)) (by simp) (fun j _ => (prefixTest_cost o D C v j).le)
  rw [List.length_range] at hsearch
  simp only [seedRow, Comp.cost_bind]
  have hrest : (match (findFirst (prefixTest D C v) (List.range (C.card + 1))).eval o with
      | none => (Comp.pure ∅ : Comp (Finset V) ℝ (Finset V))
      | some j => rowDecode D v ((Split.left j C).erase v)).cost o ≤
        3 * (rowFamily V D).card := by
    split
    · simp
    · exact (rowDecode_cost o D v _).le
  omega

theorem seedEdges_eval (o : Finset V → ℝ) (D : ℕ) (C : Finset V) :
    (seedEdges D C).eval o = C.biUnion fun v => ((seedRow D C v).eval o).image (Prod.mk v) := by
  simp only [seedEdges, Comp.eval_map]
  apply biUnion_congr rfl
  intro v hv
  rw [Comp.eval_tabulate, ite_eq_left (mem_toList.mpr hv), Option.getD_some]

theorem mem_seedEdges (o : Finset V → ℝ) (D : ℕ) (C : Finset V) (u w : V) :
    (u, w) ∈ (seedEdges D C).eval o ↔ u ∈ C ∧ w ∈ (seedRow D C u).eval o := by
  rw [seedEdges_eval]
  constructor
  · intro h
    obtain ⟨a, ha, h⟩ := mem_biUnion.mp h
    obtain ⟨b, hb, he⟩ := mem_image.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨ha, hb⟩
  · rintro ⟨hu, hw⟩
    exact mem_biUnion.mpr ⟨u, hu, mem_image.mpr ⟨w, hw, rfl⟩⟩

/-- On every answer function there are at most `D` seed incidences per core vertex. -/
theorem seedEdges_card_le (o : Finset V → ℝ) (D : ℕ) (C : Finset V) :
    ((seedEdges D C).eval o).card ≤ C.card * D := by
  rw [seedEdges_eval]
  calc _ ≤ ∑ v ∈ C, (((seedRow D C v).eval o).image (Prod.mk v)).card := card_biUnion_le
    _ ≤ ∑ _v ∈ C, D := sum_le_sum fun v _ => card_image_le.trans (seedRow_card_le o D C v)
    _ = C.card * D := by rw [sum_const, smul_eq_mul]

/-- **Cost of all seed rows, on every answer function.** -/
theorem seedEdges_cost_le (o : Finset V → ℝ) (D : ℕ) (C : Finset V) :
    (seedEdges D C).cost o ≤
      C.card * (3 * (Nat.log 2 (C.card + 1) + 1) + 3 * (rowFamily V D).card) := by
  simp only [seedEdges, Comp.cost_map]
  have h := Comp.cost_tabulate_le o (seedRow D C) C.toList fun v _ => seedRow_cost_le o D C v
  rw [length_toList] at h
  rw [Nat.mul_comm]
  exact h

/-! ## The preprocessing program -/

/-- **The candidate-shore preprocessing** (det-sparsifier.tex, Section 8,
`\subsection{Candidate shores}`): query every degree once, peel with fuel `n`, then take the
seed rows of the surviving core. The output is assembled as in the library's canonical-terminal
development: core `C`, the learned outside graph `K`, the seed graph `J₀` and the cached core
degrees. Only answers and the public parameter `D` select continuations. -/
def prepProgram (D : ℕ) : Comp (Finset V) ℝ (CanonicalST.CoreData V) :=
  (Comp.tabulate (fun v : V => degreeQ v) univ.toList).bind fun degs =>
    (peelLoop D (Fintype.card V)
        (CanonicalST.initialPeel fun v => (((degs v).getD 0 : ℕ) : ℝ))).bind fun P =>
      (seedEdges D P.C).map (CanonicalST.assembleCore P)

/-- The validated degrees read on an honest unit graph are the degrees. -/
theorem degrees_eval {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G) :
    (fun v => ((((Comp.tabulate (fun v : V => degreeQ v)
        univ.toList).eval G.cut v).getD 0 : ℕ) : ℝ)) = G.degree := by
  funext v
  rw [Comp.eval_tabulate, ite_eq_left (mem_toList.mpr (mem_univ v)), Option.getD_some]
  exact degreeQ_eval hG v

/-- The seed rows of a fully peeled honest state give the core specification. -/
theorem seed_spec {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G) {D : ℕ} (hD : 1 ≤ D)
    (hn : 1 ≤ Fintype.card V) {P : CanonicalST.PeelState V}
    (hP : CanonicalST.PeelInvariant G D P)
    (hdegree : ∀ v ∈ P.C, (D : ℝ) ≤ (G.induce P.C).degree v) :
    CanonicalST.CoreSpec G D (CanonicalST.assembleCore P ((seedEdges D P.C).eval G.cut)) := by
  set E := (seedEdges D P.C).eval G.cut with hE
  have hrow : ∀ v ∈ P.C, (seedRow D P.C v).eval G.cut ⊆ AllPairs.rowSupport G v P.C ∧
      ((seedRow D P.C v).eval G.cut).card = D := by
    intro v hv
    apply seedRow_eval hG hD
    have h := hdegree v hv
    rw [← CanonicalST.rowSupport_card_induce_degree G hG P.C hv] at h
    exact_mod_cast h
  have hsound : ∀ u w, (u, w) ∈ E → u ∈ P.C ∧ w ∈ P.C ∧ 0 < G.w u w := by
    intro u w he
    obtain ⟨hu, hw⟩ := (mem_seedEdges G.cut D P.C u w).mp he
    have hw' := (hrow u hu).1 hw
    exact ⟨hu, (mem_filter.mp hw').1, (mem_filter.mp hw').2⟩
  constructor
  · exact hP.outside_exact
  · exact CanonicalST.decodeRecovered_le G hG E fun u w he => (hsound u w he).2.2
  · intro u v hout
    have hf : (u, v) ∉ E := fun he => by
      obtain ⟨hu, hv, -⟩ := hsound u v he
      rcases hout with h | h
      · exact h hu
      · exact h hv
    have hr : (v, u) ∉ E := fun he => by
      obtain ⟨hv, hu, -⟩ := hsound v u he
      rcases hout with h | h
      · exact h hu
      · exact h hv
    change (AllPairs.decodeRecovered E).w u v = 0
    simp [AllPairs.decodeRecovered, hf, hr]
  · exact hP.degrees_eq
  · intro v hv
    have hno : v ∉ (seedRow D P.C v).eval G.cut := fun h =>
      not_mem_rowSupport_self G v P.C ((hrow v hv).1 h)
    have hd := CanonicalST.decodeRecovered_degree_lower E v ((seedRow D P.C v).eval G.cut) hno
      fun w hw => (mem_seedEdges G.cut D P.C v w).mpr ⟨hv, hw⟩
    rw [(hrow v hv).2] at hd
    exact hd
  · have he : P.edges.card < Fintype.card V * D := by
      calc P.edges.card ≤ (Fintype.card V - P.C.card) * (D - 1) := hP.edge_count
        _ ≤ Fintype.card V * (D - 1) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        _ < Fintype.card V * D := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have heR : (P.edges.card : ℝ) < (Fintype.card V : ℝ) * D := by exact_mod_cast he
    exact (CanonicalST.decodeRecovered_mass_le P.edges).trans_lt heR
  · have hc : (E.card : ℝ) ≤ (P.C.card : ℝ) * D := by
      exact_mod_cast seedEdges_card_le G.cut D P.C
    exact (CanonicalST.decodeRecovered_mass_le E).trans hc

/-- **Correctness of the preprocessing** (det-sparsifier.tex, Section 8, candidate shores): on
every simple graph the output satisfies the library's core specification
`CanonicalST.CoreSpec G D`: the core `C`; the graph `K` of exactly the edges with an endpoint
outside `C`; a seed graph `J₀ ⊆ G[C]` of minimum degree at least `D` on `C`; the exact cached
induced degrees; `|K| < n D` and `|J₀| ≤ |C| D` edges. -/
theorem prep_spec {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G) {D : ℕ} (hD : 1 ≤ D)
    (hn : 1 ≤ Fintype.card V) : CanonicalST.CoreSpec G D ((prepProgram D).eval G.cut) := by
  obtain ⟨hP, hdeg⟩ := peelLoop_correct G hG D (Fintype.card V)
    (CanonicalST.initialPeel G.degree) (CanonicalST.initialPeel_invariant G D)
    (by simp [CanonicalST.initialPeel])
  simp only [prepProgram, Comp.eval_bind, Comp.eval_map, degrees_eval hG]
  exact seed_spec hG hD hn hP hdeg

/-- The uniform query bound of the preprocessing: `n` degrees, one row of `3 |F|` queries per
peeled vertex, and at most `3 (⌊log₂ (n + 1)⌋ + 1) + 3 |F|` queries per core vertex. -/
def prepBound (V : Type) [Fintype V] [DecidableEq V] (D : ℕ) : ℕ :=
  Fintype.card V + 3 * Fintype.card V * (rowFamily V D).card +
    3 * Fintype.card V * (Nat.log 2 (Fintype.card V + 1) + 1)

/-- **Cost of the preprocessing, on every answer function.** -/
theorem prepProgram_cost_le (o : Finset V → ℝ) (D : ℕ) :
    (prepProgram D).cost o ≤ prepBound V D := by
  set n := Fintype.card V
  set F := (rowFamily V D).card
  set degs := (Comp.tabulate (fun v : V => degreeQ v) univ.toList).eval o
  set P0 := CanonicalST.initialPeel (V := V) fun v => (((degs v).getD 0 : ℕ) : ℝ)
  set P := (peelLoop D n P0).eval o
  have hdeg :
      (Comp.tabulate (fun v : V => degreeQ v) univ.toList).cost o = n := by
    simp [Comp.cost_tabulate, n]
  have hpeel := peelLoop_cost_add o D n P0
  have hP0 : P0.C.card = n := by simp [P0, CanonicalST.initialPeel, n]
  have hseed := seedEdges_cost_le o D P.C
  have hCn : P.C.card ≤ n := card_le_univ _
  have hlog : Nat.log 2 (P.C.card + 1) ≤ Nat.log 2 (n + 1) := Nat.log_mono_right (by omega)
  simp only [prepProgram, Comp.cost_bind, Comp.cost_map, hdeg]
  change n + ((peelLoop D n P0).cost o + (seedEdges D P.C).cost o) ≤ prepBound V D
  rw [hP0] at hpeel
  have h1 : P.C.card * (3 * (Nat.log 2 (P.C.card + 1) + 1) + 3 * F) ≤
      n * (3 * (Nat.log 2 (n + 1) + 1)) + P.C.card * (3 * F) := by
    rw [Nat.mul_add]
    have : P.C.card * (3 * (Nat.log 2 (P.C.card + 1) + 1)) ≤ n * (3 * (Nat.log 2 (n + 1) + 1)) :=
      Nat.mul_le_mul hCn (by omega)
    omega
  have h2 : (peelLoop D n P0).cost o + P.C.card * (3 * F) = 3 * F * n := by
    rw [← hpeel]; ring
  unfold prepBound
  change n + ((peelLoop D n P0).cost o + (seedEdges D P.C).cost o) ≤
    n + 3 * n * F + 3 * n * (Nat.log 2 (n + 1) + 1)
  nlinarith

/-- **Cost with Lemma 18(ii)'s count**: if `n ≤ D⁴` (that is, `D ≥ n^{1/4}`), the family has at
most `4096 D` tests, so the preprocessing asks at most
`n + 12288 n D + 3 n (⌊log₂ (n + 1)⌋ + 1)` queries on every answer function. -/
theorem prepProgram_cost_le_of_pow4 (o : Finset V → ℝ) {D : ℕ} (hD : Fintype.card V ≤ D ^ 4) :
    (prepProgram D).cost o ≤ Fintype.card V + 12288 * Fintype.card V * D +
      3 * Fintype.card V * (Nat.log 2 (Fintype.card V + 1) + 1) := by
  have h := prepProgram_cost_le o D
  have hF : (rowFamily V D).card ≤ 4096 * D := Recovery.sparseCountFamily_card_le hD
  unfold prepBound at h
  have : 3 * Fintype.card V * (rowFamily V D).card ≤ 12288 * Fintype.card V * D := by
    calc 3 * Fintype.card V * (rowFamily V D).card ≤ 3 * Fintype.card V * (4096 * D) :=
          Nat.mul_le_mul_left _ hF
      _ = 12288 * Fintype.card V * D := by ring
  omega

/-! ## The paper's parameter `D = ⌈√n L⌉` -/

/-- **The degree parameter of Section 8**: `D = ⌈√n L⌉` with `L = ⌈log₂ (2n)⌉`
(`Nat.clog 2 (2 * n)`, the library's `logLen n`). -/
def stDegree (n : ℕ) : ℕ := ⌈Real.sqrt n * (Nat.clog 2 (2 * n) : ℝ)⌉₊

theorem one_le_logLen {n : ℕ} (hn : 1 ≤ n) : 1 ≤ Nat.clog 2 (2 * n) :=
  Nat.clog_pos (by norm_num) (by omega)

theorem logLen_le_stDegree {n : ℕ} (hn : 1 ≤ n) : Nat.clog 2 (2 * n) ≤ stDegree n := by
  have hs : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hL : (0 : ℝ) ≤ (Nat.clog 2 (2 * n) : ℝ) := Nat.cast_nonneg _
  have h : ((Nat.clog 2 (2 * n) : ℕ) : ℝ) ≤ Real.sqrt n * (Nat.clog 2 (2 * n) : ℝ) := by
    nlinarith
  exact_mod_cast h.trans (Nat.le_ceil _)

theorem one_le_stDegree {n : ℕ} (hn : 1 ≤ n) : 1 ≤ stDegree n :=
  (one_le_logLen hn).trans (logLen_le_stDegree hn)

theorem two_le_stDegree {n : ℕ} (hn : 2 ≤ n) : 2 ≤ stDegree n := by
  have h4 : 2 ≤ Nat.clog 2 (2 * n) := by
    calc 2 = Nat.clog 2 4 := by decide
      _ ≤ Nat.clog 2 (2 * n) := Nat.clog_mono_right 2 (by omega)
  exact h4.trans (logLen_le_stDegree (by omega))

theorem sqrt_le_stDegree {n : ℕ} (hn : 1 ≤ n) : Real.sqrt n ≤ stDegree n := by
  have hL : (1 : ℝ) ≤ (Nat.clog 2 (2 * n) : ℝ) := by exact_mod_cast one_le_logLen hn
  have hs : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have h : Real.sqrt n ≤ Real.sqrt n * (Nat.clog 2 (2 * n) : ℝ) := by nlinarith
  exact h.trans (Nat.le_ceil _)

/-- `D ≥ n^{1/4}` in the form `n ≤ D⁴`, the hypothesis of Lemma 18(ii). -/
theorem card_le_stDegree_pow4 (n : ℕ) : n ≤ stDegree n ^ 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  have h := sqrt_le_stDegree hn
  have h2 : (n : ℝ) ≤ (stDegree n : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rwa [Real.sq_sqrt (Nat.cast_nonneg _)] at this
  have h2' : n ≤ stDegree n ^ 2 := by exact_mod_cast h2
  calc n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
    _ ≤ (stDegree n ^ 2) ^ 2 := Nat.pow_le_pow_left h2' 2
    _ = stDegree n ^ 4 := by ring

/-- The binary searches are absorbed by `D`: `⌊log₂ (n + 1)⌋ + 1 ≤ L + 1 ≤ 2D`. -/
theorem log_succ_add_one_le_stDegree {n : ℕ} (hn : 1 ≤ n) :
    Nat.log 2 (n + 1) + 1 ≤ 2 * stDegree n := by
  have h1 : Nat.log 2 (n + 1) ≤ Nat.clog 2 (2 * n) :=
    (Nat.log_le_clog 2 (n + 1)).trans (Nat.clog_mono_right 2 (by omega))
  have h2 := logLen_le_stDegree hn
  have h3 := one_le_logLen hn
  omega

/-- `D ≤ √n L + 1`. -/
theorem stDegree_le (n : ℕ) :
    (stDegree n : ℝ) ≤ Real.sqrt n * (Nat.clog 2 (2 * n) : ℝ) + 1 :=
  (Nat.ceil_lt_add_one (by positivity)).le

/-- `n D ≤ 2 n^{3/2} L` for `n ≥ 1`. -/
theorem card_mul_stDegree_le {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * stDegree n ≤ 2 * (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.clog 2 (2 * n) : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : (1 : ℝ) ≤ (Nat.clog 2 (2 * n) : ℝ) := by exact_mod_cast one_le_logLen hn
  have hs : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hpow : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt n := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn0, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [hpow]
  have hD := stDegree_le n
  have h1 : Real.sqrt n * (Nat.clog 2 (2 * n) : ℝ) + 1 ≤
      2 * (Real.sqrt n * (Nat.clog 2 (2 * n) : ℝ)) := by nlinarith
  calc (n : ℝ) * stDegree n ≤ (n : ℝ) * (2 * (Real.sqrt n * (Nat.clog 2 (2 * n) : ℝ))) :=
        mul_le_mul_of_nonneg_left (hD.trans h1) hn0.le
    _ = 2 * ((n : ℝ) * Real.sqrt n) * (Nat.clog 2 (2 * n) : ℝ) := by ring

/-- `(n / D) L ≤ √n` for `n ≥ 1`: the candidate count exponent `O((n/D) L)` of the phases is
`O(√n)`. -/
theorem card_div_stDegree_mul_le {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / stDegree n * (Nat.clog 2 (2 * n) : ℝ) ≤ Real.sqrt n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : (0 : ℝ) < (Nat.clog 2 (2 * n) : ℝ) := by exact_mod_cast one_le_logLen hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  have hD : Real.sqrt n * (Nat.clog 2 (2 * n) : ℝ) ≤ stDegree n := Nat.le_ceil _
  have hDpos : (0 : ℝ) < stDegree n := lt_of_lt_of_le (by positivity) hD
  rw [div_mul_eq_mul_div, div_le_iff₀ hDpos]
  have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn0.le
  calc (n : ℝ) * (Nat.clog 2 (2 * n) : ℝ)
      = Real.sqrt n * (Real.sqrt n * (Nat.clog 2 (2 * n) : ℝ)) := by rw [← mul_assoc, hsq]
    _ ≤ Real.sqrt n * stDegree n := mul_le_mul_of_nonneg_left hD hs.le

/-- `n² L² / D ≤ n^{3/2} L` for `n ≥ 1`. -/
theorem sq_div_stDegree_le {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ 2 * (Nat.clog 2 (2 * n) : ℝ) ^ 2 / stDegree n ≤
      (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.clog 2 (2 * n) : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : (0 : ℝ) ≤ (Nat.clog 2 (2 * n) : ℝ) := Nat.cast_nonneg _
  have hpow : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt n := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn0, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have h := card_div_stDegree_mul_le hn
  have he : (n : ℝ) ^ 2 * (Nat.clog 2 (2 * n) : ℝ) ^ 2 / stDegree n =
      ((n : ℝ) * (Nat.clog 2 (2 * n) : ℝ)) * ((n : ℝ) / stDegree n * (Nat.clog 2 (2 * n) : ℝ)) := by
    ring
  rw [he, hpow]
  calc ((n : ℝ) * (Nat.clog 2 (2 * n) : ℝ)) * ((n : ℝ) / stDegree n * (Nat.clog 2 (2 * n) : ℝ))
      ≤ ((n : ℝ) * (Nat.clog 2 (2 * n) : ℝ)) * Real.sqrt n :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = (n : ℝ) * Real.sqrt n * (Nat.clog 2 (2 * n) : ℝ) := by ring

/-- The constant of the preprocessing cost. -/
def prepConst : ℕ := 12295

/-- **Cost of the preprocessing at `D = ⌈√n L⌉`, on every answer function**: at most
`12295 n D` queries. -/
theorem prep_cost_stDegree (o : Finset V → ℝ) (hn : 1 ≤ Fintype.card V) :
    (prepProgram (stDegree (Fintype.card V))).cost o ≤
      prepConst * Fintype.card V * stDegree (Fintype.card V) := by
  set n := Fintype.card V
  set D := stDegree n
  have h := prepProgram_cost_le_of_pow4 o (card_le_stDegree_pow4 n)
  have hlog := log_succ_add_one_le_stDegree hn
  have hD := one_le_stDegree hn
  have h1 : 3 * n * (Nat.log 2 (n + 1) + 1) ≤ 6 * n * D := by
    calc 3 * n * (Nat.log 2 (n + 1) + 1) ≤ 3 * n * (2 * D) := Nat.mul_le_mul_left _ hlog
      _ = 6 * n * D := by ring
  have h2 : n ≤ n * D := Nat.le_mul_of_pos_right n hD
  unfold prepConst
  nlinarith

/-- **Cost at `D = ⌈√n L⌉` in real form**: at most `24590 n^{3/2} L` queries. -/
theorem prep_cost_stDegree_real (o : Finset V → ℝ) (hn : 1 ≤ Fintype.card V) :
    ((prepProgram (stDegree (Fintype.card V))).cost o : ℝ) ≤
      2 * prepConst * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) *
        (Nat.clog 2 (2 * Fintype.card V) : ℝ) := by
  have h := prep_cost_stDegree o hn
  have hR : ((prepProgram (stDegree (Fintype.card V))).cost o : ℝ) ≤
      (prepConst : ℝ) * ((Fintype.card V : ℝ) * stDegree (Fintype.card V)) := by
    rw [← mul_assoc]; exact_mod_cast h
  have hm := card_mul_stDegree_le hn
  have hc : (0 : ℝ) ≤ prepConst := Nat.cast_nonneg _
  calc ((prepProgram (stDegree (Fintype.card V))).cost o : ℝ)
      ≤ (prepConst : ℝ) * ((Fintype.card V : ℝ) * stDegree (Fintype.card V)) := hR
    _ ≤ (prepConst : ℝ) * (2 * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) *
          (Nat.clog 2 (2 * Fintype.card V) : ℝ)) := mul_le_mul_of_nonneg_left hm hc
    _ = _ := by ring

/-! ## Corollaries: the bounded branch, terminals, and the candidate family -/

/-- **Exact reconstruction in the bounded branch.** If `n ≤ D` (in particular in the paper's
bounded case `D > n`), every vertex has degree below `D`, so the same program peels every
vertex: the core is empty and the learned graph `K` is the whole input. -/
theorem prep_exact_of_card_le {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G) {D : ℕ}
    (hD : 1 ≤ D) (hn : 1 ≤ Fintype.card V) (hnD : Fintype.card V ≤ D) :
    ((prepProgram D).eval G.cut).C = ∅ ∧ ((prepProgram D).eval G.cut).K = G := by
  have hA := prep_spec hG hD hn
  have hC : ((prepProgram D).eval G.cut).C = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    have hmin := hA.min_degree v hv
    obtain ⟨hdeg, hcard⟩ := degree_eq_card_adj
      ((prepProgram D).eval G.cut).J_unit v
    rw [hdeg] at hmin
    have h : D ≤ (adj ((prepProgram D).eval G.cut).J v).card := by
      exact_mod_cast hmin
    omega
  exact ⟨hC, hA.empty_core_learns_all hC⟩

/-- **An empty core leaves the whole graph explicit** (det-sparsifier.tex, Section 8: "If `C` is
empty the whole graph is explicit"). -/
theorem prep_empty_core {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G) {D : ℕ}
    (hD : 1 ≤ D) (hn : 1 ≤ Fintype.card V) (hC : ((prepProgram D).eval G.cut).C = ∅) :
    ((prepProgram D).eval G.cut).K = G :=
  (prep_spec hG hD hn).empty_core_learns_all hC

/-- **Terminal labels survive peeling**: every candidate shore of the preprocessing output
contains `t` and not `s`, also when a terminal was deleted during peeling (its label is imposed
on the extension). This holds on every answer function. -/
theorem prep_candidate_terminal (o : Finset V → ℝ) (D : ℕ) {s t : V} (hst : s ≠ t)
    {S : Finset V}
    (hS : S ∈ CanonicalST.canonicalFamily ((prepProgram D).eval o).C
      ((prepProgram D).eval o).K s t) : t ∈ S ∧ s ∉ S :=
  CanonicalST.canonicalFamily_terminal _ _ hst hS

/-- **The canonical family for the preprocessing output** (det-sparsifier.tex, Section 8): for
every graph `L` supported inside the core (every later learned core graph, and `G[C]` itself),
the fixed family `𝒜` of canonical shores built from `C` and `K` (shores containing `t` and not
`s`; a terminal outside the core keeps its label) contains a minimum `t`–`s` shore of `K + L`.
This holds on every answer function, whether or not the terminals survive peeling, and for an
empty core. -/
theorem prep_canonical_optimum (o : Finset V → ℝ) (D : ℕ) {s t : V} (hst : s ≠ t)
    (L : WeightedGraph V)
    (hL : ∀ u v, u ∉ ((prepProgram D).eval o).C ∨ v ∉ ((prepProgram D).eval o).C →
      L.w u v = 0) :
    ∃ S ∈ CanonicalST.canonicalFamily ((prepProgram D).eval o).C ((prepProgram D).eval o).K s t,
      IsSTMinCut (((prepProgram D).eval o).K.add L) t s S :=
  CanonicalST.canonicalFamily_contains_optimum _ _ L hst hL

/-- The same for `G` itself: `K + G[C] = G`. -/
theorem prep_canonical_optimum_input {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G)
    {D : ℕ} (hD : 1 ≤ D) (hn : 1 ≤ Fintype.card V) {s t : V} (hst : s ≠ t) :
    ∃ S ∈ CanonicalST.canonicalFamily ((prepProgram D).eval G.cut).C
        ((prepProgram D).eval G.cut).K s t, IsSTMinCut G t s S := by
  have hA := prep_spec hG hD hn
  have hsupp : ∀ u v, u ∉ ((prepProgram D).eval G.cut).C ∨ v ∉ ((prepProgram D).eval G.cut).C →
      (G.induce ((prepProgram D).eval G.cut).C).w u v = 0 := by
    intro u v h
    rcases h with hu | hv <;> simp [WeightedGraph.induce, *]
  obtain ⟨S, hS, hmin⟩ := prep_canonical_optimum G.cut D hst _ hsupp
  exact ⟨S, hS, by simpa only [hA.K_add_induce_eq] using hmin⟩

/-! ## A budgeted tree -/

/-- A default core output (empty core, empty graphs), used only by the budgeted tree when a
branch would exceed its budget, which never happens (`prepTree_eval`). -/
def emptyCore : CanonicalST.CoreData V where
  C := ∅
  K := AllPairs.decodeRecovered ∅
  J := AllPairs.decodeRecovered ∅
  K_unit := CanonicalST.decodeRecovered_unit _
  J_unit := CanonicalST.decodeRecovered_unit _
  coreDegrees := fun _ => 0

/-- The preprocessing as a budgeted deterministic tree with the uniform budget `prepBound V D`,
compiled once with `Prog.toDTree` (through `Search.Comp.toProg`). -/
def prepTree (D : ℕ) : DTree (Finset V) ℝ (CanonicalST.CoreData V) (prepBound V D) :=
  ((prepProgram D).toProg.toDTree (prepBound V D)).map fun r => r.getD emptyCore

/-- The tree computes the program on **every** answer function, since the program's cost never
exceeds the budget. -/
theorem prepTree_eval (o : Finset V → ℝ) (D : ℕ) :
    (prepTree D).eval o = (prepProgram D).eval o := by
  have h : Prog.cost o (prepProgram D).toProg ≤ prepBound V D := by
    rw [Search.Comp.cost_toProg]
    exact prepProgram_cost_le o D
  rw [prepTree, DTree.eval_map, Prog.toDTree_eval o _ _ h, Option.getD_some,
    Search.Comp.eval_toProg]

theorem prepTree_cost (o : Finset V → ℝ) (D : ℕ) : (prepTree D).cost o ≤ prepBound V D :=
  DTree.cost_le _ _

/-- `prepBound V D ≤ 12295 n D` at `D = ⌈√n L⌉`. -/
theorem prepBound_stDegree (hn : 1 ≤ Fintype.card V) :
    prepBound V (stDegree (Fintype.card V)) ≤
      prepConst * Fintype.card V * stDegree (Fintype.card V) := by
  set n := Fintype.card V
  set D := stDegree n
  have hF : (rowFamily V D).card ≤ 4096 * D :=
    Recovery.sparseCountFamily_card_le (card_le_stDegree_pow4 n)
  have hlog := log_succ_add_one_le_stDegree hn
  have hD := one_le_stDegree hn
  have h1 : 3 * n * (Nat.log 2 (n + 1) + 1) ≤ 6 * n * D := by
    calc 3 * n * (Nat.log 2 (n + 1) + 1) ≤ 3 * n * (2 * D) := Nat.mul_le_mul_left _ hlog
      _ = 6 * n * D := by ring
  have h2 : 3 * n * (rowFamily V D).card ≤ 12288 * n * D := by
    calc 3 * n * (rowFamily V D).card ≤ 3 * n * (4096 * D) := Nat.mul_le_mul_left _ hF
      _ = 12288 * n * D := by ring
  have h3 : n ≤ n * D := Nat.le_mul_of_pos_right n hD
  unfold prepBound prepConst
  nlinarith

/-! ## Summary for the endpoint -/

/-- **The candidate-shore preprocessing of Section 8 at `D = ⌈√n L⌉`** (det-sparsifier.tex,
`\subsection{Candidate shores}`), for `n ≥ 2`: one public program `prepProgram (stDegree n)`
with `D ≥ 2`, at most `12295 n D ≤ 24590 n^{3/2} L` queries on every answer function, whose output
satisfies `CanonicalST.CoreSpec G D` on every simple graph `G`. -/
theorem prep_stDegree (hn : 2 ≤ Fintype.card V) :
    2 ≤ stDegree (Fintype.card V) ∧
    (∀ o : Finset V → ℝ, (prepProgram (stDegree (Fintype.card V))).cost o ≤
      prepConst * Fintype.card V * stDegree (Fintype.card V)) ∧
    (∀ o : Finset V → ℝ, ((prepProgram (stDegree (Fintype.card V))).cost o : ℝ) ≤
      2 * prepConst * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) *
        (Nat.clog 2 (2 * Fintype.card V) : ℝ)) ∧
    ∀ G : WeightedGraph V, AllPairsAudit.Unweighted G →
      CanonicalST.CoreSpec G (stDegree (Fintype.card V))
        ((prepProgram (stDegree (Fintype.card V))).eval G.cut) :=
  ⟨two_le_stDegree hn, fun o => prep_cost_stDegree o (by omega),
    fun o => prep_cost_stDegree_real o (by omega),
    fun _ hG => prep_spec hG (one_le_stDegree (by omega)) (by omega)⟩

end
end CutQueryComplexity.UnitSTMinCut.Core
