import CutQueryComplexity.UnitAllPairsMinCut.Layout
import CutQueryComplexity.StarContraction2022.Common.Basic
import CutQueryComplexity.BoundedFlowMinCut.Basic
import CutQueryComplexity.Search.Combinators

/-! # Validated rectangles and degrees

`rectQ S T` measures the number of edges between two disjoint sets with three cut queries,
`(c(S) + c(T) − c(S ∪ T)) / 2`, and accepts the result only if it is an integer in
`[0, |S| |T|]` (`StarContraction2022.validateCount`); otherwise it returns the public default
`0`. `degreeQ v` queries `{v}` and accepts a degree only if it is an integer in `[0, N − 1]`
(`BoundedFlowMinCut.decodeDegree`). On a simple graph both return the true counts
(`rectQ_eval`, for disjoint `S` and `T`, which every call in the program satisfies;
`degreeQ_eval`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CutQueryComplexity.UnitAllPairsMinCut

open WeightedGraph Finset AllPairsAudit Search
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The number of edges between two sets. -/
def crossNat (G : WeightedGraph V) (S T : Finset V) : ℕ :=
  ((S ×ˢ T).filter fun e => 0 < G.w e.1 e.2).card

theorem crossNat_le (G : WeightedGraph V) (S T : Finset V) : crossNat G S T ≤ S.card * T.card :=
  (card_filter_le _ _).trans (card_product _ _).le

theorem cross_eq_crossNat {G : WeightedGraph V} (hG : Unweighted G) (S T : Finset V) :
    G.cross S T = crossNat G S T := by
  unfold cross crossNat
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

/-- Accept a count only if it is an integer in `[0, bound]`; otherwise `0`. -/
def decodeCount (bound : ℕ) (a : ℝ) : ℕ :=
  ((StarContraction2022.validateCount bound a).map fun k => (k : ℕ)).getD 0

theorem decodeCount_natCast {bound k : ℕ} (hk : k ≤ bound) : decodeCount bound k = k := by
  simp [decodeCount, StarContraction2022.validateCount_of_nat bound k hk]

theorem decodeCount_le (bound : ℕ) (a : ℝ) : decodeCount bound a ≤ bound := by
  unfold decodeCount
  cases h : StarContraction2022.validateCount bound a with
  | none => simp
  | some k => simpa using (StarContraction2022.validateCount_spec h).2

/-- A rectangle `e(S, T)` for disjoint `S`, `T`: three cut queries, validated against
`|S| |T|`. For overlapping sets the value is not an edge count (`rectQ_eval` assumes
`Disjoint S T`). -/
def rectQ (S T : Finset V) : Comp (Finset V) ℝ ℕ :=
  (Comp.ask S).bind fun a => (Comp.ask T).bind fun b => (Comp.ask (S ∪ T)).bind fun c =>
    Comp.pure (decodeCount (S.card * T.card) ((a + b - c) / 2))

theorem rectQ_eval {G : WeightedGraph V} (hG : Unweighted G) {S T : Finset V}
    (h : Disjoint S T) : (rectQ S T).eval G.cut = crossNat G S T := by
  simp only [rectQ, Comp.eval_bind, Comp.eval_ask, Comp.eval_pure]
  rw [← G.cross_eq_three_cuts h, cross_eq_crossNat hG, decodeCount_natCast (crossNat_le G S T)]

@[simp] theorem rectQ_cost (S T : Finset V) (o : Finset V → ℝ) : (rectQ S T).cost o = 3 := by
  simp [rectQ]

/-- On a simple graph, the degree is the number of neighbours, at most `N − 1`. -/
theorem degree_eq_card_adj {G : WeightedGraph V} (hG : Unweighted G) (v : V) :
    G.degree v = (adj G v).card ∧ (adj G v).card ≤ Fintype.card V - 1 := by
  constructor
  · unfold degree
    rw [card_eq_sum_ones, Nat.cast_sum]
    simp only [Nat.cast_one]
    rw [adj, sum_filter]
    apply sum_congr rfl
    intro u _
    rcases hG v u with h | h <;> simp [h]
  · have hv : v ∉ adj G v := by simp [mem_adj, G.diag]
    have : adj G v ⊆ univ.erase v := fun u hu => mem_erase.mpr ⟨fun h => hv (h ▸ hu), mem_univ u⟩
    have := card_le_card this
    rw [card_erase_of_mem (mem_univ v), card_univ] at this
    exact this

/-- A validated degree query. -/
def degreeQ (v : V) : Comp (Finset V) ℝ ℕ :=
  (Comp.ask ({v} : Finset V)).map (BoundedFlowMinCut.decodeDegree (Fintype.card V))

theorem degreeQ_eval {G : WeightedGraph V} (hG : Unweighted G) (v : V) :
    (((degreeQ v).eval G.cut : ℕ) : ℝ) = G.degree v := by
  obtain ⟨h1, h2⟩ := degree_eq_card_adj hG v
  simp only [degreeQ, Comp.eval_map, Comp.eval_ask, G.cut_singleton, h1,
    BoundedFlowMinCut.decodeDegree_natCast h2]

@[simp] theorem degreeQ_cost (v : V) (o : Finset V → ℝ) : (degreeQ v).cost o = 1 := by
  simp [degreeQ]

end

end CutQueryComplexity.UnitAllPairsMinCut
