import CutQueryComplexity.StarContraction2022.Common.Basic
import CutQueryComplexity.AllPairsAudit.CutAlgebra
import CutQueryComplexity.Graph.Operations
import CutQueryComplexity.Search.Comp

/-! # Checking raw cut replies (det-sparsifier.tex, Section 8)

On a simple graph every cut value `c_G(X)` is an integer in `[0, |X|·|Xᶜ|]`. `rawOk X a` checks a
raw reply `a` to the cut query `X` against this bound with `StarContraction2022.validateCount`;
every honest reply passes (`rawOk_cut`), and a negative, fractional or too large reply fails
(`rawOk_spec`).

`guard d c` runs the program `c` and checks every raw reply; at the first reply that fails it
stops and returns the public default `d` (`guard_query`, `guard_eval_of_reject`). If every reply
of the actual run passes, the guarded program has the same output and the same number of queries
(`guard_run_of_ok`); in particular on simple graphs it changes neither the output nor the cost
(`guard_eval_honest`, `guard_cost_honest`), and on every oracle it asks at most as many queries
as `c` (`guard_cost_le`). The programs of Theorem 2(c) and Remark 35 apply it to their whole
run, so that no reused subprogram can pass an impossible reply into an output.

The module imports only low-level parts of the library (no `UnitAllPairsMinCut`).
-/

set_option autoImplicit false

namespace CutQueryComplexity.UnitSTMinCut.Guard

open Finset WeightedGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- On a unit graph every rectangle `w(X, Y)` is a natural number at most `|X||Y|`. -/
theorem unit_cross_nat {H : WeightedGraph V} (hH : AllPairsAudit.Unweighted H)
    (X Y : Finset V) : ∃ m : ℕ, H.cross X Y = m ∧ m ≤ X.card * Y.card := by
  refine ⟨((X ×ˢ Y).filter fun p => H.w p.1 p.2 = 1).card, ?_, ?_⟩
  · rw [card_filter, Nat.cast_sum, WeightedGraph.cross, ← sum_product']
    apply sum_congr rfl
    intro p _
    rcases hH p.1 p.2 with h | h <;> simp [h]
  · exact (card_filter_le _ _).trans (card_product X Y).le

/-- **The raw-cut check**: a reply `a` to the cut query `X` is possible for a simple graph only if
it is an integer in `[0, |X|·|Xᶜ|]`. -/
def rawOk (X : Finset V) (a : ℝ) : Bool :=
  (StarContraction2022.validateCount (X.card * Xᶜ.card) a).isSome

/-- Every honest reply on a simple graph passes the check. -/
theorem rawOk_cut {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G) (X : Finset V) :
    rawOk X (G.cut X) = true := by
  obtain ⟨k, he, hk⟩ := unit_cross_nat hG X Xᶜ
  rw [WeightedGraph.cross_compl] at he
  rw [rawOk, he, StarContraction2022.validateCount_of_nat _ k hk]
  rfl

/-- A reply that passes the check is a natural number at most `|X|·|Xᶜ|`. -/
theorem rawOk_spec {X : Finset V} {a : ℝ} (h : rawOk X a = true) :
    ∃ k : ℕ, a = k ∧ k ≤ X.card * Xᶜ.card := by
  unfold rawOk at h
  cases hv : StarContraction2022.validateCount (X.card * Xᶜ.card) a with
  | none => rw [hv] at h; exact absurd h (by simp)
  | some c =>
      obtain ⟨hc, hcle⟩ := StarContraction2022.validateCount_spec hv
      exact ⟨c, hc.symm, hcle⟩

/-- A negative reply fails the check. -/
theorem rawOk_of_neg {X : Finset V} {a : ℝ} (h : a < 0) : rawOk X a = false := by
  rw [rawOk, StarContraction2022.validateCount_reject (Or.inl h)]
  rfl

/-- **The guard**: run `c`, checking every raw reply with `rawOk`; the first reply that fails
stops the run with the public default `d`. -/
def guard {β : Type} (d : β) : Search.Comp (Finset V) ℝ β → Search.Comp (Finset V) ℝ β
  | .pure b => .pure b
  | .query X k => .query X fun a => if rawOk X a then guard d (k a) else .pure d

@[simp] theorem guard_pure {β : Type} (d b : β) :
    guard d (.pure b : Search.Comp (Finset V) ℝ β) = .pure b := rfl

/-- The defining equation on a query: the reply is checked before the run continues. -/
@[simp] theorem guard_query {β : Type} (d : β) (X : Finset V)
    (k : ℝ → Search.Comp (Finset V) ℝ β) :
    guard d (.query X k) = .query X fun a => if rawOk X a then guard d (k a) else .pure d := rfl

/-- The replies of the actual run of `c` on the oracle `o`, in order. -/
def transcript {β : Type} (o : Finset V → ℝ) : Search.Comp (Finset V) ℝ β → List (Finset V × ℝ)
  | .pure _ => []
  | .query X k => (X, o X) :: transcript o (k (o X))

/-- If every reply of the actual run passes the check, the guard changes neither the output nor
the number of queries. -/
theorem guard_run_of_ok {β : Type} (d : β) (o : Finset V → ℝ) :
    ∀ (c : Search.Comp (Finset V) ℝ β), (∀ X a, (X, a) ∈ transcript o c → rawOk X a = true) →
      (guard d c).run o = c.run o
  | .pure b, _ => rfl
  | .query X k, h => by
      have hX : rawOk X (o X) = true := h X (o X) (by simp [transcript])
      have ih := guard_run_of_ok d o (k (o X))
        (fun Y a hY => h Y a (by simp [transcript, hY]))
      simp only [guard_query, Search.Comp.run, hX, ↓reduceIte, ih]

/-- **Rejection**: if some reply of the actual run fails the check, the guarded program returns
the public default `d`. -/
theorem guard_eval_of_reject {β : Type} (d : β) (o : Finset V → ℝ) :
    ∀ (c : Search.Comp (Finset V) ℝ β), (∃ X a, (X, a) ∈ transcript o c ∧ rawOk X a = false) →
      (guard d c).eval o = d
  | .pure b, h => by
      obtain ⟨X, a, hmem, _⟩ := h
      simp [transcript] at hmem
  | .query X k, h => by
      rw [guard_query, Search.Comp.eval_query]
      by_cases hX : rawOk X (o X) = true
      · rw [ite_eq_left hX]
        obtain ⟨Y, a, hmem, hbad⟩ := h
        rcases List.mem_cons.mp hmem with he | htail
        · have hY : Y = X := (Prod.mk.inj he).1
          have ha : a = o X := (Prod.mk.inj he).2
          rw [hY, ha, hX] at hbad
          exact absurd hbad (by simp)
        · exact guard_eval_of_reject d o (k (o X)) ⟨Y, a, htail, hbad⟩
      · rw [ite_eq_right hX, Search.Comp.eval_pure]

/-- On every oracle the guarded program returns the output of `c` or the default `d`. -/
theorem guard_eval_cases {β : Type} (d : β) (o : Finset V → ℝ) :
    ∀ (c : Search.Comp (Finset V) ℝ β), (guard d c).eval o = c.eval o ∨ (guard d c).eval o = d
  | .pure b => Or.inl rfl
  | .query X k => by
      rw [guard_query, Search.Comp.eval_query, Search.Comp.eval_query]
      by_cases hX : rawOk X (o X) = true
      · rw [ite_eq_left hX]
        exact guard_eval_cases d o (k (o X))
      · rw [ite_eq_right hX, Search.Comp.eval_pure]
        exact Or.inr rfl

/-- On every oracle the guard asks at most as many queries as the unguarded program. -/
theorem guard_cost_le {β : Type} (d : β) (o : Finset V → ℝ) :
    ∀ (c : Search.Comp (Finset V) ℝ β), (guard d c).cost o ≤ c.cost o
  | .pure b => le_rfl
  | .query X k => by
      rw [guard_query, Search.Comp.cost_query, Search.Comp.cost_query]
      by_cases hX : rawOk X (o X) = true
      · rw [ite_eq_left hX]
        exact Nat.succ_le_succ (guard_cost_le d o (k (o X)))
      · rw [ite_eq_right hX, Search.Comp.cost_pure]
        omega

/-- Every reply of an honest run on a simple graph passes the check. -/
theorem transcript_ok_honest {β : Type} {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G) :
    ∀ (c : Search.Comp (Finset V) ℝ β) (X : Finset V) (a : ℝ),
      (X, a) ∈ transcript G.cut c → rawOk X a = true
  | .pure _, X, a, h => by simp [transcript] at h
  | .query Y k, X, a, h => by
      rcases List.mem_cons.mp h with he | htail
      · rw [(Prod.mk.inj he).1, (Prod.mk.inj he).2]
        exact rawOk_cut hG Y
      · exact transcript_ok_honest hG (k (G.cut Y)) X a htail

/-- **Honest output**: on a simple graph the guard does not change the output. -/
theorem guard_eval_honest {β : Type} (d : β) {G : WeightedGraph V}
    (hG : AllPairsAudit.Unweighted G) (c : Search.Comp (Finset V) ℝ β) :
    (guard d c).eval G.cut = c.eval G.cut := by
  rw [Search.Comp.eval, Search.Comp.eval,
    guard_run_of_ok d G.cut c (transcript_ok_honest hG c)]

/-- **Honest cost**: on a simple graph the guard does not change the number of queries. -/
theorem guard_cost_honest {β : Type} (d : β) {G : WeightedGraph V}
    (hG : AllPairsAudit.Unweighted G) (c : Search.Comp (Finset V) ℝ β) :
    (guard d c).cost G.cut = c.cost G.cut := by
  rw [Search.Comp.cost, Search.Comp.cost,
    guard_run_of_ok d G.cut c (transcript_ok_honest hG c)]

end

end CutQueryComplexity.UnitSTMinCut.Guard
