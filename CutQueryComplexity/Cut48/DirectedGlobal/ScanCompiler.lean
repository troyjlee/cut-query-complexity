import CutQueryComplexity.Cut48.DirectedGlobal.ForwardScan

/-!
# Compiling partial-star witness calls

The simulation is independent of the graph model. It requires correctness
and cost only on queries that can be issued by the original program. This
is useful because an original cut simulation need not implement arbitrary
mixed-tail masks.
-/

namespace CutQueryComplexity.Cut48.DirectedGlobal

open Finset Set

section Compiler

variable {Q A J B X : Type}

/-- Replace each logical query by a program on a different query interface. -/
def compileCalls (step : Q → Prog J B A) : Prog Q A X → Prog J B X
  | .pure x => .pure x
  | .query q k => (step q).bind fun a => compileCalls step (k a)

/-- All queries on all answer histories satisfy a prescribed legal predicate. -/
def obeys (valid : Q → Prop) : Prog Q A X → Prop
  | .pure _ => True
  | .query q k => valid q ∧ ∀ a, obeys valid (k a)

/-- The compiled program agrees with the ideal oracle on all legal queries. -/
theorem compileCalls_eval (p : Prog Q A X) (step : Q → Prog J B A)
    (valid : Q → Prop) (hp : obeys valid p) {real : J → B} {ideal : Q → A}
    (h : ∀ q, valid q → (step q).eval real = ideal q) :
    (compileCalls step p).eval real = p.eval ideal := by
  induction p with
  | pure x => rfl
  | query q k ih =>
    have hq := h q hp.1
    have hcontinue := ih (ideal q) (hp.2 (ideal q))
    simp only [compileCalls, Prog.eval_bind, hq, hcontinue]
    rfl

/-- The compiled cost scales with the per-call cost, without counting the
encoding or size of the logical program. -/
theorem compileCalls_cost (p : Prog Q A X) (step : Q → Prog J B A)
    (valid : Q → Prop) (hp : obeys valid p) {real : J → B} {ideal : Q → A}
    (h : ∀ q, valid q → (step q).eval real = ideal q) (c : ℕ)
    (hc : ∀ q, valid q → (step q).cost real ≤ c) :
    (compileCalls step p).cost real ≤ p.cost ideal * c := by
  induction p with
  | pure x => simp [compileCalls]
  | query q k ih =>
    have hq := h q hp.1
    simp only [compileCalls, Prog.cost_bind, hq]
    change (step q).cost real + (compileCalls step (k (ideal q))).cost real ≤
      ((k (ideal q)).cost ideal + 1) * c
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    exact Nat.add_le_add (ih (ideal q) (hp.2 (ideal q))) (hc q hp.1)

end Compiler

section RowScan

variable {α V : Type} [DecidableEq α] [DecidableEq V] [Fintype V]

/-- Legal masks either are empty or have all arc copies from one tail. -/
def singleTail (tail : α → V) (S : Finset α) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, tail x = tail y

omit [DecidableEq α] [Fintype V] in
theorem scanMask_singleTail (M : Matroid α) (tail : α → V) (I : Set α)
    (s : ScanState α V) (v : V) : singleTail tail (scanMask M tail I s v) := by
  intro x hx y hy
  exact ((mem_scanMask M tail I s v x).1 hx).2.2.1.trans
    ((mem_scanMask M tail I s v y).1 hy).2.2.1.symm

/-- The abstract forward scan never requests a mixed-tail mask. -/
theorem scanRun_obeys (M : Matroid α) (tail : α → V) (I : Set α) (k : ℕ)
    (d : ScanState α V) :
    obeys (singleTail tail) (scanRun M tail I k d) := by
  classical
  induction k generalizing d with
  | zero => simp [scanRun, obeys]
  | succ k ih =>
    simp only [scanRun]
    split_ifs with hp
    · change singleTail tail (scanMask M tail I d _) ∧ ∀ r, obeys (singleTail tail) _
      exact ⟨scanMask_singleTail M tail I d _, fun r => ih _⟩
    · trivial

/-- The compiled bounded forward scan. Its interface has no logical
mask oracle; `step` supplies the genuine original query operations. -/
noncomputable def compiledScan (M : Matroid α) (tail : α → V) (I : Set α)
    (E : Finset α) (q : ℕ) {J B : Type} (step : Finset α → Prog J B (Option α)) :
    Prog J B (ScanState α V) :=
  compileCalls step (scanProg M tail I E q)

/-- The compilation incurs at most `2|V|c` graph queries when one row
implementation costs at most `c`. The abstract scan cap is all-answer,
so no graph-specific hypothesis is used for this cost. -/
theorem compiledScan_cost (M : Matroid α) (tail : α → V) (I : Set α)
    (E : Finset α) (q : ℕ) {J B : Type} (step : Finset α → Prog J B (Option α))
    (read : J → B) (c : ℕ) (hc : ∀ S, singleTail tail S → (step S).cost read ≤ c) :
    (compiledScan M tail I E q step).cost read ≤ 2 * Fintype.card V * c := by
  exact (compileCalls_cost (scanProg M tail I E q) step (singleTail tail)
    (scanRun_obeys M tail I _ _) (fun _ _ => rfl) c hc).trans
      (Nat.mul_le_mul_right _ (scanProg_cost M tail I E q fun S => (step S).eval read))

/-- Complete ideal truth-table off the legal masks. This is proof-side only;
the compiled program never makes any of these filled-in oracle calls. -/
noncomputable def fillMaskOracle (valid : Finset α → Prop) (A : Finset α)
    (read : Finset α → Option α) (S : Finset α) : Option α := by
  classical
  exact if valid S then read S
    else if h : (S ∩ A).Nonempty then some (Classical.choose h) else none

omit [DecidableEq V] [Fintype V] in
theorem fillMaskOracle_legal (valid : Finset α → Prop) (A : Finset α)
    {read : Finset α → Option α}
    (hN : ∀ S, valid S → read S = none → Disjoint S A)
    (hS : ∀ S x, valid S → read S = some x → x ∈ S ∧ x ∈ A) :
    MaskOracle A (fillMaskOracle valid A read) := by
  classical
  constructor
  · intro S h
    unfold fillMaskOracle at h
    split_ifs at h with hv hi
    · exact hN S hv h
    · exact Finset.disjoint_iff_inter_eq_empty.2 (Finset.not_nonempty_iff_eq_empty.1 hi)
  · intro S x h
    unfold fillMaskOracle at h
    split_ifs at h with hv hi
    · exact hS S x hv h
    · rw [← Option.some.inj h]
      exact Finset.mem_inter.1 (Classical.choose_spec hi)

variable [Finite α] in
/-- A row-mask implementation on the original cut oracle inherits the actual
graph success and failed-envelope specification. -/
theorem compiledScan_spec (M : Matroid α) (tail : α → V) (I : Set α)
    {A E : Finset α} (hAE : A ⊆ E) (q : ℕ) (hI : M.Indep I)
    (hcapI : ∀ v, fiberSize tail I v ≤ q)
    {J B : Type} (step : Finset α → Prog J B (Option α)) (read : J → B)
    (hN : ∀ S, singleTail tail S → (step S).eval read = none → Disjoint S A)
    (hS : ∀ S x, singleTail tail S → (step S).eval read = some x → x ∈ S ∧ x ∈ A) :
    let out := (compiledScan M tail I E q step).eval read
    A ⊆ out.envelope ∧
    (out.answer = none → ∀ C ⊆ (out.envelope : Set α), M.Indep C →
      (∀ v, fiberSize tail C v ≤ q) → C.ncard ≤ I.ncard) ∧
    (∀ x, out.answer = some x →
      x ∈ A ∧ x ∉ I ∧ x ∉ M.closure I ∧ TrueReach M tail I A q (tail x)) := by
  classical
  let ideal := fillMaskOracle (singleTail tail) A (fun S => (step S).eval read)
  have hideal : MaskOracle A ideal := fillMaskOracle_legal _ _ hN hS
  have he := compileCalls_eval (scanProg M tail I E q) step (singleTail tail)
    (scanRun_obeys M tail I _ _) (real := read) (ideal := ideal)
    (fun S h => by simp [ideal, fillMaskOracle, h])
  dsimp only [compiledScan]
  rw [he]
  exact scanProg_spec M tail I hAE q hI hcapI hideal

end RowScan
end CutQueryComplexity.Cut48.DirectedGlobal
