import CutQueryComplexity.Model.Composition
import CutQueryComplexity.DirectedCertificate.Completion.Terminal

set_option autoImplicit false

/-! # Black-box certificate composition

A reduction correct for every valid subroutine answer induces an input
certificate by fixing a single valid execution. The query budget below is
charged per reached oracle call, not per possible call or answer.
-/

namespace CutQueryComplexity.Cut48

open Finset

variable {X I J A B O : Type} [DecidableEq I] [DecidableEq J]

/-- A queried family on the original oracle. -/
def AgreeOn (read : X → I → A) (x y : X) (Q : Finset I) : Prop :=
  ∀ i ∈ Q, read y i = read x i

/-- An adaptive wrapper with answers restricted by a relation. Each label can
include a description of the already-built subproblem. -/
theorem exists_wrapper_certificate
    (read : X → I → A) (Valid : X → J → B → Prop) (result : X → O)
    {q : ℕ} (T : DTree J B O q) (x : X) (r : J → B)
    (hr : ∀ j, Valid x j (r j))
    (total : ∀ y j, ∃ b, Valid y j b)
    (solves : ∀ y (oracle : J → B), (∀ j, Valid y j (oracle j)) →
      T.eval oracle = result y)
    (cert : J → Finset I)
    (hcert : ∀ j y, AgreeOn read x y (cert j) → Valid y j (r j)) :
    ∃ Q : Finset I,
      Q.card ≤ ∑ j ∈ ((T.transcript r).map Prod.fst).toFinset, (cert j).card ∧
      ∀ y, AgreeOn read x y Q → result y = result x := by
  classical
  let reached : Finset J := ((T.transcript r).map Prod.fst).toFinset
  refine ⟨reached.biUnion cert, card_biUnion_le, ?_⟩
  intro y h
  let oracle : J → B := fun j => if j ∈ reached then r j else (total y j).choose
  have hag (j : J) (v : B) (hj : (j,v) ∈ T.transcript r) : j ∈ reached := by
    simpa only [reached, List.mem_toFinset, List.mem_map] using
      (show ∃ p ∈ T.transcript r, p.1 = j from ⟨(j,v), hj, rfl⟩)
  have horacle (j : J) : Valid y j (oracle j) := by
    by_cases hj : j ∈ reached
    · rw [show oracle j = r j by simp [oracle, hj]]
      exact hcert j y (fun i hi => h i (mem_biUnion.mpr ⟨j, hj, hi⟩))
    · simpa [oracle, hj] using (total y j).choose_spec
  have heq := T.run_eq_of_agree r oracle
    (fun j v hj => by simp [oracle, hag j v hj])
  rw [← solves y oracle horacle, ← solves x r hr]
  exact (congrArg Prod.fst heq).symm

/-- A uniform per-call certificate bound is charged only for actually reached calls. -/
theorem exists_wrapper_certificate_uniform
    (read : X → I → A) (Valid : X → J → B → Prop) (result : X → O)
    {q : ℕ} (T : DTree J B O q) (x : X) (r : J → B)
    (hr : ∀ j, Valid x j (r j))
    (total : ∀ y j, ∃ b, Valid y j b)
    (solves : ∀ y (oracle : J → B), (∀ j, Valid y j (oracle j)) →
      T.eval oracle = result y)
    (cert : J → Finset I)
    (hcert : ∀ j y, AgreeOn read x y (cert j) → Valid y j (r j))
    {C : ℕ} (budget : ∀ j, (cert j).card ≤ C) :
    ∃ Q : Finset I, Q.card ≤ T.cost r * C ∧
      ∀ y, AgreeOn read x y Q → result y = result x := by
  classical
  obtain ⟨Q, hQ, h⟩ := exists_wrapper_certificate read Valid result T x r hr total
    solves cert hcert
  let reached : Finset J := ((T.transcript r).map Prod.fst).toFinset
  have hlength : reached.card ≤ T.cost r := by
    simpa [reached, DTree.transcript_length] using
      (List.toFinset_card_le ((T.transcript r).map Prod.fst))
  refine ⟨Q, hQ.trans ?_, h⟩
  calc
    (∑ j ∈ reached, (cert j).card) ≤ ∑ _j ∈ reached, C :=
      sum_le_sum fun j _ => budget j
    _ = reached.card * C := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hlength

open DirectedCertificate DirectedCertificate.Completion in
/-- For a wrapper that needs to replay this particular optimum shore (not an
arbitrary one), the ordinary terminal certificate plus one original query
suffices. Complements and all other cuts of the competitor are unrestricted. -/
theorem exists_fixed_terminal_answer_certificate
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedDiGraph V) {s t : V} {S : Finset V}
    (hS : IsTerminalMinCut G s t S) :
    ∃ Q : Finset (Finset V), Q.card ≤ 18 * Fintype.card V + 2 ∧
      ∀ H : WeightedDiGraph V, DirectedCertificate.Consistent G H Q →
        IsTerminalMinCut H s t S ∧ H.out S = G.out S := by
  have hst : s ≠ t := fun h => hS.2.1 (h ▸ hS.1)
  obtain ⟨Q, T, hQ, hcert⟩ := exists_terminal_witnessCertificate G hst
  refine ⟨insert S Q, (card_insert_le S Q).trans (by omega), ?_⟩
  intro H hH
  have hmin := (hcert.values H (hH.mono (subset_insert S Q))).2
  have heq := hH S (mem_insert_self S Q)
  refine ⟨⟨hS.1, hS.2.1, fun U hs ht => ?_⟩, heq⟩
  rw [heq, hS.out_eq_terminalValue, ← hmin]
  exact terminalValue_le H hs ht


open DirectedCertificate DirectedCertificate.Completion in
/-- Compile a particular derived terminal answer back into original oracle
queries. The simulator may choose its later original queries adaptively. -/
theorem exists_compiled_terminal_answer_certificate
    {V : Type} [Fintype V] [DecidableEq V]
    (read : X → I → A) (graph : X → WeightedDiGraph V)
    {a : ℕ} (sim : Finset V → DTree I A ℝ a)
    (correct : ∀ y U, (sim U).eval (read y) = (graph y).out U)
    (x : X) {s t : V} {S : Finset V}
    (hS : IsTerminalMinCut (graph x) s t S) :
    ∃ Q : Finset I, Q.card ≤ (18 * Fintype.card V + 2) * a ∧
      ∀ y, AgreeOn read x y Q →
        IsTerminalMinCut (graph y) s t S ∧ (graph y).out S = (graph x).out S := by
  classical
  obtain ⟨R, hR, hcert⟩ := exists_fixed_terminal_answer_certificate (graph x) hS
  let ask (U : Finset V) : Finset I :=
    (((sim U).transcript (read x)).map Prod.fst).toFinset
  refine ⟨R.biUnion ask, ?_, fun y hy => hcert (graph y) (fun U hU => ?_)⟩
  · refine card_biUnion_le.trans ?_
    calc
      (∑ U ∈ R, (ask U).card) ≤ ∑ _U ∈ R, a := by
        refine sum_le_sum fun U _ => ?_
        have h := List.toFinset_card_le (((sim U).transcript (read x)).map Prod.fst)
        rw [List.length_map, DTree.transcript_length] at h
        exact h.trans ((sim U).cost_le (read x))
      _ = R.card * a := by simp
      _ ≤ _ := Nat.mul_le_mul_right a hR
  · rw [← correct y U, ← correct x U]
    apply congrArg Prod.fst
    symm
    apply (sim U).run_eq_of_agree
    intro i v hi
    have him : i ∈ ask U := by
      simpa only [ask, List.mem_toFinset, List.mem_map] using
        (show ∃ p ∈ (sim U).transcript (read x), p.1 = i from ⟨(i,v), hi, rfl⟩)
    exact (hy i (mem_biUnion.mpr ⟨U,hU,him⟩)).symm


open DirectedCertificate DirectedCertificate.Completion in
/-- Directed terminal black-box wrappers inherit a certificate bounded by the
actual number of calls times the per-call cut simulation cost. The wrapper
must be correct for all minimizing shores, not just a special tie rule. -/
theorem exists_terminal_wrapper_certificate
    {V : Type} [Fintype V] [DecidableEq V]
    (read : X → I → A) (graph : X → J → WeightedDiGraph V) (s t : J → V)
    (distinct : ∀ j, s j ≠ t j)
    {a q : ℕ} (sim : J → Finset V → DTree I A ℝ a)
    (correct : ∀ y j U, (sim j U).eval (read y) = (graph y j).out U)
    (T : DTree J (ℝ × Finset V) O q) (result : X → O)
    (x : X) (r : J → ℝ × Finset V)
    (hr : ∀ j, IsTerminalMinCut (graph x j) (s j) (t j) (r j).2 ∧
      (graph x j).out (r j).2 = (r j).1)
    (solves : ∀ y (oracle : J → ℝ × Finset V),
      (∀ j, IsTerminalMinCut (graph y j) (s j) (t j) (oracle j).2 ∧
        (graph y j).out (oracle j).2 = (oracle j).1) →
      T.eval oracle = result y) :
    ∃ Q : Finset I, Q.card ≤ T.cost r * ((18 * Fintype.card V + 2) * a) ∧
      ∀ y, AgreeOn read x y Q → result y = result x := by
  classical
  let Valid (y : X) (j : J) (b : ℝ × Finset V) : Prop :=
    IsTerminalMinCut (graph y j) (s j) (t j) b.2 ∧ (graph y j).out b.2 = b.1
  have total (y : X) (j : J) : ∃ b, Valid y j b := by
    obtain ⟨_, S, _, hS, _, _⟩ := exists_optimal_terminal_flow (graph y j) (distinct j)
    exact ⟨((graph y j).out S,S), hS, rfl⟩
  have each (j : J) : ∃ Q : Finset I, Q.card ≤ (18 * Fintype.card V + 2) * a ∧
      ∀ y, AgreeOn read x y Q → Valid y j (r j) := by
    obtain ⟨Q, hQ, hc⟩ := exists_compiled_terminal_answer_certificate
      read (fun y => graph y j) (sim j) (fun y U => correct y j U) x (hr j).1
    refine ⟨Q, hQ, fun y hy => ?_⟩
    obtain ⟨hS, heq⟩ := hc y hy
    exact ⟨hS, heq.trans (hr j).2⟩
  choose cert hc hv using each
  exact exists_wrapper_certificate_uniform read Valid result T x r hr total solves cert hv hc

#print axioms exists_terminal_wrapper_certificate

#print axioms exists_compiled_terminal_answer_certificate

#print axioms exists_wrapper_certificate_uniform
#print axioms exists_fixed_terminal_answer_certificate
end CutQueryComplexity.Cut48
