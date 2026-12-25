import CutQueryComplexity.Cut48.CertificateComposition

set_option autoImplicit false

/-! # Mixed raw-probe and exact-terminal certificate accounting -/

namespace CutQueryComplexity.Cut48

open Finset DirectedCertificate DirectedCertificate.Completion

variable {I J X A O : Type} [DecidableEq I] [DecidableEq J]

private theorem sum_toFinset_le_sum_list {K : Type} [DecidableEq K]
    (l : List K) (f : K → ℕ) :
    (∑ j ∈ l.toFinset, f j) ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons j l ih =>
      rw [List.toFinset_cons, List.map_cons, List.sum_cons]
      by_cases hj : j ∈ l.toFinset
      · rw [Finset.insert_eq_of_mem hj]
        omega
      · rw [Finset.sum_insert hj]
        omega

/-- The replay uses one probe for each original question and a linear-size
certificate for each computed subproblem. Repeated queries may actually
decrease the union size; the stated charge counts each occurrence. -/
theorem exists_mixed_wrapper_certificate
    (read : X → I → A) {V : Type} [DecidableEq V] [Fintype V]
    (graph : X → J → WeightedDiGraph V) (s t : J → V)
    (distinct : ∀ j, s j ≠ t j)
    {q a : ℕ} (sim : J → Finset V → DTree I A ℝ a)
    (correct : ∀ y j S, (sim j S).eval (read y) = (graph y j).out S)
    (T : DTree (I ⊕ J) (A ⊕ (ℝ × Finset V)) O q) (result : X → O)
    (x : X) (r : J → ℝ × Finset V)
    (hr : ∀ j, IsTerminalMinCut (graph x j) (s j) (t j) (r j).2 ∧
      (graph x j).out (r j).2 = (r j).1)
    (solves : ∀ y (o : J → ℝ × Finset V),
      (∀ j, IsTerminalMinCut (graph y j) (s j) (t j) (o j).2 ∧
        (graph y j).out (o j).2 = (o j).1) →
      T.eval (Sum.elim (Sum.inl ∘ read y) (Sum.inr ∘ o)) = result y) :
    ∃ Q : Finset I,
      Q.card ≤
        (((T.transcript (Sum.elim (Sum.inl ∘ read x) (Sum.inr ∘ r))).map Prod.fst).map
          (Sum.elim (fun _ => 1) (fun _ => (18 * Fintype.card V + 2) * a))).sum ∧
      ∀ y, AgreeOn read x y Q → result y = result x := by
  classical
  let d : ℕ := (18 * Fintype.card V + 2) * a
  let ValidST (y : X) (j : J) (b : ℝ × Finset V) :=
    IsTerminalMinCut (graph y j) (s j) (t j) b.2 ∧ (graph y j).out b.2 = b.1
  let Valid (y : X) (j : I ⊕ J) (b : A ⊕ (ℝ × Finset V)) : Prop :=
    match j, b with
    | .inl i, .inl c => read y i = c
    | .inr k, .inr c => ValidST y k c
    | _, _ => False
  have everyST (y : X) (j : J) : ∃ b, ValidST y j b := by
    obtain ⟨_, S, _, hS, _, _⟩ := exists_optimal_terminal_flow (graph y j) (distinct j)
    exact ⟨((graph y j).out S,S), hS, rfl⟩
  have total (y : X) (j : I ⊕ J) : ∃ b, Valid y j b := by
    cases j with
    | inl i => exact ⟨.inl (read y i), rfl⟩
    | inr j => obtain ⟨s, hs⟩ := everyST y j; exact ⟨.inr s, hs⟩
  have each (j : J) : ∃ Q : Finset I, Q.card ≤ d ∧
      ∀ y, AgreeOn read x y Q → ValidST y j (r j) := by
    obtain ⟨Q, hQ, hc⟩ := exists_compiled_terminal_answer_certificate
      read (fun y => graph y j) (sim j) (fun y U => correct y j U) x (hr j).1
    refine ⟨Q, hQ, fun y hy => ?_⟩
    obtain ⟨hS, heq⟩ := hc y hy
    exact ⟨hS, heq.trans (hr j).2⟩
  choose certST hsize hcert using each
  let cert : I ⊕ J → Finset I := Sum.elim (fun i => {i}) certST
  let cost : I ⊕ J → ℕ := Sum.elim (fun _ => 1) (fun _ => d)
  let r₀ : I ⊕ J → A ⊕ (ℝ × Finset V) := Sum.elim (Sum.inl ∘ read x) (Sum.inr ∘ r)
  have hvalid : ∀ j, Valid x j (r₀ j) := by
    intro j
    cases j with
    | inl i => rfl
    | inr j => exact hr j
  have hcost (j : I ⊕ J) : (cert j).card ≤ cost j := by
    cases j with
    | inl i => simp [cert, cost]
    | inr j => exact hsize j
  have hcert' : ∀ j y, AgreeOn read x y (cert j) → Valid y j (r₀ j) := by
    intro j y h
    cases j with
    | inl i => exact h i (mem_singleton_self _)
    | inr j => exact hcert j y h
  have solves' (y : X) (o : I ⊕ J → A ⊕ (ℝ × Finset V))
      (ho : ∀ j, Valid y j (o j)) : T.eval o = result y := by
    let f (j : J) : ℝ × Finset V := match o (.inr j) with
      | .inr b => b
      | .inl _ => (0, ∅)
    have hf (j : J) : o (.inr j) = Sum.inr (f j) ∧ ValidST y j (f j) := by
      have h := ho (.inr j)
      cases e : o (.inr j) with
      | inl b => rw [e] at h; exact False.elim h
      | inr b => simp only [f, e]; rw [e] at h; exact ⟨True.intro, h⟩
    have he : o = Sum.elim (Sum.inl ∘ read y) (Sum.inr ∘ f) := by
      funext j
      cases j with
      | inl i =>
          have h := ho (.inl i)
          cases e : o (.inl i) with
          | inl b => rw [e] at h; exact congrArg Sum.inl h.symm
          | inr b => rw [e] at h; exact False.elim h
      | inr j => exact (hf j).1
    rw [he]
    exact solves y f (fun j => (hf j).2)
  obtain ⟨Q, hQ, hfinal⟩ := exists_wrapper_certificate read Valid result T x r₀ hvalid
    total solves' cert hcert'
  refine ⟨Q, hQ.trans ?_, hfinal⟩
  exact (sum_le_sum fun j _ => hcost j).trans (sum_toFinset_le_sum_list _ _)


/-- The number of original questions in chronological order, including repeats. -/
def rawCalls : List (I ⊕ J) → ℕ
  | [] => 0
  | .inl _ :: l => 1 + rawCalls l
  | .inr _ :: l => rawCalls l

/-- The number of virtual terminal calls in chronological order. -/
def terminalCalls : List (I ⊕ J) → ℕ
  | [] => 0
  | .inl _ :: l => terminalCalls l
  | .inr _ :: l => 1 + terminalCalls l

omit [DecidableEq I] [DecidableEq J] in
theorem charge_eq_raw_add_terminal_mul (l : List (I ⊕ J)) (budget : ℕ) :
    (l.map (Sum.elim (fun _ => 1) (fun _ => budget))).sum =
      rawCalls l + terminalCalls l * budget := by
  induction l with
  | nil => simp [rawCalls, terminalCalls]
  | cons j l ih =>
      cases j <;> simp [rawCalls, terminalCalls, Nat.add_mul, ih] <;> omega

/-- If every original-input certificate has at least `L` probes, then any
mixed wrapper's execution must pay this much in raw-plus-certified calls. -/
theorem mixed_charge_ge_of_certificate_lower
    (read : X → I → A) (result : X → O) (x : X) (L : ℕ)
    (lower : ∀ Q : Finset I, (∀ y, AgreeOn read x y Q → result y = result x) →
      L ≤ Q.card)
    (calls : List (I ⊕ J)) (budget : ℕ)
    (h : ∃ Q : Finset I,
      Q.card ≤ (calls.map (Sum.elim (fun _ => 1) (fun _ => budget))).sum ∧
      ∀ y, AgreeOn read x y Q → result y = result x) :
    L ≤ rawCalls calls + terminalCalls calls * budget := by
  obtain ⟨Q, hQ, hfix⟩ := h
  rw [charge_eq_raw_add_terminal_mul] at hQ
  exact (lower Q hfix).trans hQ

#print axioms mixed_charge_ge_of_certificate_lower

#print axioms exists_mixed_wrapper_certificate
end CutQueryComplexity.Cut48
