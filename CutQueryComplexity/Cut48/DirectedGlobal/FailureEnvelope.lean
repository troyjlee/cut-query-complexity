import CutQueryComplexity.Cut48.DirectedGlobal.RankDeficit

/-!
# Safe failure envelopes for a compressed packing search

An exhausted forward search supplies a reached set containing every deficient
tail and an optimistic envelope of the arc copies not ruled out by zero answers.
Here we verify the resulting optimality obstruction without assuming an
optimality theorem for the implementation of matroid intersection.
-/

namespace CutQueryComplexity.Cut48.DirectedGlobal

open Set Finset

variable {α V : Type*}

/-- A tail transition through the fundamental circuit of a non-addable arc.
For the positive-outcome case we use this only after free insertion fails. -/
def circuitGoesTo (M : Matroid α) (tail : α → V) (I : Set α) (x : α) (v : V) : Prop :=
  ∃ y ∈ I, tail y = v ∧ y ∈ M.fundCircuit x I

/-- An outside candidate can terminate a search, or reach an as-yet
unreached tail through its fundamental circuit. -/
def escapes (M : Matroid α) (tail : α → V) (I : Set α) (R : Set V) (x : α) : Prop :=
  x ∉ M.closure I ∨ ∃ v ∉ R, circuitGoesTo M tail I x v

/-- Increasing the reached set can only remove escape witnesses. -/
theorem escapes_antitone (M : Matroid α) (tail : α → V) (I : Set α)
    {R R' : Set V} {x : α} (h : R ⊆ R') :
    escapes M tail I R' x → escapes M tail I R x := by
  rintro (hx | ⟨v, hv, hy⟩)
  · exact Or.inl hx
  · exact Or.inr ⟨v, fun hv' => hv (h hv'), hy⟩

/-- If a candidate with reached tail cannot escape, it is already spanned
by the selected arcs whose tails are reached. -/
theorem mem_closure_inside_of_no_escape (M : Matroid α) (tail : α → V)
    {I : Set α} {R : Set V} {x : α} (hI : M.Indep I) (ht : tail x ∈ R)
    (h : x ∉ I → ¬ escapes M tail I R x) :
    x ∈ M.closure (I ∩ tail ⁻¹' R) := by
  by_cases hxi : x ∈ I
  · exact M.inter_ground_subset_closure _ ⟨⟨hxi, ht⟩, hI.subset_ground hxi⟩
  · have hxcl : x ∈ M.closure I := by
      by_contra hxc
      exact h hxi (Or.inl hxc)
    have hC := hI.fundCircuit_isCircuit hxcl hxi
    apply M.closure_mono _ (hC.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit x I))
    intro y hy
    rcases mem_insert_iff.1 (M.fundCircuit_subset_insert _ _ hy.1) with he | hyi
    · exact (hy.2 (mem_singleton_iff.2 he)).elim
    refine ⟨hyi, ?_⟩
    by_contra hyt
    exact h hxi (Or.inr ⟨tail y, hyt, y, hyi, rfl, hy.1⟩)

variable [Finite α] [Finite V]

private theorem ncard_le_closure {M : Matroid α} {A B : Set α} (hA : M.Indep A)
    (hAB : A ⊆ M.closure B) : A.ncard ≤ B.ncard := by
  have h := hA.encard_le_eRk_of_subset hAB
  rw [M.eRk_closure_eq] at h
  apply ENat.natCast_le_natCast.mp
  rw [(Set.toFinite A).cast_ncard_eq, (Set.toFinite B).cast_ncard_eq]
  exact h.trans (M.eRk_le_encard B)

/-- If every deficient tail has been reached and the surviving envelope has
no exit from the reached set, no feasible set in that envelope is larger
than the current selected set. This covers every possible actual graph
consistent with the failed search's negative answers. -/
theorem ncard_le_of_failure_envelope (M : Matroid α) (tail : α → V)
    {I E A : Set α} {R : Set V} {q : ℕ}
    (hI : M.Indep I) (hA : M.Indep A) (hAE : A ⊆ E)
    (hcap : ∀ v, fiberSize tail A v ≤ q)
    (hsat : ∀ v ∉ R, fiberSize tail I v = q)
    (hclosed : ∀ x ∈ E, x ∉ I → tail x ∈ R → ¬ escapes M tail I R x) :
    A.ncard ≤ I.ncard := by
  have hIn : (A ∩ tail ⁻¹' R).ncard ≤ (I ∩ tail ⁻¹' R).ncard := by
    apply ncard_le_closure (hA.subset inter_subset_left)
    intro x hx
    exact mem_closure_inside_of_no_escape M tail hI hx.2
      (fun h => hclosed x (hAE hx.1) h hx.2)
  have hOut : (A \ tail ⁻¹' R).ncard ≤ (I \ tail ⁻¹' R).ncard := by
    change (A ∩ tail ⁻¹' Rᶜ).ncard ≤ (I ∩ tail ⁻¹' Rᶜ).ncard
    rw [ncard_inside_eq_sum, ncard_inside_eq_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [hsat v ((Set.Finite.mem_toFinset _).1 hv)]
    exact hcap v
  calc
    A.ncard = (A ∩ tail ⁻¹' R).ncard + (A \ tail ⁻¹' R).ncard :=
      (Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _).symm
    _ ≤ (I ∩ tail ⁻¹' R).ncard + (I \ tail ⁻¹' R).ncard := Nat.add_le_add hIn hOut
    _ = I.ncard := Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _

end CutQueryComplexity.Cut48.DirectedGlobal
