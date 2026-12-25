import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Tactic

/-!
# Reverse levels in optimistic compressed matroid intersection

The results here concern the closure recurrence underlying the short-path
packing phase in `DIRECTED-NEXT.md`. They do not construct the graphic union,
prove the implementation's query budget, or certify the final min-cut bound.
-/

namespace CutQueryComplexity.Cut48.DirectedGlobal

open Set

variable {α V : Type*}

/-- Selected elements whose tail does not belong to the specified tail set. -/
def outside (tail : α → V) (I : Set α) (Z : Set V) : Set α :=
  I \ tail ⁻¹' Z

/-- One step of the compressed reverse-level recurrence, using the public
optimistic ground set of actual arcs and as-yet-unrefuted potential arcs. -/
def reverseStep (M : Matroid α) (tail : α → V) (E I : Set α) (Z : Set V) : Set V :=
  Z ∪ {v | ∃ x ∈ E, tail x = v ∧ x ∉ M.closure (outside tail I Z)}

/-- Cumulative reverse levels, counting a direct transition to the sink as one. -/
def reverseLevels (M : Matroid α) (tail : α → V) (E I : Set α) : ℕ → Set V
  | 0 => ∅
  | j + 1 => reverseStep M tail E I (reverseLevels M tail E I j)

theorem reverseLevels_mono (M : Matroid α) (tail : α → V) (E I : Set α) :
    Monotone (reverseLevels M tail E I) :=
  monotone_nat_of_le_succ fun _ _ h => Or.inl h

/-- The comparison rule includes safe deletions of fictitious arcs, and
isolates the closure comparison needed for updating the selected set. -/
theorem reverseLevels_compare (M : Matroid α) (tail : α → V) {E E' I J : Set α}
    (hE : E' ⊆ E)
    (hcl : ∀ j, M.closure (outside tail I (reverseLevels M tail E I j)) ⊆
      M.closure (outside tail J (reverseLevels M tail E I j))) :
    ∀ j, reverseLevels M tail E' J j ⊆ reverseLevels M tail E I j := by
  intro j
  induction j with
  | zero => exact Subset.rfl
  | succ j ih =>
    intro v hv
    rcases hv with hv | ⟨x, hx, htail, hxc⟩
    · exact Or.inl (ih hv)
    · apply Or.inr
      refine ⟨x, hE hx, htail, fun hc => hxc ?_⟩
      apply M.closure_mono (show outside tail J (reverseLevels M tail E I j) ⊆
        outside tail J (reverseLevels M tail E' J j) by
          intro y hy
          exact ⟨hy.1, fun hz => hy.2 (ih hz)⟩)
      exact hcl j hc

/-- Deleting optimistic candidates cannot create a smaller reverse level. -/
theorem reverseLevels_delete (M : Matroid α) (tail : α → V) {E E' I : Set α}
    (hE : E' ⊆ E) (j : ℕ) :
    reverseLevels M tail E' I j ⊆ reverseLevels M tail E I j :=
  reverseLevels_compare M tail hE (fun _ => Subset.rfl) j

/-- The first reverse level containing a tail is its exact finite distance. -/
def ExactLevel (M : Matroid α) (tail : α → V) (E I : Set α) (v : V) (d : ℕ) : Prop :=
  v ∈ reverseLevels M tail E I d ∧ ∀ j < d, v ∉ reverseLevels M tail E I j

private theorem fundCircuit_subset_of_closure (M : Matroid α) {I X : Set α} {e : α}
    (hX : X ⊆ I) (he : e ∈ M.closure X) :
    M.fundCircuit e I ⊆ insert e X := by
  rw [Matroid.fundCircuit_eq_sInter (M.closure_mono hX he)]
  exact insert_subset_insert (sInter_subset_of_mem (by exact ⟨hX, he⟩))

/-- If a known candidate does not enter the following layer, none of its
fundamental dependencies belongs to the current layer. -/
theorem fundCircuit_outside (M : Matroid α) (tail : α → V) {E I : Set α}
    {x : α} {j : ℕ} (hx : x ∈ E)
    (hl : tail x ∉ reverseLevels M tail E I (j + 1)) :
    M.fundCircuit x I ⊆ insert x (outside tail I (reverseLevels M tail E I j)) := by
  apply fundCircuit_subset_of_closure M sdiff_subset
  by_contra hc
  exact hl (Or.inr ⟨x, hx, rfl, hc⟩)

/-- Addable arcs connect a tail directly to the sink. Otherwise, an arc can
point to any tail whose selected element belongs to its fundamental circuit. -/
def canDescend (M : Matroid α) (tail : α → V) (E I : Set α) (Z : Set V) (v : V) :
    Prop :=
  ∃ x ∈ E \ I, tail x = v ∧
    (x ∉ M.closure I ∨ ∃ y ∈ I, tail y ∈ Z ∧ y ∈ M.fundCircuit x I)

/-- The closure test is exactly one step in the compressed exchange graph.
The union with `Z` is necessary because an already reached tail can have
selected elements excluded from the current closure. -/
theorem reverseStep_eq_compressed (M : Matroid α) (tail : α → V) {E I : Set α}
    (hI : M.Indep I) (Z : Set V) :
    reverseStep M tail E I Z = Z ∪ {v | canDescend M tail E I Z v} := by
  ext v
  change (v ∈ Z ∨ ∃ x ∈ E, tail x = v ∧
    x ∉ M.closure (outside tail I Z)) ↔ _
  by_cases hv : v ∈ Z
  · simp [hv]
  simp only [mem_union, mem_ofPred_eq, hv, false_or]
  constructor
  · rintro ⟨x, hxE, htail, hx⟩
    have hxI : x ∉ I := fun hxi =>
      hx (M.inter_ground_subset_closure (outside tail I Z)
        ⟨⟨hxi, fun hxz => hv (htail ▸ (show tail x ∈ Z from hxz))⟩, hI.subset_ground hxi⟩)
    refine ⟨x, ⟨hxE, hxI⟩, htail, ?_⟩
    by_cases hxc : x ∈ M.closure I
    · right
      by_contra! hh
      have hC := hI.fundCircuit_isCircuit hxc hxI
      apply hx
      apply M.closure_mono _ (hC.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit x I))
      intro y hy
      rcases mem_insert_iff.1 (M.fundCircuit_subset_insert _ _ hy.1) with he | hyi
      · exact (hy.2 (by simpa using he)).elim
      exact ⟨hyi, fun hyz => hh y hyi hyz hy.1⟩
    · exact Or.inl hxc
  · rintro ⟨x, ⟨hxE, hxI⟩, htail, h⟩
    refine ⟨x, hxE, htail, fun hcl => ?_⟩
    rcases h with h | ⟨y, hyI, hyZ, hyC⟩
    · exact h (M.closure_mono (show outside tail I Z ⊆ I from sdiff_subset) hcl)
    · have hsub := fundCircuit_subset_of_closure M
        (show outside tail I Z ⊆ I from sdiff_subset) hcl
      rcases mem_insert_iff.1 (hsub hyC) with hxy | hyout
      · exact hxI (hxy ▸ hyI)
      · exact hyout.2 hyZ

/-- The recurrence form for the next layer agrees with walking toward the
compressed sink by a direct insertion or an exchange to a reached tail. -/
theorem reverseLevels_succ_eq_compressed (M : Matroid α) (tail : α → V) {E I : Set α}
    (hI : M.Indep I) (j : ℕ) :
    reverseLevels M tail E I (j + 1) = reverseLevels M tail E I j ∪
      {v | canDescend M tail E I (reverseLevels M tail E I j) v} :=
  reverseStep_eq_compressed M tail hI _

/-- The conditions needed in the closure step for a shortest compressed path
with `m` exchanges, followed by a final free insertion. The old reverse level
of the removed element is one less than that of the corresponding inserted
element. The final free insertion is immaterial to the closure argument. -/
structure ShortestExchange (M : Matroid α) (tail : α → V) (E I : Set α)
    (m : ℕ) (x y : Fin m → α) : Prop where
  candidate (i) : x i ∈ E
  unselected (i) : x i ∉ I
  selected (i) : y i ∈ I
  circuit (i) : y i ∈ M.fundCircuit (x i) I
  add_level (i) : ExactLevel M tail E I (tail (x i)) (m - (i : ℕ) + 1)
  remove_level (i) : ExactLevel M tail E I (tail (y i)) (m - (i : ℕ))

/-- The shortest exchange retains every old outside element in closure:
recover removed dependencies in path order. `J` may contain the final freely
inserted element as well, so only inclusions about its retained/inserted
elements are required. -/
theorem ShortestExchange.closure_outside {M : Matroid α} {tail : α → V}
    {E I J : Set α} {m : ℕ} {x y : Fin m → α}
    (h : ShortestExchange M tail E I m x y) (hI : M.Indep I)
    (hretain : I \ range y ⊆ J) (hadd : range x ⊆ J) (j : ℕ) :
    M.closure (outside tail I (reverseLevels M tail E I j)) ⊆
      M.closure (outside tail J (reverseLevels M tail E I j)) := by
  let Z := reverseLevels M tail E I j
  let C := M.closure (outside tail J Z)
  have hRecover : ∀ k : ℕ, ∀ i : Fin m, (i : ℕ) = k →
      tail (y i) ∉ Z → y i ∈ C := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i hi hout
      have hj : j < m - (i : ℕ) := by
        by_contra! hj'
        exact hout (reverseLevels_mono M tail E I hj' (h.remove_level i).1)
      have hxc : tail (x i) ∉ reverseLevels M tail E I (j + 1) :=
        (h.add_level i).2 _ (by omega)
      have hxZ : tail (x i) ∉ Z := fun hmem =>
        hxc (reverseLevels_mono M tail E I (Nat.le_succ j) hmem)
      have hCircuitZ := fundCircuit_outside M tail (h.candidate i) hxc
      have hCircuitI := M.fundCircuit_subset_insert (x i) I
      have hxx : x i ∈ M.closure I := by
        by_contra hnc
        exact hxc (Or.inr ⟨x i, h.candidate i, rfl,
          fun hh => hnc (M.closure_mono (show outside tail I Z ⊆ I from sdiff_subset) hh)⟩)
      have hCirc := hI.fundCircuit_isCircuit hxx (h.unselected i)
      apply M.closure_subset_closure_of_subset_closure
        (Y := outside tail J Z) (X := M.fundCircuit (x i) I \ {y i}) ?_
        (hCirc.mem_closure_sdiff_singleton_of_mem (h.circuit i))
      intro a ha
      rcases mem_insert_iff.1 (hCircuitZ ha.1) with rfl | haZ
      · exact M.inter_ground_subset_closure (outside tail J Z)
          ⟨⟨hadd ⟨i, rfl⟩, hxZ⟩, hCirc.subset_ground (M.mem_fundCircuit _ _)⟩
      have haI := haZ.1
      by_cases hr : a ∈ range y
      · obtain ⟨t, rfl⟩ := hr
        have hti : (t : ℕ) < (i : ℕ) := by
          by_contra! hh
          rcases lt_or_eq_of_le hh with hlt | heq
          · let j' := m - (t : ℕ)
            have hlt' : j' + 1 < m - (i : ℕ) + 1 := by dsimp [j']; omega
            have hz' := fundCircuit_outside M tail (h.candidate i)
              ((h.add_level i).2 _ hlt')
            rcases mem_insert_iff.1 (hz' ha.1) with hsame | hmem
            · exact h.unselected i (hsame ▸ h.selected t)
            · exact hmem.2 (h.remove_level t).1
          · exact ha.2 (by simp [show i = t from Fin.ext heq])
        exact ih t (by omega) t rfl haZ.2
      · exact M.inter_ground_subset_closure (outside tail J Z)
          ⟨⟨hretain ⟨haI, hr⟩, haZ.2⟩, hI.subset_ground haI⟩
  apply M.closure_subset_closure_of_subset_closure
  intro a ha
  by_cases hr : a ∈ range y
  · obtain ⟨i, rfl⟩ := hr
    exact hRecover i i rfl ha.2
  · exact M.inter_ground_subset_closure (outside tail J Z)
      ⟨⟨hretain ⟨ha.1, hr⟩, ha.2⟩, hI.subset_ground ha.1⟩

/-- A shortest group augmentation, even followed by deletion of optimistic
candidates, never decreases any reverse distance. -/
theorem ShortestExchange.reverseLevels_subset {M : Matroid α} {tail : α → V}
    {E E' I J : Set α} {m : ℕ} {x y : Fin m → α}
    (h : ShortestExchange M tail E I m x y) (hI : M.Indep I) (hE : E' ⊆ E)
    (hretain : I \ range y ⊆ J) (hadd : range x ⊆ J) (j : ℕ) :
    reverseLevels M tail E' J j ⊆ reverseLevels M tail E I j :=
  reverseLevels_compare M tail hE (h.closure_outside hI hretain hadd) j

end CutQueryComplexity.Cut48.DirectedGlobal
