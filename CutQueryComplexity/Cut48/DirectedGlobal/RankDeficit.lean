import CutQueryComplexity.Cut48.DirectedGlobal.ReverseLevels
import Mathlib.Combinatorics.Matroid.Rank.ENat

/-!
# Rank deficit for optimistic reverse levels

This module proves the telescoping estimate on the length of a shortest
available augmentation. It is independent of any equality between the ranks of
the true and optimistic ground sets. Query simulation and charging are separate.
-/

namespace CutQueryComplexity.Cut48.DirectedGlobal

open Set
open scoped BigOperators

variable {α V : Type*} [Finite α] [Finite V]

/-- The cardinality of a fiber of the tail map within the selected set. -/
noncomputable def fiberSize (tail : α → V) (I : Set α) (v : V) : ℕ :=
  (I ∩ tail ⁻¹' {v}).ncard

/-- The partition into tail groups is counted exactly. -/
theorem ncard_inside_eq_sum (tail : α → V) (B : Set α) (Z : Set V) :
    (B ∩ tail ⁻¹' Z).ncard = ∑ v ∈ (Set.toFinite Z).toFinset, fiberSize tail B v := by
  classical
  let b := (Set.toFinite B).toFinset
  let z := (Set.toFinite Z).toFinset
  have hfil (X : Set V) :
      (↑(b.filter (fun x => tail x ∈ X)) : Set α) = B ∩ tail ⁻¹' X := by
    ext x
    simp [b]
  calc
    (B ∩ tail ⁻¹' Z).ncard = (b.filter fun x => tail x ∈ Z).card := by
      rw [← hfil Z, Set.ncard_coe_finset]
    _ = ∑ v ∈ z, (b.filter fun x => tail x = v).card := by
      simpa [z] using (Finset.sum_card_fiberwise_eq_card_filter b z tail).symm
    _ = ∑ v ∈ z, fiberSize tail B v := by
      apply Finset.sum_congr rfl
      intro v _
      rw [fiberSize, ← hfil {v}, Set.ncard_coe_finset]
      simp

/-- An independent set in the closure of a finite set is no larger than that
set. -/
private theorem ncard_le_of_subset_closure {M : Matroid α} {A B : Set α}
    (hA : M.Indep A) (hAB : A ⊆ M.closure B) : A.ncard ≤ B.ncard := by
  have h := hA.encard_le_eRk_of_subset hAB
  rw [M.eRk_closure_eq] at h
  apply ENat.natCast_le_natCast.mp
  rw [(Set.toFinite A).cast_ncard_eq, (Set.toFinite B).cast_ncard_eq]
  exact h.trans (M.eRk_le_encard B)

/-- A shared-capacity comparison at adjacent reverse levels: the actual
independent set's inside fibers are bounded by the saturated inside fibers of
the old set, while its outside elements are contained in the old closure. -/
theorem rank_step (M : Matroid α) (tail : α → V) {E I A : Set α} {q : ℕ}
    (hAE : A ⊆ E) (hA : M.Indep A)
    (hcap : ∀ v, fiberSize tail A v ≤ q) (j : ℕ)
    (hsat : ∀ v ∈ reverseLevels M tail E I (j + 1), fiberSize tail I v = q) :
    A.ncard ≤ (I ∩ tail ⁻¹' reverseLevels M tail E I (j + 1)).ncard +
      (outside tail I (reverseLevels M tail E I j)).ncard := by
  classical
  let Z := reverseLevels M tail E I j
  let W := reverseLevels M tail E I (j + 1)
  have hinside : (A ∩ tail ⁻¹' W).ncard ≤ (I ∩ tail ⁻¹' W).ncard := by
    rw [ncard_inside_eq_sum, ncard_inside_eq_sum]
    apply Finset.sum_le_sum
    intro v hv
    rw [hsat v ((Set.Finite.mem_toFinset _).1 hv)]
    exact hcap v
  have hO : outside tail A W ⊆ M.closure (outside tail I Z) := by
    intro x hx
    by_contra hxc
    exact hx.2 (Or.inr ⟨x, hAE hx.1, rfl, hxc⟩)
  have hOutside := ncard_le_of_subset_closure
    (hA.subset (show outside tail A W ⊆ A from sdiff_subset)) hO
  rw [← Set.ncard_inter_add_ncard_sdiff_eq_ncard A (tail ⁻¹' W)]
  exact Nat.add_le_add hinside hOutside

/-- The reverse-level rank-deficit estimate: if each reached tail through
level `L` is saturated, `L * (|A| - |I|) ≤ |I|`. The reference set `A` may
be a maximum actual independent set, but it need not maximize on `E`. -/
theorem mul_deficit_le (M : Matroid α) (tail : α → V) {E I A : Set α} {q L : ℕ}
    (hAE : A ⊆ E) (hA : M.Indep A)
    (hcap : ∀ v, fiberSize tail A v ≤ q)
    (hsat : ∀ v ∈ reverseLevels M tail E I L, fiberSize tail I v = q) :
    L * (A.ncard - I.ncard) ≤ I.ncard := by
  have htel : L * (A.ncard - I.ncard) ≤
      (I ∩ tail ⁻¹' reverseLevels M tail E I L).ncard := by
    induction L with
    | zero => simp
    | succ j ih =>
      have hsPrior : ∀ v ∈ reverseLevels M tail E I j, fiberSize tail I v = q :=
        fun v hv => hsat v (reverseLevels_mono M tail E I (Nat.le_succ j) hv)
      have prior := ih hsPrior
      have hstep := rank_step M tail hAE hA hcap j hsat
      have hpartition := Set.ncard_inter_add_ncard_sdiff_eq_ncard I
        (tail ⁻¹' reverseLevels M tail E I j)
      change (I ∩ tail ⁻¹' reverseLevels M tail E I j).ncard +
        (outside tail I (reverseLevels M tail E I j)).ncard = I.ncard at hpartition
      have hmono : (I ∩ tail ⁻¹' reverseLevels M tail E I j).ncard ≤
          (I ∩ tail ⁻¹' reverseLevels M tail E I (j + 1)).ncard :=
        Set.ncard_le_ncard (fun _ hx => ⟨hx.1, reverseLevels_mono M tail E I (Nat.le_succ j) hx.2⟩)
      rw [Nat.succ_mul]
      omega
  exact htel.trans (Set.ncard_le_ncard inter_subset_left)

/-- If no deficient tail is reached by level `L`, the same deficit bound
applies. Taking `L` one below the first accessible deficient level yields
the shortest-augmentation length estimate. -/
theorem mul_deficit_le_of_no_deficient (M : Matroid α) (tail : α → V)
    {E I A : Set α} {q L r : ℕ} (hAE : A ⊆ E) (hA : M.Indep A)
    (hcapA : ∀ v, fiberSize tail A v ≤ q) (hcapI : ∀ v, fiberSize tail I v ≤ q)
    (hL : ∀ v ∈ reverseLevels M tail E I L, ¬ fiberSize tail I v < q)
    (hr : I.ncard ≤ r) :
    L * (A.ncard - I.ncard) ≤ r :=
  (mul_deficit_le M tail hAE hA hcapA
    (fun v hv => Nat.le_antisymm (hcapI v) (Nat.le_of_not_gt (hL v hv)))).trans hr

end CutQueryComplexity.Cut48.DirectedGlobal
