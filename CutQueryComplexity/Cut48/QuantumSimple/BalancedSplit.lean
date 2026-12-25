import CutQueryComplexity.Cut48.QuantumSimple.Minority
import Mathlib.Order.Partition.Finpartition

/-!
# Common balanced-split partition of a public shore family

Recursively split only when some candidate has both color classes of size
at least r in the current part. The selected cuts witness every separation.
This is offline in the cut-query model, with no running-time claim.
-/

namespace CutQueryComplexity.Cut48.QuantumSimple

open Finset
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

private def mergeFinpartitions {A B : Finset V}
    (P : Finpartition A) (Q : Finpartition B) (h : Disjoint A B) : Finpartition (A ∪ B) where
  parts := P.parts ∪ Q.parts
  supIndep := P.supIndep.union Q.supIndep (by simpa only [P.sup_parts, Q.sup_parts] using h)
  sup_parts := by rw [sup_union, P.sup_parts, Q.sup_parts]; rfl
  bot_notMem := by
    intro hb
    exact (mem_union.mp hb).elim P.bot_notMem Q.bot_notMem

/-- A balanced-split refinement exists, with fewer than n/r witness cuts
when the original ground set has at least r vertices. Duplicate witnesses
are discarded. -/
theorem exists_balanced_split_partition (family : Finset (Finset V))
    (r : ℕ) (hr : 0 < r) (W : Finset V) :
    ∃ (P : Finpartition W) (C : Finset (Finset V)),
      C ⊆ family ∧
      C.card * r + r ≤ max r W.card ∧
      (∀ U ∈ P.parts, ∀ S ∈ family, (U ∩ S).card < r ∨ (U \ S).card < r) ∧
      (∀ U ∈ P.parts, ∀ Z ∈ P.parts, U ≠ Z → ∀ u ∈ U, ∀ v ∈ Z,
        ∃ S ∈ C, ¬ (u ∈ S ↔ v ∈ S)) := by
  refine Finset.strongInductionOn W ?_
  intro W ih
  by_cases hsplit : ∃ S ∈ family, r ≤ (W ∩ S).card ∧ r ≤ (W \ S).card
  · obtain ⟨S, hS, ha, hb⟩ := hsplit
    let A := W ∩ S
    let B := W \ S
    have hA : A ⊆ W := inter_subset_left
    have hB : B ⊆ W := sdiff_subset
    have hdu : Disjoint A B := by
      refine disjoint_left.mpr ?_
      intro x hxA hxB
      exact (mem_sdiff.mp hxB).2 (mem_inter.mp hxA).2
    have hcov : A ∪ B = W := by
      ext x
      simp only [A, B, mem_union, mem_inter, mem_sdiff]
      tauto
    have hca : r ≤ A.card := ha
    have hcb : r ≤ B.card := hb
    have hneA : A.Nonempty := card_pos.mp (hr.trans_le hca)
    have hneB : B.Nonempty := card_pos.mp (hr.trans_le hcb)
    have hsA : A ⊂ W := by
      rw [ssubset_iff_subset_ne]
      refine ⟨hA, ?_⟩
      intro hh
      obtain ⟨x, hx⟩ := hneB
      exact (disjoint_left.mp hdu) (hh ▸ hB hx) hx
    have hsB : B ⊂ W := by
      rw [ssubset_iff_subset_ne]
      refine ⟨hB, ?_⟩
      intro hh
      obtain ⟨x, hx⟩ := hneA
      exact (disjoint_left.mp hdu) hx (hh ▸ hA hx)
    obtain ⟨L, CL, hCL, hNL, hsmallL, hsepL⟩ := ih A hsA
    obtain ⟨R, CR, hCR, hNR, hsmallR, hsepR⟩ := ih B hsB
    let P := (mergeFinpartitions L R hdu).copy hcov
    let C := insert S (CL ∪ CR)
    refine ⟨P, C, ?_, ?_, ?_, ?_⟩
    · intro T hT
      rcases mem_insert.mp hT with h | h
      · simpa [h] using hS
      · exact (mem_union.mp h).elim (fun hT => hCL hT) (fun hT => hCR hT)
    · have hc : C.card ≤ CL.card + CR.card + 1 := (card_insert_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) 1)
      have hc' := Nat.mul_le_mul_right r hc
      have hsum : A.card + B.card = W.card := (card_union_of_disjoint hdu).symm.trans
        (congrArg Finset.card hcov)
      rw [max_eq_right hca] at hNL
      rw [max_eq_right hcb] at hNR
      simp only [Nat.add_mul, Nat.one_mul] at hc'
      omega
    · intro U hU T hT
      change U ∈ L.parts ∪ R.parts at hU
      rcases mem_union.mp hU with hU | hU
      · exact hsmallL U hU T hT
      · exact hsmallR U hU T hT
    · intro U hU Z hZ hne u hu v hv
      change U ∈ L.parts ∪ R.parts at hU
      change Z ∈ L.parts ∪ R.parts at hZ
      rcases mem_union.mp hU with hU | hU <;> rcases mem_union.mp hZ with hZ | hZ
      · obtain ⟨T, hT, h⟩ := hsepL U hU Z hZ hne u hu v hv
        exact ⟨T, mem_insert_of_mem (mem_union.mpr (Or.inl hT)), h⟩
      · have hus : u ∈ S := (mem_inter.mp (L.subset hU hu)).2
        have hvs : v ∉ S := (mem_sdiff.mp (R.subset hZ hv)).2
        exact ⟨S, mem_insert_self _ _, fun he => hvs (he.mp hus)⟩
      · have hus : u ∉ S := (mem_sdiff.mp (R.subset hU hu)).2
        have hvs : v ∈ S := (mem_inter.mp (L.subset hZ hv)).2
        exact ⟨S, mem_insert_self _ _, fun he => hus (he.mpr hvs)⟩
      · obtain ⟨T, hT, h⟩ := hsepR U hU Z hZ hne u hu v hv
        exact ⟨T, mem_insert_of_mem (mem_union.mpr (Or.inr hT)), h⟩
  · refine ⟨⊤, ∅, by simp, ?_, ?_, ?_⟩
    · simp
    · intro U hU S hS
      have hUW : U = W := mem_singleton.mp (Finpartition.parts_top_subset W hU)
      subst U
      by_cases h : (W ∩ S).card < r
      · exact Or.inl h
      · exact Or.inr (lt_of_not_ge fun h' => hsplit ⟨S, hS, le_of_not_gt h, h'⟩)
    · intro U hU Z hZ hne
      have hUW : U = W := mem_singleton.mp (Finpartition.parts_top_subset W hU)
      have hZW : Z = W := mem_singleton.mp (Finpartition.parts_top_subset W hZ)
      exact False.elim (hne (hUW.trans hZW.symm))

/-- A common partition map and its witness cuts, in the interface used
by the minority and edge-acquisition lemmas. -/
theorem exists_balanced_split_map (family : Finset (Finset V)) (r : ℕ) (hr : 0 < r) :
    ∃ (part : V → Finset V) (C : Finset (Finset V)),
      C ⊆ family ∧ C.card * r + r ≤ max r (Fintype.card V) ∧
      (∀ S ∈ family, ∀ p,
        (S ∩ cell part p).card < r ∨ (Sᶜ ∩ cell part p).card < r) ∧
      (∀ u v, part u ≠ part v → ∃ S ∈ C, ¬ (u ∈ S ↔ v ∈ S)) := by
  obtain ⟨P, C, hC, hbudget, hsmall, hsep⟩ :=
    exists_balanced_split_partition family r hr (univ : Finset V)
  refine ⟨P.part, C, hC, by simpa using hbudget, ?_, ?_⟩
  · intro S hS p
    by_cases hn : (cell P.part p).Nonempty
    · obtain ⟨v, hv⟩ := hn
      have hvp := mem_cell.mp hv
      have hp : p ∈ P.parts := hvp ▸ P.part_mem.mpr (mem_univ v)
      have he : cell P.part p = p := by
        ext u
        rw [mem_cell, ← hvp]
        exact (P.mem_part_iff_part_eq_part (mem_univ u) (mem_univ v)).symm
      have hcomp : p \ S = Sᶜ ∩ p := by
        ext u
        simp [and_comm]
      rw [he]
      simpa [inter_comm, hcomp] using hsmall p hp S hS
    · rw [not_nonempty_iff_eq_empty.mp hn]
      simp [hr]
  · intro u v hne
    exact hsep _ (P.part_mem.mpr (mem_univ u)) _ (P.part_mem.mpr (mem_univ v)) hne
      u (P.mem_part_self.mpr (mem_univ u)) v (P.mem_part_self.mpr (mem_univ v))

end

end CutQueryComplexity.Cut48.QuantumSimple
