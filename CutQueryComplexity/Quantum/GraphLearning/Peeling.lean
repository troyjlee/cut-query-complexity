import CutQueryComplexity.Quantum.GraphLearning.DegreeCost

/-! # Classical degree peeling after a fixed mask bank

All decisions below use only already acquired parity sketches. The sets of
tests used to certify successful peeling are determined by the true graph,
not by the random masks. The uniqueness proof permits a total exhaustive
decoder: choose a graph consistent with both the observations and the
certificate. No computational efficiency of the postprocessing is claimed.
-/
set_option autoImplicit false
namespace CutQueryComplexity.Quantum.GraphLearning
noncomputable section
open Finset
open scoped symmDiff Classical

variable {n k : ℕ}

def active (G : CapacityGraph (Fin n) 1) : Finset (Fin n) :=
  univ.filter fun v => (rowSupport G v).Nonempty

def residualRow (G : CapacityGraph (Fin n) 1) (U : Finset (Fin n)) (v : Fin n) :
    Finset (Fin n) := rowSupport G v ∩ U

def peel (G : CapacityGraph (Fin n) 1) (U : Finset (Fin n)) (d : ℕ) :
    Finset (Fin n) := U.filter fun v => d < (residualRow G U v).card

def finalSet (G : CapacityGraph (Fin n) 1) (U : Finset (Fin n)) :
    List ℕ → Finset (Fin n)
  | [] => U
  | d :: ds => finalSet G (peel G U d) ds

def activeTests (G : CapacityGraph (Fin n) 1) : Finset (Fin n × Finset (Fin n)) :=
  (active G).image fun v => (v, rowSupport G v)

def stageCandidates (U : Finset (Fin n)) (d : ℕ) :
    Finset (Fin n × Finset (Fin n)) :=
  (U ×ˢ U.powerset).filter fun q => q.1 ∉ q.2 ∧ q.2.card ≤ d

def stageTests (G : CapacityGraph (Fin n) 1) (U : Finset (Fin n)) (d : ℕ) :
    Finset (Fin n × Finset (Fin n)) :=
  ((stageCandidates U d).filter fun q => residualRow G U q.1 ≠ q.2).image
    fun q => (q.1, residualRow G U q.1 ∆ q.2)

def peelTests (G : CapacityGraph (Fin n) 1) (U : Finset (Fin n)) :
    List ℕ → Finset (Fin n × Finset (Fin n))
  | [] => ∅
  | d :: ds => stageTests G U d ∪ peelTests G (peel G U d) ds

def sparseTests (G : CapacityGraph (Fin n) 1) (ds : List ℕ) :
    Finset (Fin n × Finset (Fin n)) :=
  activeTests G ∪ peelTests G (active G) ds

def Covers (masks : Fin k → Finset (Fin n)) (F : Finset (Fin n × Finset (Fin n))) : Prop :=
  ∀ q ∈ F, ∃ i, hits q.1 q.2 (masks i)

def ExteriorEq (G H : CapacityGraph (Fin n) 1) (U : Finset (Fin n)) : Prop :=
  ∀ v ∉ U, rowSupport G v = rowSupport H v

theorem activeTests_valid (G : CapacityGraph (Fin n) 1) :
    ∀ q ∈ activeTests G, q.2.Nonempty ∧ q.1 ∉ q.2 := by
  intro q hq
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hq
  exact ⟨(mem_filter.mp hv).2, not_mem_own_support G v⟩

theorem stageTests_valid (G : CapacityGraph (Fin n) 1) (U : Finset (Fin n)) (d : ℕ) :
    ∀ q ∈ stageTests G U d, q.2.Nonempty ∧ q.1 ∉ q.2 := by
  intro q hq
  obtain ⟨⟨v,R⟩, hw, rfl⟩ := mem_image.mp hq
  have hR := (mem_filter.mp (mem_filter.mp hw).1).2.1
  refine ⟨symmDiff_nonempty.mpr (mem_filter.mp hw).2, ?_⟩
  simp [mem_symmDiff, residualRow, G.diag, hR]

theorem peelTests_valid (G : CapacityGraph (Fin n) 1) (U : Finset (Fin n))
    (ds : List ℕ) : ∀ q ∈ peelTests G U ds, q.2.Nonempty ∧ q.1 ∉ q.2 := by
  induction ds generalizing U with
  | nil => simp [peelTests]
  | cons d ds ih =>
    intro q hq
    rcases mem_union.mp hq with h | h
    · exact stageTests_valid G U d q h
    · exact ih _ q h

theorem sparseTests_valid (G : CapacityGraph (Fin n) 1) (ds : List ℕ) :
    ∀ q ∈ sparseTests G ds, q.2.Nonempty ∧ q.1 ∉ q.2 := by
  intro q hq
  rcases mem_union.mp hq with h | h
  · exact activeTests_valid G q h
  · exact peelTests_valid G _ ds q h

theorem covers_subset {masks : Fin k → Finset (Fin n)}
    {F E : Finset (Fin n × Finset (Fin n))} (h : Covers masks F) (hE : E ⊆ F) :
    Covers masks E := fun q hq => h q (hE hq)

private theorem active_subset_of_covers (masks : Fin k → Finset (Fin n))
    (G H : CapacityGraph (Fin n) 1) (hc : Covers masks (activeTests G))
    (he : bankRead G masks = bankRead H masks) : active G ⊆ active H := by
  intro v hv
  have ht : (v, rowSupport G v) ∈ activeTests G := mem_image.mpr ⟨v, hv, rfl⟩
  obtain ⟨i, hi⟩ := hc _ ht
  have hobs := congrArg Fin.val (congrFun (congrFun he i) v)
  change (parityRead G (masks i) v).val = (parityRead H (masks i) v).val at hobs
  rw [parityRead_support G v _ hi.1, parityRead_support H v _ hi.1, hi.2] at hobs
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  by_contra hn
  have h0 := not_nonempty_iff_eq_empty.mp hn
  simp [h0] at hobs

theorem active_exterior (G H : CapacityGraph (Fin n) 1)
    (h : active G = active H) : ExteriorEq G H (active G) := by
  intro v hv
  have hv' : v ∉ active H := h ▸ hv
  have hg : rowSupport G v = ∅ := by simpa [active, not_nonempty_iff_eq_empty] using hv
  have hh : rowSupport H v = ∅ := by simpa [active, not_nonempty_iff_eq_empty] using hv'
  rw [hg, hh]

private theorem exterior_sdiff (G H : CapacityGraph (Fin n) 1) (U : Finset (Fin n))
    (h : ExteriorEq G H U) (v : Fin n) :
    rowSupport G v \ U = rowSupport H v \ U := by
  ext u
  by_cases hu : u ∈ U
  · simp [hu]
  · have he := congrArg (fun S : Finset (Fin n) => v ∈ S) (h u hu)
    simp only [mem_rowSupport] at he
    rw [G.symm u v, H.symm u v] at he
    simp [hu, he]

private theorem residual_parities_eq (masks : Fin k → Finset (Fin n))
    (G H : CapacityGraph (Fin n) 1) (U : Finset (Fin n))
    (he : bankRead G masks = bankRead H masks) (h : ExteriorEq G H U)
    (v : Fin n) (i : Fin k) (hv : v ∉ masks i) :
    ((residualRow G U v) ∩ masks i).card % 2 =
      ((residualRow H U v) ∩ masks i).card % 2 := by
  have hobs := congrArg Fin.val (congrFun (congrFun he i) v)
  change (parityRead G (masks i) v).val = (parityRead H (masks i) v).val at hobs
  rw [parityRead_support G v _ hv, parityRead_support H v _ hv] at hobs
  have hsd : (rowSupport G v ∩ masks i) \ U =
      (rowSupport H v ∩ masks i) \ U := by
    ext u
    have hh := congrArg (fun S : Finset (Fin n) => u ∈ S) (exterior_sdiff G H U h v)
    simp only [mem_sdiff] at hh
    simp only [mem_sdiff, mem_inter]
    tauto
  have h1 := card_sdiff_add_card_inter (rowSupport G v ∩ masks i) U
  have h2 := card_sdiff_add_card_inter (rowSupport H v ∩ masks i) U
  rw [hsd] at h1
  unfold residualRow
  rw [inter_right_comm (rowSupport G v) U (masks i),
    inter_right_comm (rowSupport H v) U (masks i)]
  omega

/-- A certified row rejects every different candidate with small residual degree,
even when the true residual row itself has large degree. -/
theorem certified_small_row (masks : Fin k → Finset (Fin n))
    (G H : CapacityGraph (Fin n) 1) (U : Finset (Fin n)) (d : ℕ)
    (hc : Covers masks (stageTests G U d)) (he : bankRead G masks = bankRead H masks)
    (h : ExteriorEq G H U) (v : Fin n) (hv : v ∈ U)
    (hsmall : (residualRow H U v).card ≤ d) :
    residualRow G U v = residualRow H U v := by
  by_contra hne
  let R := residualRow H U v
  have hsub : R ⊆ U := inter_subset_right
  have hnot : v ∉ R := by simp [R, residualRow, H.diag]
  have hcan : (v,R) ∈ stageCandidates U d := by
    simp [stageCandidates, hv, mem_powerset, hsub, hnot, R, hsmall]
  have ht : (v, residualRow G U v ∆ R) ∈ stageTests G U d :=
    mem_image.mpr ⟨(v,R), mem_filter.mpr ⟨hcan,hne⟩, rfl⟩
  obtain ⟨i, hi⟩ := hc _ ht
  have hpar := residual_parities_eq masks G H U he h v i hi.1
  exact (symmDiff_inter_card_parity (residualRow G U v) R (masks i) hi.2) hpar

theorem certified_peel (masks : Fin k → Finset (Fin n))
    (G H : CapacityGraph (Fin n) 1) (U : Finset (Fin n)) (d : ℕ)
    (hcG : Covers masks (stageTests G U d)) (hcH : Covers masks (stageTests H U d))
    (he : bankRead G masks = bankRead H masks) (h : ExteriorEq G H U) :
    peel G U d = peel H U d ∧ ExteriorEq G H (peel G U d) := by
  have hs : ∀ v ∈ U, (residualRow G U v).card ≤ d ↔ (residualRow H U v).card ≤ d := by
    intro v hv
    constructor
    · intro hsmall
      have h' := certified_small_row masks H G U d hcH he.symm
        (fun v hv => (h v hv).symm) v hv hsmall
      rwa [h']
    · intro hsmall
      have h' := certified_small_row masks G H U d hcG he h v hv hsmall
      rwa [h']
  refine ⟨?_, ?_⟩
  · ext v
    by_cases hv : v ∈ U
    · simp only [peel, mem_filter, hv, true_and]
      exact lt_iff_lt_of_le_iff_le (hs v hv)
    · simp [peel, hv]
  · intro v hv
    by_cases hvU : v ∈ U
    · have hsmall : (residualRow G U v).card ≤ d := by
        simpa [peel, hvU, not_lt] using hv
      have heq := certified_small_row masks G H U d hcG he h v hvU ((hs v hvU).mp hsmall)
      have hd := exterior_sdiff G H U h v
      ext u
      by_cases hu : u ∈ U
      · have hh := congrArg (fun S : Finset (Fin n) => u ∈ S) heq
        simpa [residualRow, hu] using hh
      · have hh := congrArg (fun S : Finset (Fin n) => u ∈ S) hd
        simpa [hu] using hh
    · exact h v hvU

theorem certified_all_stages (masks : Fin k → Finset (Fin n))
    (G H : CapacityGraph (Fin n) 1) (U : Finset (Fin n)) (ds : List ℕ)
    (hcG : Covers masks (peelTests G U ds)) (hcH : Covers masks (peelTests H U ds))
    (he : bankRead G masks = bankRead H masks) (h : ExteriorEq G H U) :
    finalSet G U ds = finalSet H U ds ∧ ExteriorEq G H (finalSet G U ds) := by
  induction ds generalizing U with
  | nil => exact ⟨rfl,h⟩
  | cons d ds ih =>
    have ⟨hp, hext⟩ := certified_peel masks G H U d
      (covers_subset hcG subset_union_left) (covers_subset hcH subset_union_left) he h
    have hG' := covers_subset hcG subset_union_right
    have hH' : Covers masks (peelTests H (peel G U d) ds) := by
      rw [hp]
      exact covers_subset hcH subset_union_right
    have h' := ih (peel G U d) hG' hH' hext
    simpa only [finalSet, ← hp] using h'

/-- If both graphs pass the fixed-bank certificate and have no vertices left
after the public schedule, the observations determine the actual graph. -/
theorem sparse_bank_unique (masks : Fin k → Finset (Fin n))
    (G H : CapacityGraph (Fin n) 1) (ds : List ℕ)
    (hcG : Covers masks (sparseTests G ds)) (hcH : Covers masks (sparseTests H ds))
    (he : bankRead G masks = bankRead H masks)
    (hf : finalSet G (active G) ds = ∅) : G = H := by
  have hact : active G = active H := Subset.antisymm
    (active_subset_of_covers masks G H (covers_subset hcG subset_union_left) he)
    (active_subset_of_covers masks H G (covers_subset hcH subset_union_left) he.symm)
  have h' : Covers masks (peelTests H (active G) ds) := by
    rw [hact]
    exact covers_subset hcH subset_union_right
  have hfin := (certified_all_stages masks G H (active G) ds
    (covers_subset hcG subset_union_right) h' he (active_exterior G H hact)).2
  rw [hf] at hfin
  apply CapacityGraph.ext
  funext v u
  have hs := congrArg (fun S : Finset (Fin n) => u ∈ S) (hfin v (by simp))
  simp only [mem_rowSupport] at hs
  have hg : (G.w v u).val < 2 := (G.w v u).isLt
  have hh : (H.w v u).val < 2 := (H.w v u).isLt
  by_cases hz : G.w v u = 0
  · have h0 : H.w v u = 0 := by by_contra hn; exact (hs.mpr hn) hz
    rw [hz,h0]
  · have hn := hs.mp hz
    have hg0 : (G.w v u).val ≠ 0 := fun he' => hz (Fin.ext he')
    have hh0 : (H.w v u).val ≠ 0 := fun he' => hn (Fin.ext he')
    apply Fin.ext
    omega

#print axioms sparse_bank_unique

end
end CutQueryComplexity.Quantum.GraphLearning
