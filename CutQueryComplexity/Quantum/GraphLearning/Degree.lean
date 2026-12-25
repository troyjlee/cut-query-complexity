import CutQueryComplexity.Quantum.GraphLearning.Bank
import CutQueryComplexity.Quantum.GraphLearning.MaskBank

/-! # Exact maximum-degree-bounded graph learning

The public mask family only has to hit nonempty disagreement supports of size
at most twice the promised degree. The physical bank from Bank.lean and a
finite decoder then give exact graph reconstruction, not just a sketch.
-/
set_option autoImplicit false
namespace CutQueryComplexity.Quantum.GraphLearning
noncomputable section
open QuantumQueryComplexity
open Finset
open scoped symmDiff Classical

def rowSupport {n : ℕ} (G : CapacityGraph (Fin n) 1) (v : Fin n) : Finset (Fin n) :=
  univ.filter fun u => G.w v u ≠ 0

def DegreeBound {n : ℕ} (G : CapacityGraph (Fin n) 1) (d : ℕ) : Prop :=
  ∀ v, (rowSupport G v).card ≤ d

@[simp] theorem mem_rowSupport {n : ℕ} (G : CapacityGraph (Fin n) 1) (v u : Fin n) :
    u ∈ rowSupport G v ↔ G.w v u ≠ 0 := by simp [rowSupport]

@[simp] theorem not_mem_own_support {n : ℕ} (G : CapacityGraph (Fin n) 1) (v : Fin n) :
    v ∉ rowSupport G v := by simp [G.diag]

theorem parityRead_support {n : ℕ} (G : CapacityGraph (Fin n) 1)
    (v : Fin n) (T : Finset (Fin n)) (hv : v ∉ T) :
    (parityRead G T v).val = ((rowSupport G v) ∩ T).card % 2 := by
  rw [parityRead_outside G T hv]
  have hs : (∑ u ∈ T, (G.w v u).val) = ((rowSupport G v) ∩ T).card := by
    rw [card_eq_sum_ones]
    have he : rowSupport G v ∩ T = T.filter (fun u => G.w v u ≠ 0) := by
      ext u; simp [and_comm]
    rw [he, sum_filter]
    apply sum_congr rfl
    intro u _
    have h : (G.w v u).val < 2 := (G.w v u).isLt
    by_cases hz : G.w v u = 0
    · simp [hz]
    · have hv' : (G.w v u).val ≠ 0 := fun he' => hz (Fin.ext he')
      simp [hz, show (G.w v u).val = 1 by omega]
  rw [hs]

theorem symmDiff_inter_card_parity {n : ℕ} (S H T : Finset (Fin n)) :
    ((S ∆ H) ∩ T).card % 2 = 1 →
      (S ∩ T).card % 2 ≠ (H ∩ T).card % 2 := by
  intro h
  have hset : (S ∆ H) ∩ T = (S ∩ T) ∆ (H ∩ T) := by
    ext u
    simp only [mem_inter, mem_symmDiff]
    tauto
  rw [hset, Finset.symmDiff_def, card_union_of_disjoint (by
    exact disjoint_left.mpr fun x hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1)] at h
  have h1 := card_sdiff_add_card_inter (S ∩ T) (H ∩ T)
  have h2 := card_sdiff_add_card_inter (H ∩ T) (S ∩ T)
  rw [inter_comm (H ∩ T) (S ∩ T)] at h2
  omega

def degreeTests (n d : ℕ) : Finset (Fin n × Finset (Fin n)) :=
  univ.filter fun q => q.2.Nonempty ∧ q.1 ∉ q.2 ∧ q.2.card ≤ 2 * d

def degreeBudget (n d : ℕ) : ℕ :=
  18 * Nat.clog 2 ((degreeTests n d).card + 1)

/-- The bank distinguishes every two graphs of the promised degree. -/
theorem bankRead_injective_of_hits {n d k : ℕ} (masks : Fin k → Finset (Fin n))
    (hm : ∀ q ∈ degreeTests n d, ∃ i, hits q.1 q.2 (masks i))
    {G H : CapacityGraph (Fin n) 1} (hG : DegreeBound G d) (hH : DegreeBound H d)
    (he : bankRead G masks = bankRead H masks) : G = H := by
  apply CapacityGraph.ext
  funext v u
  by_contra h
  let S := rowSupport G v
  let R := rowSupport H v
  have hd : (S ∆ R).Nonempty := by
    apply symmDiff_nonempty.mpr
    intro hs
    have hmem : G.w v u ≠ 0 ↔ H.w v u ≠ 0 := by
      rw [← mem_rowSupport, ← mem_rowSupport]
      change u ∈ S ↔ u ∈ R
      rw [hs]
    have hg : (G.w v u).val < 2 := (G.w v u).isLt
    have hh : (H.w v u).val < 2 := (H.w v u).isLt
    apply h
    apply Fin.ext
    by_cases hz : G.w v u = 0
    · have hh0 : H.w v u = 0 := by by_contra hn; exact (hmem.mpr hn) hz
      simp [hz, hh0]
    · have hn := hmem.mp hz
      have hg0 : (G.w v u).val ≠ 0 := fun he' => hz (Fin.ext he')
      have hh0 : (H.w v u).val ≠ 0 := fun he' => hn (Fin.ext he')
      omega
  have hv : v ∉ S ∆ R := by simp [S, R, mem_symmDiff, G.diag, H.diag]
  have hc : (S ∆ R).card ≤ 2 * d := by
    have h1 := card_le_card (symmDiff_subset_union (s := S) (t := R))
    have h2 := card_union_le S R
    have h3 := hG v
    have h4 := hH v
    change S.card ≤ d at h3
    change R.card ≤ d at h4
    omega
  have ht : (v, S ∆ R) ∈ degreeTests n d := by
    simp [degreeTests, hd, hv, hc]
  obtain ⟨i, hi⟩ := hm _ ht
  have hpar := symmDiff_inter_card_parity S R (masks i) hi.2
  have hobs := congrArg Fin.val (congrFun (congrFun he i) v)
  change (parityRead G (masks i) v).val = (parityRead H (masks i) v).val at hobs
  rw [parityRead_support G v _ hi.1, parityRead_support H v _ hi.1] at hobs
  exact hpar hobs

theorem exists_degree_masks (n d : ℕ) :
    ∃ (k : ℕ) (masks : Fin k → Finset (Fin n)), 6 * k ≤ degreeBudget n d ∧
      ∀ q ∈ degreeTests n d, ∃ i, hits q.1 q.2 (masks i) := by
  classical
  have hvalid : ∀ q ∈ degreeTests n d, q.2.Nonempty ∧ q.1 ∉ q.2 := by
    intro q hq
    have := (mem_filter.mp hq).2
    exact ⟨this.1, this.2.1⟩
  let r := Nat.clog 2 ((degreeTests n d).card + 1)
  have hr : (degreeTests n d).card < 2 ^ r :=
    (Nat.lt_succ_self _).trans_le (Nat.le_pow_clog (by decide) _)
  obtain ⟨L, hL, hcover⟩ := exists_cover_list (degreeTests n d) hvalid r hr
  refine ⟨L.length, L.get, ?_, ?_⟩
  · unfold degreeBudget
    change 6 * L.length ≤ 18 * r
    omega
  · intro q hq
    obtain ⟨T, hT, hhit⟩ := hcover q hq
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hT
    exact ⟨i, hi ▸ hhit⟩

/-- A total choice decoder, whose only promise is the public degree bound. -/
def degreeDecode {n k : ℕ} (d : ℕ) (masks : Fin k → Finset (Fin n))
    (y : BankAnswer n k) : CapacityGraph (Fin n) 1 :=
  if h : ∃ G : CapacityGraph (Fin n) 1, DegreeBound G d ∧ bankRead G masks = y
  then Classical.choose h
  else ⟨fun _ _ => 0, by simp, by simp⟩

theorem degreeDecode_correct {n d k : ℕ} (masks : Fin k → Finset (Fin n))
    (hm : ∀ q ∈ degreeTests n d, ∃ i, hits q.1 q.2 (masks i))
    (G : CapacityGraph (Fin n) 1) (hG : DegreeBound G d) :
    degreeDecode d masks (bankRead G masks) = G := by
  unfold degreeDecode
  rw [dite_eq_left ⟨G, hG, rfl⟩]
  have h := Classical.choose_spec (show ∃ H : CapacityGraph (Fin n) 1,
    DegreeBound H d ∧ bankRead H masks = bankRead G masks from ⟨G, hG, rfl⟩)
  exact bankRead_injective_of_hits masks hm h.1 hG h.2

/-- End-to-end exact graph learning on every graph obeying the degree promise.
Every query is physically implemented in the native finite-answer model. -/
theorem exact_degree_learning (n d : ℕ) :
    ∃ (k : ℕ) (T : CutQAlg n 1 (CapacityGraph (Fin n) 1) (BankWork n k)),
      6 * k ≤ degreeBudget n d ∧
      ∀ G : CapacityGraph (Fin n) 1, DegreeBound G d →
        T.prob (capacityRead G) (6 * k) G = 1 := by
  classical
  obtain ⟨k, masks, hk, hm⟩ := exists_degree_masks n d
  refine ⟨k, recoverBankAlg masks (degreeDecode d masks), hk, ?_⟩
  intro G hG
  rw [recoverBankAlg_born, degreeDecode_correct masks hm G hG]
  simp

#print axioms exact_degree_learning

end
end CutQueryComplexity.Quantum.GraphLearning
