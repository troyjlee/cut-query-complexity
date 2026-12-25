import CutQueryComplexity.Quantum.GraphLearning.RandomBank
import Mathlib.Data.Nat.Sqrt
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! # Log-free sparse-edge graph learning

Let L = clog₂(sqrt(2m)+1) and r=2^L.  The active set has size at most r².
At stage j ≤ L we peel degree at most 2^(j+1); the remaining set shrinks to
at most 2^(2L-j-1). The number of relevant tests in every stage is at most
2^(6r), and the total at most 2^(8r). A single random bank hits them all
with probability at least 2/3 and uses at most 18(8r+2) physical queries.
Thus the actual native-cut query bound is O(sqrt(m+1)), without log n.
-/
set_option autoImplicit false
namespace CutQueryComplexity.Quantum.GraphLearning
noncomputable section
open Finset QuantumQueryComplexity
open scoped Classical

variable {n : ℕ}

def degreeMass (G : CapacityGraph (Fin n) 1) : ℕ :=
  ∑ v, (rowSupport G v).card

theorem active_card_le_mass (G : CapacityGraph (Fin n) 1) :
    (active G).card ≤ degreeMass G := by
  calc
    _ = ∑ _v ∈ active G, 1 := by simp
    _ ≤ ∑ v ∈ active G, (rowSupport G v).card := by
      apply sum_le_sum
      intro v hv
      exact (mem_filter.mp hv).2.card_pos
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem peel_card_mul_le_mass (G : CapacityGraph (Fin n) 1) (U : Finset (Fin n)) (d : ℕ) :
    d * (peel G U d).card ≤ degreeMass G := by
  calc
    _ = ∑ _v ∈ peel G U d, d := by simp [Nat.mul_comm]
    _ ≤ ∑ v ∈ peel G U d, (rowSupport G v).card := by
      apply sum_le_sum
      intro v hv
      exact (le_of_lt (mem_filter.mp hv).2).trans (card_le_card inter_subset_left)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

def dyadicSchedule (j : ℕ) : ℕ → List ℕ
  | 0 => []
  | t+1 => 2^(j+1) :: dyadicSchedule (j+1) t

theorem peel_dyadic_cap (G : CapacityGraph (Fin n) 1) (U : Finset (Fin n)) {L j : ℕ}
    (hM : degreeMass G ≤ 2 ^ (2*L)) (hj : j < L) :
    (peel G U (2^(j+1))).card ≤ 2 ^ (2*L-(j+1)) := by
  have hm := (peel_card_mul_le_mass G U (2^(j+1))).trans hM
  have hp : 2 ^ (2*L) = 2^(j+1) * 2^(2*L-(j+1)) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hp] at hm
  exact Nat.le_of_mul_le_mul_left hm (by positivity)

theorem final_dyadic_empty (G : CapacityGraph (Fin n) 1) (U : Finset (Fin n))
    (L j t : ℕ) (hM : degreeMass G ≤ 2^(2*L)) (hj : j+t+1=L+1)
    (hU : U.card ≤ 2^(2*L-j)) :
    finalSet G U (dyadicSchedule j (t+1)) = ∅ := by
  induction t generalizing U j with
  | zero =>
    have hje : j = L := by omega
    subst j
    simp only [dyadicSchedule, finalSet]
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    have hl := (mem_filter.mp hv).2
    have hbound : (residualRow G U v).card ≤ U.card := card_le_card inter_subset_right
    have hU' : U.card ≤ 2 ^ L := by simpa only [show 2*L-L=L by omega] using hU
    have hpow : 2^L ≤ 2^(L+1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (not_lt_of_ge (hbound.trans (hU'.trans hpow))) hl
  | succ t ih =>
    have hjlt : j < L := by omega
    exact ih (peel G U (2^(j+1))) (j+1) (by omega) (peel_dyadic_cap G U hM hjlt)

theorem stageTests_card_le (G : CapacityGraph (Fin n) 1) (U : Finset (Fin n)) (d : ℕ) :
    (stageTests G U d).card ≤ U.card * ∑ i ∈ range (min d U.card + 1), U.card.choose i := by
  classical
  let s := min d U.card
  let F := (range (s+1)).biUnion (fun j => U.powersetCard j)
  have hsub : stageCandidates U d ⊆ U ×ˢ F := by
    intro q hq
    obtain ⟨hm,hb⟩ := mem_filter.mp hq
    obtain ⟨hv,hR⟩ := mem_product.mp hm
    have hR' := mem_powerset.mp hR
    have hcard : q.2.card ≤ s := le_min hb.2 (card_le_card hR')
    exact mem_product.mpr ⟨hv, mem_biUnion.mpr ⟨q.2.card, mem_range.mpr (by omega),
      mem_powersetCard.mpr ⟨hR',rfl⟩⟩⟩
  have hF : F.card ≤ ∑ i ∈ range (s+1), U.card.choose i := by
    calc
      _ ≤ ∑ i ∈ range (s+1), (U.powersetCard i).card := card_biUnion_le
      _ = _ := by simp [card_powersetCard]
  calc
    _ ≤ ((stageCandidates U d).filter fun q => residualRow G U q.1 ≠ q.2).card :=
      card_image_le
    _ ≤ (stageCandidates U d).card := card_filter_le _ _
    _ ≤ (U ×ˢ F).card := card_le_card hsub
    _ = U.card * F.card := card_product _ _
    _ ≤ _ := Nat.mul_le_mul_left _ hF

private theorem succ_le_two_pow (t : ℕ) : t+1 ≤ 2^t := by
  induction t with
  | zero => decide
  | succ t ih => rw [pow_succ]; omega

theorem stage_dyadic_card (G : CapacityGraph (Fin n) 1) (U : Finset (Fin n))
    (L j : ℕ) (hj : j ≤ L) (hU : U.card ≤ 2^(2*L-j)) :
    (stageTests G U (2^(j+1))).card ≤ 2^(6*2^L) := by
  let d := 2^(j+1)
  let s := min d U.card
  let a := 2^(2*(L-j))
  have ha : 0 < a := by dsimp [a]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have ha1 : 1 ≤ a := ha
  have hUa : U.card ≤ a * s := by
    by_cases h : d ≤ U.card
    · rw [show s = d from min_eq_left h]
      have hpow : a*d = 2^(2*L-j+1) := by
        dsimp [a,d]
        rw [← pow_add]
        congr 1
        omega
      rw [hpow]
      exact hU.trans (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [show s = U.card from min_eq_right (by omega)]
      exact (Nat.one_mul U.card).symm.le.trans (Nat.mul_le_mul_right _ ha1)
  have hbin := small_binomial_sum_le U.card s a (min_le_right _ _) ha hUa
  have hbase : 1 ≤ 4*a := Nat.succ_le_of_lt (Nat.mul_pos (by decide) ha)
  have hpow : (4*a)^s ≤ 2^(4*2^L) := by
    calc
      _ ≤ (4*a)^d := Nat.pow_le_pow_right hbase (min_le_left _ _)
      _ = 2^((2+2*(L-j))*d) := by
        dsimp [a]
        rw [show 4 = 2^2 by decide, ← pow_add, ← pow_mul]
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        have ht := succ_le_two_pow (L-j)
        have he : (2+2*(L-j))*d = 4*2^j*(L-j+1) := by
          dsimp [d]
          rw [pow_succ]
          ring
        rw [he]
        calc
          _ ≤ 4*2^j*2^(L-j) := Nat.mul_le_mul_left _ ht
          _ = _ := by rw [Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hj]
  have hU' : U.card ≤ 2^(2*2^L) := by
    apply hU.trans
    apply Nat.pow_le_pow_right (by decide)
    have ht := succ_le_two_pow L
    omega
  calc
    _ ≤ U.card * ∑ i ∈ range (s+1), U.card.choose i := stageTests_card_le G U d
    _ ≤ U.card * (4*a)^s := Nat.mul_le_mul_left _ hbin
    _ ≤ 2^(2*2^L) * 2^(4*2^L) := Nat.mul_le_mul hU' hpow
    _ = _ := by rw [← pow_add]; congr 1; omega

theorem peelTests_dyadic_card (G : CapacityGraph (Fin n) 1) (U : Finset (Fin n))
    (L j t : ℕ) (hj : j+t ≤ L+1)
    (hM : degreeMass G ≤ 2^(2*L)) (hU : U.card ≤ 2^(2*L-j)) :
    (peelTests G U (dyadicSchedule j t)).card ≤ t*2^(6*2^L) := by
  induction t generalizing U j with
  | zero => simp [dyadicSchedule, peelTests]
  | succ t ih =>
    have hj' : j ≤ L := by omega
    have hh := stage_dyadic_card G U L j hj' hU
    have hrec : (peelTests G (peel G U (2^(j+1))) (dyadicSchedule (j+1) t)).card
        ≤ t * 2^(6*2^L) := by
      by_cases ht : t=0
      · simp [ht, dyadicSchedule, peelTests]
      · exact ih _ _ (by omega) (peel_dyadic_cap G U hM (by omega))
    simp only [dyadicSchedule, peelTests]
    have h := card_union_le (stageTests G U (2^(j+1)))
      (peelTests G (peel G U (2^(j+1))) (dyadicSchedule (j+1) t))
    rw [Nat.succ_mul]
    omega

def sparseLevel (m : ℕ) : ℕ := Nat.clog 2 (Nat.sqrt (2*m)+1)
def sparseScale (m : ℕ) : ℕ := 2 ^ sparseLevel m
def sparseSchedule (m : ℕ) : List ℕ := dyadicSchedule 0 (sparseLevel m + 1)
def sparseTestCap (m : ℕ) : ℕ := 2^(8*sparseScale m)

theorem sparse_mass_le_scale (G : CapacityGraph (Fin n) 1) (m : ℕ)
    (hm : degreeMass G ≤ 2*m) : degreeMass G ≤ 2^(2*sparseLevel m) := by
  have h := Nat.lt_succ_sqrt' (2*m)
  have hp := Nat.le_pow_clog (by decide : 1 < 2) (Nat.sqrt (2*m)+1)
  have hsq := Nat.pow_le_pow_left hp 2
  rw [← pow_mul] at hsq
  exact hm.trans (h.le.trans (by simpa [sparseLevel, Nat.mul_comm] using hsq))

theorem sparse_final_empty (G : CapacityGraph (Fin n) 1) (m : ℕ)
    (hm : degreeMass G ≤ 2*m) : finalSet G (active G) (sparseSchedule m) = ∅ := by
  have hh := sparse_mass_le_scale G m hm
  exact final_dyadic_empty G (active G) (sparseLevel m) 0 (sparseLevel m) hh
    (by omega) (by simpa using (active_card_le_mass G).trans hh)

theorem sparse_test_count (G : CapacityGraph (Fin n) 1) (m : ℕ)
    (hm : degreeMass G ≤ 2*m) : (sparseTests G (sparseSchedule m)).card ≤ sparseTestCap m := by
  let L := sparseLevel m
  let r := 2^L
  have hr : 1 ≤ r := Nat.succ_le_of_lt (by dsimp [r]; positivity)
  have hM := sparse_mass_le_scale G m hm
  have hA := (active_card_le_mass G).trans hM
  have hAT : (activeTests G).card ≤ 2^(2*L) := card_image_le.trans hA
  have hP := peelTests_dyadic_card G (active G) L 0 (L+1) (by omega) hM (by simpa using hA)
  have ht := succ_le_two_pow L
  have hr' := succ_le_two_pow r
  have hp : 2^(2*L) ≤ 2^(6*r) := Nat.pow_le_pow_right (by decide) (by omega)
  have hu : (sparseTests G (sparseSchedule m)).card ≤ 2^(2*L) + (L+1)*2^(6*r) := by
    exact (card_union_le _ _).trans (Nat.add_le_add hAT hP)
  change _ ≤ 2^(8*r)
  calc
    _ ≤ _ := hu
    _ ≤ (L+2)*2^(6*r) := by
      calc
        _ ≤ 2^(6*r)+(L+1)*2^(6*r) := Nat.add_le_add_right hp _
        _ = _ := by ring
    _ ≤ 2^(2*r)*2^(6*r) := by
      apply Nat.mul_le_mul_right
      exact (show L+2 ≤ r+1 by omega).trans
        (hr'.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    _ = _ := by rw [← pow_add]; congr 1; omega

theorem sparseScale_le (m : ℕ) : sparseScale m ≤ 2*(Nat.sqrt (2*m)+1) := by
  let s := Nat.sqrt (2*m)+1
  by_cases hs : s ≤ 1
  · have h1 : s=1 := by dsimp [s] at *; omega
    change 2 ^ Nat.clog 2 s ≤ 2*s
    simp [h1]
  · have hlt : 1 < s := by omega
    have h := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hlt
    have hpos : 0 < Nat.clog 2 s := Nat.clog_pos (by decide) hlt
    rw [Nat.pred_eq_sub_one] at h
    change 2^Nat.clog 2 s ≤ 2*s
    rw [show Nat.clog 2 s = (Nat.clog 2 s - 1)+1 by omega, pow_succ]
    omega

theorem sparse_query_budget_le (m : ℕ) :
    6 * randomBankLength (sparseTestCap m) ≤ 324*(Nat.sqrt (2*m)+1) := by
  have hr := sparseScale_le m
  have hc : 3*sparseTestCap m+1 ≤ 2^(8*sparseScale m+2) := by
    unfold sparseTestCap
    rw [pow_add]
    have hpos : 0 < 2^(8*sparseScale m) := by positivity
    omega
  have hb := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hc
  unfold randomBankLength
  omega

/-- Exact query budget O(sqrt(m+1)) with bounded error, for arbitrary labels,
unknown nonisolated vertices and an upper bound on total degree of 2m. -/
theorem sparse_edge_learning (n m : ℕ) :
    ∃ (Work : Type) (_ : Fintype Work) (_ : DecidableEq Work)
      (A : CutQAlg n 1 (CapacityGraph (Fin n) 1) Work) (q : ℕ),
      q ≤ 324 * (Nat.sqrt (2*m)+1) ∧
      ∀ G, degreeMass G ≤ 2*m → (2/3 : ℝ) ≤ A.prob (capacityRead G) q G := by
  obtain ⟨W,hW,hWeq,A,hA⟩ := sparse_learning_of_schedule n (sparseTestCap m)
    (sparseSchedule m) (fun G => degreeMass G ≤ 2*m)
    (fun G hG => sparse_final_empty G m hG) (fun G hG => sparse_test_count G m hG)
  exact ⟨W,hW,hWeq,A,6*randomBankLength (sparseTestCap m),sparse_query_budget_le m,hA⟩

/-- Connect the degree-mass promise to the usual number of undirected edges. -/
theorem degreeMass_simple (G : SimpleGraph (Fin n)) :
    degreeMass (SimpleGraph.toCapacity G) = 2*G.edgeFinset.card := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  unfold degreeMass
  apply sum_congr rfl
  intro v _
  have hrow : rowSupport (SimpleGraph.toCapacity G) v = G.neighborFinset v := by
    ext u
    simp [SimpleGraph.toCapacity]
  rw [hrow, SimpleGraph.degree]

#print axioms sparse_edge_learning
#print axioms degreeMass_simple

end
end CutQueryComplexity.Quantum.GraphLearning
