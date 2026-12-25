import CutQueryComplexity.Cut48.Precision.Upper

/-! # Precision-capped directed global and single-pair outputs
An exact all-pairs answer table yields both tasks by a free public readout.
The precision cap therefore applies to all three tasks; the matching lower
bound of the all-pairs task is not asserted for the two projections.
-/
set_option autoImplicit false
namespace CutQueryComplexity.Cut48.Precision
noncomputable section
open QuantumQueryComplexity Finset DirectedCertificate
open CutQueryComplexity.Quantum.DirectedReconstruction
open scoped Classical

private def distinctPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  univ.filter fun p => p.1 ≠ p.2

private theorem pairs_nonempty {n : ℕ} (hn : 2 ≤ n) : (distinctPairs n).Nonempty := by
  refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
  simp [distinctPairs]

private def globalFromPairs {n : ℕ} (a : AllPairs.Answers (Fin n)) :
    AllPairs.STAnswer (Fin n) :=
  if h : (distinctPairs n).Nonempty then
    let p := Classical.choose (Finset.exists_min_image (distinctPairs n)
      (fun p => (a p.1 p.2).value) h)
    a p.1 p.2
  else zeroAnswer n

theorem globalFromPairs_good {n : ℕ} (G : DiGraph (Fin n))
    (a : AllPairs.Answers (Fin n)) (h : AllPairsGood G a) :
    GlobalGood G (globalFromPairs a) := by
  by_cases hn : n ≤ 1
  · have hempty : ¬ (distinctPairs n).Nonempty := by
      rintro ⟨⟨s,t⟩,hp⟩
      have hne := (mem_filter.mp hp).2
      exact hne (Fin.ext (by have := s.isLt; have := t.isLt; omega))
    simp [GlobalGood, hn, globalFromPairs, hempty]
  · have hne := pairs_nonempty (by omega : 2 ≤ n)
    let p := Classical.choose (Finset.exists_min_image (distinctPairs n)
      (fun p => (a p.1 p.2).value) hne)
    have hp := Classical.choose_spec (Finset.exists_min_image (distinctPairs n)
      (fun p => (a p.1 p.2).value) hne)
    have hst : p.1 ≠ p.2 := (mem_filter.mp hp.1).2
    have ht := h p.1 p.2
    simp only [TerminalGood, hst, ite_false] at ht
    rw [GlobalGood, ite_eq_right hn, globalFromPairs, dite_eq_left hne]
    change IsGlobalMinCut (realGraph G) (a p.1 p.2).shore ∧
      (a p.1 p.2).value = (G.out (a p.1 p.2).shore : ℝ) ∧
      (a p.1 p.2).value = (realGraph G).minValue
    have hmin : IsGlobalMinCut (realGraph G) (a p.1 p.2).shore := by
      refine ⟨⟨⟨p.1, ht.1⟩, ?_⟩, ?_⟩
      · intro he
        apply ht.2.1
        rw [he]
        simp
      intro S hS
      obtain ⟨s,hs⟩ := hS.1
      obtain ⟨t,ht'⟩ : ∃ t, t ∉ S := by
        by_contra! hh
        exact hS.2 (eq_univ_of_forall hh)
      have hst' : s ≠ t := fun he => ht' (he ▸ hs)
      have hp' : (s,t) ∈ distinctPairs n := by simp [distinctPairs,hst']
      have hpair := h s t
      simp only [TerminalGood,hst',ite_false] at hpair
      have hcmp : (a p.1 p.2).value ≤ (a s t).value := hp.2 (s,t) hp'
      rw [realGraph_out, realGraph_out, ← ht.2.2.1]
      calc
        _ ≤ (a s t).value := hcmp
        _ = (G.out (a s t).shore : ℝ) := hpair.2.2.1
        _ ≤ _ := hpair.2.2.2 S hs ht'
    refine ⟨hmin,ht.2.2.1,?_⟩
    rw [ht.2.2.1, ← realGraph_out]
    exact hmin.out_eq_minValue

/-- The unitary part of a QAlg is unchanged by a public relabeling. -/
private def relabel {n W : ℕ} {Work : Type} [Fintype Work] [DecidableEq Work]
    (f : AllPairs.Answers (Fin n) → AllPairs.STAnswer (Fin n))
    (T : CutQAlg n W (AllPairs.Answers (Fin n)) Work) :
    CutQAlg n W (AllPairs.STAnswer (Fin n)) Work where
  init := T.init
  init_isQState := T.init_isQState
  step := T.step
  step_unitary := T.step_unitary
  readout := fun p => f (T.readout p)

private theorem relabel_state {n W : ℕ} {Work : Type} [Fintype Work] [DecidableEq Work]
    (f : AllPairs.Answers (Fin n) → AllPairs.STAnswer (Fin n))
    (T : CutQAlg n W (AllPairs.Answers (Fin n)) Work)
    (read : Finset (Fin n) → CutAnswer n W) (q : ℕ) :
    (relabel f T).state read q = T.state read q := by
  induction q with
  | zero => rfl
  | succ q ih => rw [QAlg.state_succ,ih]; rfl

private theorem mapped_good_one {n W : ℕ} {Work : Type} [Fintype Work] [DecidableEq Work]
    (T : CutQAlg n W (AllPairs.Answers (Fin n)) Work)
    (q : ℕ) (G : DiGraph (Fin n)) (hG : ∀ u v, G.c u v ≤ W)
    (f : AllPairs.Answers (Fin n) → AllPairs.STAnswer (Fin n))
    (good : AllPairs.STAnswer (Fin n) → Prop)
    (hf : ∀ a, AllPairsGood G a → good (f a))
    (h : goodProb T.readout (AllPairsGood G) (T.state (boundedRead W G hG) q) = 1) :
    goodProb (relabel f T).readout good ((relabel f T).state (boundedRead W G hG) q) = 1 := by
  rw [relabel_state]
  apply le_antisymm (goodProb_le_one _ _ (T.state_isQState _ _))
  rw [← h, goodProb_eq_sum_ite, goodProb_eq_sum_ite]
  apply sum_le_sum
  intro i _
  by_cases hi : AllPairsGood G (T.readout i)
  · have hj : good ((relabel f T).readout i) := hf _ hi
    rw [ite_eq_left hi, ite_eq_left hj]
  · rw [ite_eq_right hi]
    split_ifs
    · exact Complex.normSq_nonneg _
    · exact le_rfl

/-- Exact directed global minimum cut with the precision-capped budget. -/
theorem capacity_global_precision_upper (n W : ℕ) :
    ∃ (Work : Type) (_ : Fintype Work) (_ : DecidableEq Work)
      (T : CutQAlg n W (AllPairs.STAnswer (Fin n)) Work) (q : ℕ),
      q ≤ min (n * (24 * Nat.clog 2 (2 * W + 1) + 2)) (n * n + 2 * n) ∧
      ∀ (G : DiGraph (Fin n)) (hG : ∀ u v, G.c u v ≤ W),
        goodProb T.readout (GlobalGood G) (T.state (boundedRead W G hG) q) = 1 := by
  obtain ⟨Work,hW,hWeq,T,q,hq,h⟩ := capacity_allPairs_precision_upper n W
  exact ⟨Work,hW,hWeq,relabel globalFromPairs T,q,hq,
    fun G hG => mapped_good_one T q G hG globalFromPairs (GlobalGood G)
      (fun a ha => globalFromPairs_good G a ha) (h G hG)⟩

/-- Exact directed s-t minimum cut, without any extra oracle calls. -/
theorem capacity_terminal_precision_upper {n : ℕ} (W : ℕ) (s t : Fin n) :
    ∃ (Work : Type) (_ : Fintype Work) (_ : DecidableEq Work)
      (T : CutQAlg n W (AllPairs.STAnswer (Fin n)) Work) (q : ℕ),
      q ≤ min (n * (24 * Nat.clog 2 (2 * W + 1) + 2)) (n * n + 2 * n) ∧
      ∀ (G : DiGraph (Fin n)) (hG : ∀ u v, G.c u v ≤ W),
        goodProb T.readout (TerminalGood G s t) (T.state (boundedRead W G hG) q) = 1 := by
  obtain ⟨Work,hW,hWeq,T,q,hq,h⟩ := capacity_allPairs_precision_upper n W
  let f := fun a : AllPairs.Answers (Fin n) => a s t
  exact ⟨Work,hW,hWeq,relabel f T,q,hq,
    fun G hG => mapped_good_one T q G hG f (TerminalGood G s t)
      (fun a ha => ha s t) (h G hG)⟩

#print axioms capacity_global_precision_upper
#print axioms capacity_terminal_precision_upper
end
end CutQueryComplexity.Cut48.Precision
