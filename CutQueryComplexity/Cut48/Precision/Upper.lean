import CutQueryComplexity.Quantum.DirectedReconstruction.Capacity
import CutQueryComplexity.Quantum.ClassicalCompiler

/-!
# Capping directed weighted reconstruction at quadratic query cost

Use the existing native bit-plane algorithm at low precision and an explicit
one-batch singleton/complement/pair program at high precision. Both branches
use the same whole-cut oracle and solve the shore-and-value relation exactly.
-/

namespace CutQueryComplexity.Cut48.Precision

open QuantumQueryComplexity DirectedCertificate Reconstruction
open CutQueryComplexity.Quantum.DirectedReconstruction
open Finset
open scoped Classical

noncomputable section

private abbrev QuerySlot (n : ℕ) := (Fin n ⊕ Fin n) ⊕ (Fin n × Fin n)

private def slotFin (n : ℕ) : QuerySlot n ≃ Fin (Fintype.card (QuerySlot n)) :=
  Fintype.equivFin _

private theorem slot_count (n : ℕ) : Fintype.card (QuerySlot n) = n + n + n * n := by
  simp [QuerySlot]

private def slotShore {n : ℕ} : QuerySlot n → Finset (Fin n)
  | .inl (.inl v) => {v}
  | .inl (.inr v) => {v}ᶜ
  | .inr (u, v) => {u, v}

private def selectSlots (n : ℕ) (_ : Unit) (i : Fin (Fintype.card (QuerySlot n))) :
    Option (Finset (Fin n)) :=
  some (slotShore ((slotFin n).symm i))

private def decoded {n W : ℕ} (ans : Fin (Fintype.card (QuerySlot n)) → Option (CutAnswer n W))
    (j : QuerySlot n) : ℝ := ((ans (slotFin n j)).getD 0).val

private def fromCuts {n W : ℕ} (ans : Fin (Fintype.card (QuerySlot n)) → Option (CutAnswer n W)) :
    DirectedData (Fin n) where
  sym :=
    { w := fun u v => if u = v then 0 else max 0
        (decoded ans (.inl (.inl u)) + decoded ans (.inl (.inl v)) -
          (decoded ans (.inr (u,v)) + decoded ans (.inr (v,u))) / 2)
      symm := fun u v => by
        by_cases h : u = v
        · subst v
          rfl
        · simp only [h, Ne.symm h, ite_false]
          congr 1
          ring
      nonneg := fun u v => by
        split
        · exact le_rfl
        · exact le_max_left _ _
      diag := fun v => by simp }
  imbalance v := decoded ans (.inl (.inl v)) - decoded ans (.inl (.inr v))

private def actualSlots {n W : ℕ} (read : Finset (Fin n) → CutAnswer n W) :
    Fin (Fintype.card (QuerySlot n)) → Option (CutAnswer n W) :=
  fun i => (selectSlots n () i).map read

private theorem decoded_actual {n W : ℕ} (G : DiGraph (Fin n)) (hG : ∀ u v, G.c u v ≤ W)
    (j : QuerySlot n) :
    decoded (actualSlots (boundedRead W G hG)) j = (realGraph G).out (slotShore j) := by
  simp [decoded, actualSlots, selectSlots]

private theorem reconstruct_honest {n W : ℕ} (G : DiGraph (Fin n)) (hG : ∀ u v, G.c u v ≤ W) :
    fromCuts (actualSlots (boundedRead W G hG)) = honestData G := by
  have hs : (fromCuts (actualSlots (boundedRead W G hG))).sym = (realGraph G).sym := by
    ext u v
    by_cases h : u = v
    · subst v
      exact (by simp [fromCuts] : (fromCuts (actualSlots (boundedRead W G hG))).sym.w u u = 0)
        |>.trans ((realGraph G).sym.diag u).symm
    · simp only [fromCuts, h, ite_false, decoded_actual, slotShore]
      have he := (realGraph G).sym_w_eq_three_outs h
      have habeq : ({u,v} : Finset (Fin n)) = {v,u} := by ext z; simp [or_comm]
      rw [← habeq, show ((realGraph G).out {u, v} + (realGraph G).out {u, v}) / 2 =
        (realGraph G).out {u,v} by ring, ← he]
      exact max_eq_right ((realGraph G).sym.nonneg u v)
  have hb : (fromCuts (actualSlots (boundedRead W G hG))).imbalance = (realGraph G).imbalance := by
    funext v
    simp only [fromCuts, decoded_actual, slotShore,
      WeightedDiGraph.out_singleton, WeightedDiGraph.out_compl_singleton,
      WeightedDiGraph.imbalance]
  change DirectedData.mk (fromCuts (actualSlots (boundedRead W G hG))).sym
      (fromCuts (actualSlots (boundedRead W G hG))).imbalance = _
  rw [hs, hb]
  rfl

private def squareAlg (n W : ℕ) :=
  (constAlg (Finset (Fin n)) (CutAnswer n W) ()).postQuery
    (selectSlots n) 0 (fun _ ans => (fromCuts ans).allPairsAnswers)

private theorem squareAlg_prob {n W : ℕ} (G : DiGraph (Fin n)) (hG : ∀ u v, G.c u v ≤ W) :
    (squareAlg n W).prob (boundedRead W G hG) (Fintype.card (QuerySlot n))
      (honestData G).allPairsAnswers = 1 := by
  have hp := postQuery_prob (constAlg (Finset (Fin n)) (CutAnswer n W) ())
    (selectSlots n) 0 (fun _ ans => (fromCuts ans).allPairsAnswers)
    (boundedRead W G hG) (honestData G).allPairsAnswers
  rw [Nat.zero_add] at hp
  rw [squareAlg, hp]
  have hd := reconstruct_honest G hG
  change (∑ p : QBasis (Finset (Fin n)) (CutAnswer n W) Unit,
    if (fromCuts (actualSlots (boundedRead W G hG))).allPairsAnswers =
        (honestData G).allPairsAnswers
    then Complex.normSq ((constAlg (Finset (Fin n)) (CutAnswer n W) ()).state
      (boundedRead W G hG) 0 p) else 0) = 1
  rw [hd]
  simp only [ite_true]
  exact (constAlg (Finset (Fin n)) (CutAnswer n W) ()).state_isQState _ _

/-- A quadratic exact fallback in the very same finite cut-oracle model as
bit-plane reconstruction. -/
theorem capacity_allPairs_quadratic (n W : ℕ) :
    ∃ (Work : Type) (_ : Fintype Work) (_ : DecidableEq Work)
      (T : CutQAlg n W (AllPairs.Answers (Fin n)) Work) (q : ℕ),
      q ≤ n * n + 2 * n ∧ ∀ (G : DiGraph (Fin n)) (hG : ∀ u v, G.c u v ≤ W),
        goodProb T.readout (AllPairsGood G) (T.state (boundedRead W G hG) q) = 1 := by
  refine ⟨_, inferInstance, inferInstance, squareAlg n W, Fintype.card (QuerySlot n),
    ?_, ?_⟩
  · rw [slot_count]
    omega
  · intro G hG
    exact goodProb_of_prob_oneW _ _ _ _ (squareAlg_prob G hG) _ (honestData_allPairs_good G)

/-- Minimize the public cost of the bit-plane and direct branches before the
hidden graph is supplied. -/
theorem capacity_allPairs_precision_upper (n W : ℕ) :
    ∃ (Work : Type) (_ : Fintype Work) (_ : DecidableEq Work)
      (T : CutQAlg n W (AllPairs.Answers (Fin n)) Work) (q : ℕ),
      q ≤ min (n * (24 * Nat.clog 2 (2 * W + 1) + 2)) (n * n + 2 * n) ∧
      ∀ (G : DiGraph (Fin n)) (hG : ∀ u v, G.c u v ≤ W),
        goodProb T.readout (AllPairsGood G) (T.state (boundedRead W G hG) q) = 1 := by
  by_cases h : n * (24 * Nat.clog 2 (2 * W + 1) + 2) ≤ n * n + 2 * n
  · obtain ⟨T, _, hq, hc⟩ := exists_capacity_allPairs n W
    exact ⟨_, inferInstance, inferInstance, T, globalQueriesW n W, by simpa [min_eq_left h] using hq, hc⟩
  · obtain ⟨Work, instF, instD, T, q, hq, hc⟩ := capacity_allPairs_quadratic n W
    exact ⟨Work, instF, instD, T, q, by simpa [min_eq_right (le_of_not_ge h)] using hq, hc⟩

#print axioms capacity_allPairs_precision_upper

end
end CutQueryComplexity.Cut48.Precision
