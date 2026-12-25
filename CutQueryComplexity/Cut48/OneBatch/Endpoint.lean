import CutQueryComplexity.Cut48.OneBatch.Optimum
import CutQueryComplexity.Cut48.OneBatch.Index
import CutQueryComplexity.Cut48.OneBatch.RandomizedIndex

set_option autoImplicit false

namespace CutQueryComplexity.Cut48.OneBatch
open Finset CommunicationComplexity
noncomputable section
variable {k q m : ℕ}

private theorem dataArc_unit (x : Table k) (u v : Vertex k) :
    dataArc x u v = 0 ∨ dataArc x u v = 1 := by
  rcases u with u | (u|u) <;> rcases v with v | (v|v) <;>
    rcases u with ⟨_,_⟩ <;> rcases v with ⟨_,_⟩ <;> simp [dataArc]
  exact em' _

def dataCutEdges (x : Table k) (S : Finset (Vertex k)) : Finset (Vertex k × Vertex k) := by
  classical
  exact univ.filter fun p => ((p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.2 ∈ S ∧ p.1 ∉ S)) ∧
    dataArc x p.1 p.2 = 1

def dataCode (x : Table k) (S : Finset (Vertex k)) :
    Fin (Fintype.card (Vertex k) ^ 2 + 1) :=
  ⟨(dataCutEdges x S).card, by
    have h := (dataCutEdges x S).card_le_univ
    rw [Fintype.card_prod, ← pow_two] at h
    omega⟩

theorem dataCode_cast (x : Table k) (S : Finset (Vertex k)) :
    ((dataCode x S).val : ℝ) = (dataGraph x).cut S := by
  classical
  unfold dataGraph
  rw [ofOriented_cut]
  have hp (u v : Vertex k) :
      (if (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S) then dataArc x u v else 0) =
      (if ((u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S)) ∧ dataArc x u v = 1 then (1 : ℝ) else 0) := by
    rcases dataArc_unit x u v with h | h <;> simp [h]
  calc
    _ = ∑ u : Vertex k, ∑ v : Vertex k,
        if ((u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S)) ∧ dataArc x u v = 1 then (1 : ℝ) else 0 := by
      let f : Vertex k × Vertex k → ℝ := fun p =>
        if ((p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.2 ∈ S ∧ p.1 ∉ S)) ∧ dataArc x p.1 p.2 = 1 then 1 else 0
      change _ = ∑ u, ∑ v, f (u,v)
      rw [← Fintype.sum_prod_type f]
      simp only [f, dataCode, dataCutEdges]
      refine (Finset.natCast_card_filter (R := ℝ)
        (fun p : Vertex k × Vertex k =>
          ((p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.2 ∈ S ∧ p.1 ∉ S)) ∧ dataArc x p.1 p.2 = 1) univ).trans ?_
      refine sum_congr rfl fun p _ => ?_
      by_cases h : (((p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.2 ∈ S ∧ p.1 ∉ S)) ∧ dataArc x p.1 p.2 = 1) <;> simp [h]
    _ = ∑ u : Vertex k, ∑ v : Vertex k,
        if (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S) then dataArc x u v else 0 :=
      sum_congr rfl fun u _ => sum_congr rfl fun v _ => (hp u v).symm
    _ = _ := by
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      by_cases h : (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S) <;> simp [h]

def cutIndexBit (k : ℕ) (v : ℝ) : Bool := decide (2 * (k : ℝ) ≤ v)

theorem cutIndexBit_mincut (x : Table k) (a : Address k) :
    cutIndexBit k (mincutValue (graph x a)) = x a := by
  rw [hard_mincutValue]
  cases x a
  · simp [cutIndexBit, show ¬ 2 * (k : ℝ) ≤ 2 * k - 1 by linarith]
  · simp [cutIndexBit]

theorem deterministic_global_value_bound
    (query : Fin q → Finset (Vertex k)) (output : (Fin q → ℝ) → ℝ)
    (correct : ∀ x a, output (fun j => (graph x a).cut (query j)) = mincutValue (graph x a)) :
    2 ^ (k ^ 2) ≤ ((16*k+12)^2+1)^q := by
  have h := indexTranscript_card
    (fun (x : Table k) j => dataCode x (query j))
    (fun a y => cutIndexBit k (output (fun j => (y j).val + (knownGraph a).cut (query j))))
    (fun x a => by simp only [dataCode_cast, ← graph_cut, correct, cutIndexBit_mincut])
  simpa only [Address, Fintype.card_prod, Fintype.card_fin, card_vertex, pow_two, Nat.cast_mul] using h

theorem randomized_global_value_bound
    (μ : FinDist (Fin m)) (query : Fin m → Fin q → Finset (Vertex k))
    (output : Fin m → (Fin q → ℝ) → ℝ)
    (herr : ∀ (x : Table k) a, (∑ r, μ.prob r * (if
      output r (fun j => (graph x a).cut (query r j)) = mincutValue (graph x a)
      then 0 else 1)) ≤ 1/3) :
    ((k ^ 2 : ℕ) : ℝ) / 15 ≤ (q : ℝ) * (Nat.clog 2 ((16*k+12)^2+1) : ℝ) := by
  have h := randomized_batch_of_address_offsets μ query dataCode
    (fun a S => (knownGraph a).cut S)
    (fun y v => (y.val : ℝ) + v) (fun r _ v => cutIndexBit k (output r v)) (by
      intro x a
      refine le_trans (sum_le_sum (fun r _ => ?_)) (herr x a)
      apply mul_le_mul_of_nonneg_left _ (μ.nonneg r)
      simp only [dataCode_cast, ← graph_cut]
      by_cases he : output r (fun j => (graph x a).cut (query r j)) = mincutValue (graph x a)
      · simp only [he, cutIndexBit_mincut, ite_eq_left, le_refl]
      · rw [ite_eq_right he]
        split <;> norm_num)
  simpa only [Address, Fintype.card_prod, Fintype.card_fin, card_vertex, pow_two, Nat.cast_mul] using h

#print axioms deterministic_global_value_bound
#print axioms randomized_global_value_bound
end
end CutQueryComplexity.Cut48.OneBatch
