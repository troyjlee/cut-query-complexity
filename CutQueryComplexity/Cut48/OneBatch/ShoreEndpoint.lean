import CutQueryComplexity.Cut48.OneBatch.Endpoint
import CutQueryComplexity.Cut48.OneBatch.Unique

set_option autoImplicit false

namespace CutQueryComplexity.Cut48.OneBatch

open Finset CommunicationComplexity
open scoped Classical
noncomputable section
variable {k q m : ℕ}

theorem deterministic_st_value_bound
    (query : Fin q → Finset (Vertex k)) (output : (Fin q → ℝ) → ℝ)
    (correct : ∀ x a, IsSTValue x a (output (fun j => (graph x a).cut (query j)))) :
    2 ^ (k ^ 2) ≤ ((16*k+12)^2+1)^q :=
  deterministic_global_value_bound query output (fun x a => (st_value_eq_global x a _).mp (correct x a))

theorem randomized_st_value_bound
    (μ : FinDist (Fin m)) (query : Fin m → Fin q → Finset (Vertex k))
    (output : Fin m → (Fin q → ℝ) → ℝ)
    (herr : ∀ (x : Table k) a, (∑ r, μ.prob r * (if
      IsSTValue x a (output r (fun j => (graph x a).cut (query r j)))
      then 0 else 1)) ≤ 1/3) :
    ((k ^ 2 : ℕ) : ℝ) / 15 ≤ (q : ℝ) * (Nat.clog 2 ((16*k+12)^2+1) : ℝ) := by
  apply randomized_global_value_bound μ query output
  simpa only [st_value_eq_global] using herr

private theorem deterministic_shore_bound
    (good : Table k → Address k → Finset (Vertex k) → Prop)
    (readout : ∀ x a S, good x a S → shoreIndexBit S = x a)
    (query : Fin q → Finset (Vertex k)) (output : (Fin q → ℝ) → Finset (Vertex k))
    (correct : ∀ x a, good x a (output (fun j => (graph x a).cut (query j)))) :
    2 ^ (k ^ 2) ≤ ((16*k+12)^2+1)^q := by
  have h := indexTranscript_card
    (fun (x : Table k) j => dataCode x (query j))
    (fun a y => shoreIndexBit (output (fun j => (y j).val + (knownGraph a).cut (query j))))
    (fun x a => by
      simp only [dataCode_cast, ← graph_cut]
      exact readout x a _ (correct x a))
  simpa only [Address, Fintype.card_prod, Fintype.card_fin, card_vertex, pow_two, Nat.cast_mul] using h

/-- The deterministic global lower bound also holds when no value is returned. -/
theorem deterministic_global_shore_bound
    (query : Fin q → Finset (Vertex k)) (output : (Fin q → ℝ) → Finset (Vertex k))
    (correct : ∀ x a, IsMinCut (graph x a) (output (fun j => (graph x a).cut (query j)))) :
    2 ^ (k ^ 2) ≤ ((16*k+12)^2+1)^q :=
  deterministic_shore_bound (fun x a => IsMinCut (graph x a))
    (fun x a _ => shoreIndexBit_global x a) query output correct

/-- The deterministic single-pair lower bound holds for any minimizing shore. -/
theorem deterministic_st_shore_bound
    (query : Fin q → Finset (Vertex k)) (output : (Fin q → ℝ) → Finset (Vertex k))
    (correct : ∀ x a, IsSTMinCut (graph x a) (stSource k) (stTarget k)
      (output (fun j => (graph x a).cut (query j)))) :
    2 ^ (k ^ 2) ≤ ((16*k+12)^2+1)^q :=
  deterministic_shore_bound (fun x a => IsSTMinCut (graph x a) (stSource k) (stTarget k))
    (fun x a _ => shoreIndexBit_st x a) query output correct

private theorem randomized_shore_bound
    (good : Table k → Address k → Finset (Vertex k) → Prop)
    (readout : ∀ x a S, good x a S → shoreIndexBit S = x a)
    (μ : FinDist (Fin m)) (query : Fin m → Fin q → Finset (Vertex k))
    (output : Fin m → (Fin q → ℝ) → Finset (Vertex k))
    (herr : ∀ (x : Table k) a, (∑ r, μ.prob r * (if
      good x a (output r (fun j => (graph x a).cut (query r j))) then 0 else 1)) ≤ 1/3) :
    ((k ^ 2 : ℕ) : ℝ) / 15 ≤ (q : ℝ) * (Nat.clog 2 ((16*k+12)^2+1) : ℝ) := by
  have h := randomized_batch_of_address_offsets μ query dataCode
    (fun a S => (knownGraph a).cut S)
    (fun y v => (y.val : ℝ) + v) (fun r _ v => shoreIndexBit (output r v)) (by
      intro x a
      refine le_trans (sum_le_sum (fun r _ => ?_)) (herr x a)
      apply mul_le_mul_of_nonneg_left _ (μ.nonneg r)
      simp only [dataCode_cast, ← graph_cut]
      by_cases he : good x a (output r (fun j => (graph x a).cut (query r j)))
      · simp only [readout x a _ he, he, ite_eq_left, le_refl]
      · rw [ite_eq_right he]
        split <;> norm_num)
  simpa only [Address, Fintype.card_prod, Fintype.card_fin, card_vertex, pow_two, Nat.cast_mul] using h

/-- One batch requires nearly quadratic queries for randomized global shore output. -/
theorem randomized_global_shore_bound
    (μ : FinDist (Fin m)) (query : Fin m → Fin q → Finset (Vertex k))
    (output : Fin m → (Fin q → ℝ) → Finset (Vertex k))
    (herr : ∀ (x : Table k) a, (∑ r, μ.prob r * (if
      IsMinCut (graph x a) (output r (fun j => (graph x a).cut (query r j)))
      then 0 else 1)) ≤ 1/3) :
    ((k ^ 2 : ℕ) : ℝ) / 15 ≤ (q : ℝ) * (Nat.clog 2 ((16*k+12)^2+1) : ℝ) :=
  randomized_shore_bound (fun x a => IsMinCut (graph x a))
    (fun x a _ => shoreIndexBit_global x a) μ query output herr

/-- One batch requires nearly quadratic queries for randomized fixed-pair shore output. -/
theorem randomized_st_shore_bound
    (μ : FinDist (Fin m)) (query : Fin m → Fin q → Finset (Vertex k))
    (output : Fin m → (Fin q → ℝ) → Finset (Vertex k))
    (herr : ∀ (x : Table k) a, (∑ r, μ.prob r * (if
      IsSTMinCut (graph x a) (stSource k) (stTarget k)
        (output r (fun j => (graph x a).cut (query r j))) then 0 else 1)) ≤ 1/3) :
    ((k ^ 2 : ℕ) : ℝ) / 15 ≤ (q : ℝ) * (Nat.clog 2 ((16*k+12)^2+1) : ℝ) :=
  randomized_shore_bound (fun x a => IsSTMinCut (graph x a) (stSource k) (stTarget k))
    (fun x a _ => shoreIndexBit_st x a) μ query output herr

#print axioms deterministic_st_value_bound
#print axioms randomized_st_value_bound
#print axioms deterministic_global_shore_bound
#print axioms deterministic_st_shore_bound
#print axioms randomized_global_shore_bound
#print axioms randomized_st_shore_bound

end
end CutQueryComplexity.Cut48.OneBatch
