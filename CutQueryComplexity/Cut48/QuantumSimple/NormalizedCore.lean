import CutQueryComplexity.AllPairsAudit.CutAlgebra
import Mathlib.Tactic.FieldSimp

/-!
# Frobenius-square estimate for the normalized core adjacency

A unit-capacity graph of minimum degree at least d has normalized adjacency
with squared Frobenius norm at most n/d. This is the structural estimate
used to bound the rank of its large-eigenvalue space in the quantum algorithm.
This file does not implement the spectral range finder.
-/

namespace CutQueryComplexity.Cut48.QuantumSimple

noncomputable section

variable {V : Type} [Fintype V]

/-- One row's contribution to the squared Frobenius norm of
D⁻¹ᐟ² A D⁻¹ᐟ², written without square roots. -/
def normalizedRowEnergy (G : WeightedGraph V) (u : V) : ℝ :=
  ∑ v, G.w u v ^ 2 / (G.degree u * G.degree v)

/-- The unit edge bound and the degree floor bound each normalized row
energy by the reciprocal of the degree floor. -/
theorem normalizedRowEnergy_le (G : WeightedGraph V) (d : ℝ)
    (hd : 0 < d) (hdegree : ∀ u, d ≤ G.degree u)
    (hunit : ∀ u v, G.w u v ≤ 1) (u : V) :
    normalizedRowEnergy G u ≤ 1 / d := by
  have hu : 0 < G.degree u := lt_of_lt_of_le hd (hdegree u)
  calc
    normalizedRowEnergy G u ≤ ∑ v, G.w u v / (G.degree u * d) := by
      apply Finset.sum_le_sum
      intro v _
      have hv : 0 < G.degree v := lt_of_lt_of_le hd (hdegree v)
      have hw := G.nonneg u v
      have hsq : G.w u v ^ 2 ≤ G.w u v := by
        rw [pow_two]
        exact (mul_le_mul_of_nonneg_left (hunit u v) hw).trans_eq (mul_one _)
      calc
        _ ≤ G.w u v / (G.degree u * G.degree v) :=
          div_le_div_of_nonneg_right hsq (mul_nonneg hu.le hv.le)
        _ ≤ _ := div_le_div_of_nonneg_left hw (mul_pos hu hd)
          (mul_le_mul_of_nonneg_left (hdegree v) hu.le)
    _ = 1 / d := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      change G.degree u * (G.degree u * d)⁻¹ = 1 * d⁻¹
      rw [← div_eq_mul_inv, ← div_eq_mul_inv]
      field_simp

/-- Summed normalized row energy, the squared Frobenius norm of the
normalized adjacency, is at most n/d. -/
theorem normalizedFrobeniusSq_le (G : WeightedGraph V) (d : ℝ)
    (hd : 0 < d) (hdegree : ∀ u, d ≤ G.degree u)
    (hunit : ∀ u v, G.w u v ≤ 1) :
    ∑ u, normalizedRowEnergy G u ≤ (Fintype.card V : ℝ) / d := by
  calc
    _ ≤ ∑ _ : V, (1 : ℝ) / d :=
      Finset.sum_le_sum (fun u _ => normalizedRowEnergy_le G d hd hdegree hunit u)
    _ = _ := by simp [div_eq_mul_inv]

end

end CutQueryComplexity.Cut48.QuantumSimple
