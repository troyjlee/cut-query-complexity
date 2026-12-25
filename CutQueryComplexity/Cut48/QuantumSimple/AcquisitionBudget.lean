import CutQueryComplexity.Cut48.QuantumSimple.Minority
import CutQueryComplexity.Cut48.QuantumSimple.ResidualEvaluation

/-!
# Charging the recovered edges to public witness cuts

A recursive balanced partition ensures vertices in different final cells
were separated by one of its witness cuts. The theorem below consumes
exactly that interface and is agnostic to how the partition was found.
-/

namespace CutQueryComplexity.Cut48.QuantumSimple

open scoped Classical

noncomputable section

variable {V : Type} {P : Type*} [Fintype V] [DecidableEq V]

theorem outsidePart_eq_ordered_sum (G : WeightedGraph V) (part : V → P) (u : V) :
    outsidePart G part u = ∑ v, if part u = part v then 0 else G.w u v := by
  have hs : (cell part (part u))ᶜ = Finset.univ.filter (fun v => part u ≠ part v) := by
    ext v
    simp [eq_comm]
  rw [outsidePart, AllPairsAudit.incident, hs, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : part u = part v <;> simp [h]

/-- The outside-degree total double-counts the interpart edges. Every
interpart edge can be charged to a separating witness cut. -/
theorem outside_degree_mass_le (G : WeightedGraph V) (part : V → P)
    (C : Finset (Finset V))
    (hsep : ∀ u v, part u ≠ part v → ∃ S ∈ C, ¬ (u ∈ S ↔ v ∈ S)) :
    ∑ v, outsidePart G part v ≤ 2 * (∑ S ∈ C, G.cut S) := by
  have hnonneg : ∀ (S : Finset V) (u v : V),
      0 ≤ if (u ∈ S ↔ v ∈ S) then 0 else G.w u v := by
    intro S u v
    split
    · exact le_rfl
    · exact G.nonneg u v
  calc
    _ = ∑ u, ∑ v, if part u = part v then 0 else G.w u v := by
      simp_rw [outsidePart_eq_ordered_sum]
    _ ≤ ∑ u, ∑ v, ∑ S ∈ C, if (u ∈ S ↔ v ∈ S) then 0 else G.w u v := by
      apply Finset.sum_le_sum
      intro u _
      apply Finset.sum_le_sum
      intro v _
      by_cases huv : part u = part v
      · simp only [huv, ite_true]
        exact Finset.sum_nonneg (fun S _ => hnonneg S u v)
      · obtain ⟨S, hS, hsplit⟩ := hsep u v huv
        simp only [huv, ite_false]
        have hh := Finset.single_le_sum (fun T _ => hnonneg T u v) hS
        simpa only [hsplit, ite_false] using hh
    _ = ∑ u, ∑ S ∈ C, ∑ v, if (u ∈ S ↔ v ∈ S) then 0 else G.w u v := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
    _ = ∑ S ∈ C, ∑ u, ∑ v, if (u ∈ S ↔ v ∈ S) then 0 else G.w u v :=
      Finset.sum_comm
    _ = ∑ S ∈ C, 2 * G.cut S := by
      simp_rw [← twice_cut_eq_separated_sum]
    _ = _ := by rw [Finset.mul_sum]

/-- If each selected split has cost at most B, all the exceptional edges can
be allocated using the O(|C| B) degree-mass bound. This theorem does not
assert the cost of a sparse quantum learner for those edges. -/
theorem exception_degree_mass_le_witness_budget (G : WeightedGraph V) (part : V → P)
    (C : Finset (Finset V)) (E : Finset V) (B : ℝ)
    (hsep : ∀ u v, part u ≠ part v → ∃ S ∈ C, ¬ (u ∈ S ↔ v ∈ S))
    (hmark : ∀ v ∈ E, G.degree v / 8 ≤ outsidePart G part v)
    (hcost : ∀ S ∈ C, G.cut S ≤ B) :
    ∑ v ∈ E, G.degree v ≤ 16 * (C.card : ℝ) * B := by
  have hcoverage := outside_degree_mass_le G part C hsep
  have hvolume := marked_degree_mass_le G part E hmark
  have htotal : ∑ S ∈ C, G.cut S ≤ (C.card : ℝ) * B := by
    calc
      _ ≤ ∑ _ ∈ C, B := Finset.sum_le_sum hcost
      _ = _ := by simp
  linarith

end

end CutQueryComplexity.Cut48.QuantumSimple
