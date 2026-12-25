import CutQueryComplexity.Cut48.QuantumSimple.Minority
import CutQueryComplexity.Cut48.QuantumSimple.ResidualEvaluation

/-!
# Offline finish for the common candidate family

The same learned graph, partition, live set and degree vector may be used
for every pair. The theorem assumes there is a true optimum in the
candidate family, and abstracts the quantum learning phase entirely.
-/

namespace CutQueryComplexity.Cut48.QuantumSimple

open scoped Classical

noncomputable section

variable {V : Type} {P : Type*} [Fintype V] [DecidableEq V]

/-- Computable from the learned graph, public candidate, and known degree
vector; no unlearned edges enter this expression. -/
def candidateScore (K : WeightedGraph V) (degree : V → ℝ)
    (live : Finset V) (part : V → P) (s t : V) (S : Finset V) : ℝ :=
  K.cut S + ∑ v ∈ mismatch live S part (bulkColor live S part s t), (degree v - K.degree v)

/-- The same data scores every retained candidate exactly. -/
theorem candidateScore_eq_cut (K R : WeightedGraph V) (degree : V → ℝ)
    (live : Finset V) (part : V → P) (s t : V) (S : Finset V) (d : ℝ)
    (hunit : ∀ u v, (K + R).w u v ≤ 1)
    (hdeg : ∀ v ∈ live, d ≤ (K + R).degree v)
    (hdegree : ∀ v, degree v = (K + R).degree v)
    (houtside : ∀ v ∈ live, outsidePart (K + R) part v < (K + R).degree v / 8)
    (hpart : ∀ u v, part u ≠ part v → R.w u v = 0)
    (hlive : ∀ u ∉ live, ∀ v, R.w u v = 0)
    (hs : s ∈ S) (ht : t ∉ S)
    (hgain : ∀ v ∈ live, v ≠ s → v ≠ t →
      (K + R).cut S - (K + R).cut (flipVertex S v) ≤ (K + R).degree v / 4)
    (hsmall : ∀ p, ((S ∩ cell part p).card : ℝ) ≤ d / 16 ∨
      ((Sᶜ ∩ cell part p).card : ℝ) ≤ d / 16) :
    candidateScore K degree live part s t S = (K + R).cut S := by
  have hmono := live_nonterminal_monochromatic (K + R) part live S s t d
    hunit hdeg houtside hgain hsmall
  simp only [candidateScore, hdegree]
  exact (cut_eq_known_plus_terminal_corrections K R live S part s t hs ht hpart hlive hmono).symm

/-- A minimum-score candidate is the true fixed-pair optimum whenever the
retained family includes an optimum. In the all-pairs application the
premises may be checked for each pair without further graph queries. -/
theorem recover_st_from_candidates
    (K R : WeightedGraph V) (degree : V → ℝ)
    (live : Finset V) (part : V → P) (s t : V) (C : Finset (Finset V)) (d : ℝ)
    (hunit : ∀ u v, (K + R).w u v ≤ 1)
    (hdeg : ∀ v ∈ live, d ≤ (K + R).degree v)
    (hdegree : ∀ v, degree v = (K + R).degree v)
    (houtside : ∀ v ∈ live, outsidePart (K + R) part v < (K + R).degree v / 8)
    (hpart : ∀ u v, part u ≠ part v → R.w u v = 0)
    (hlive : ∀ u ∉ live, ∀ v, R.w u v = 0)
    (hlegal : ∀ S ∈ C, s ∈ S ∧ t ∉ S)
    (hgain : ∀ S ∈ C, ∀ v ∈ live, v ≠ s → v ≠ t →
      (K + R).cut S - (K + R).cut (flipVertex S v) ≤ (K + R).degree v / 4)
    (hsmall : ∀ S ∈ C, ∀ p, ((S ∩ cell part p).card : ℝ) ≤ d / 16 ∨
      ((Sᶜ ∩ cell part p).card : ℝ) ≤ d / 16)
    (hcontains : ∃ T ∈ C, IsSTMinCut (K + R) s t T) :
    ∃ S ∈ C, IsSTMinCut (K + R) s t S ∧
      (K + R).cut S = candidateScore K degree live part s t S ∧
      ∀ T ∈ C, candidateScore K degree live part s t S ≤ candidateScore K degree live part s t T := by
  obtain ⟨T, hT, hopt⟩ := hcontains
  let score := candidateScore K degree live part s t
  have hn : C.Nonempty := ⟨T, hT⟩
  obtain ⟨S, hS, hmin⟩ := Finset.exists_mem_eq_inf' hn score
  have hscore : ∀ U ∈ C, score U = (K + R).cut U := by
    intro U hU
    exact candidateScore_eq_cut K R degree live part s t U d hunit hdeg hdegree houtside hpart hlive
      (hlegal U hU).1 (hlegal U hU).2 (hgain U hU) (hsmall U hU)
  have hscore_min : ∀ U ∈ C, score S ≤ score U := by
    intro U hU
    rw [← hmin]
    exact Finset.inf'_le score hU
  refine ⟨S, hS, ⟨(hlegal S hS).1, (hlegal S hS).2, ?_⟩,
    (hscore S hS).symm, hscore_min⟩
  intro U hsU htU
  have hST := hscore_min T hT
  rw [hscore S hS, hscore T hT] at hST
  exact hST.trans (hopt.2.2 U hsU htU)

end

end CutQueryComplexity.Cut48.QuantumSimple
