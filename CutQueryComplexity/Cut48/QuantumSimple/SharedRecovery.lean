import CutQueryComplexity.Cut48.QuantumSimple.CandidateFilter
import CutQueryComplexity.Cut48.QuantumSimple.AcquisitionBudget
import CutQueryComplexity.Cut48.QuantumSimple.BalancedSplit
import CutQueryComplexity.GHReduction.CanonicalCuts

/-!
# Shared exact recovery once the surrogate and sparse edges are acquired

The public plan uses only the surrogate, degree vector and split threshold.
For each admissible pair the same plan and learned graph suffice. The
following results include the true edge-mass budgets used to choose a
cap for a learner, but do not implement that learner.
-/

set_option autoImplicit false

namespace CutQueryComplexity.Cut48.QuantumSimple

open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The public common partition furnished by the retained shore family. -/
structure CommonPlan (Q : Finset V → ℝ) (D : V → ℝ) (r : ℕ) where
  part : V → Finset V
  witnesses : Finset (Finset V)
  witnesses_subset : witnesses ⊆ sharedCandidateFamily Q D
  witness_budget : witnesses.card * r + r ≤ max r (Fintype.card V)
  small : ∀ S ∈ sharedCandidateFamily Q D, ∀ p,
    (S ∩ cell part p).card < r ∨ (Sᶜ ∩ cell part p).card < r
  separated : ∀ u v, part u ≠ part v → ∃ S ∈ witnesses, ¬ (u ∈ S ↔ v ∈ S)

/-- Construction is independent of the real graph and all unlearned edges. -/
def commonPlan (Q : Finset V → ℝ) (D : V → ℝ) (r : ℕ) (hr : 0 < r) :
    CommonPlan Q D r :=
  Classical.choice (by
    obtain ⟨part, C, hc, hb, hs, hsep⟩ :=
      exists_balanced_split_map (sharedCandidateFamily Q D) r hr
    exact ⟨⟨part, C, hc, hb, hs, hsep⟩⟩)

/-- Bound on the total (twice-counted) crossing edges at the acquisition
stage, from the one public partition. -/
theorem CommonPlan.outside_degree_mass_bound
    {G : WeightedGraph V} {Q : Finset V → ℝ} {r : ℕ}
    (plan : CommonPlan Q G.degree r) (hQ : IsStableSurrogate G Q) :
    ∑ v, outsidePart G plan.part v ≤ 4 * (plan.witnesses.card : ℝ) * Fintype.card V := by
  have h := outside_degree_mass_le G plan.part plan.witnesses plan.separated
  have hc : ∑ S ∈ plan.witnesses, G.cut S ≤
      (plan.witnesses.card : ℝ) * (2 * Fintype.card V) := by
    calc
      _ ≤ ∑ _ ∈ plan.witnesses, 2 * (Fintype.card V : ℝ) :=
        Finset.sum_le_sum (fun _ hs =>
          sharedCandidateFamily_actual_cut_le hQ (plan.witnesses_subset hs))
      _ = _ := by simp
  linarith

/-- Bound on the degree mass of the vertices whose entire row is
recovered, before running any specific sparse learner. -/
theorem CommonPlan.exception_degree_mass_bound
    {G : WeightedGraph V} {Q : Finset V → ℝ} {r : ℕ}
    (plan : CommonPlan Q G.degree r) (hQ : IsStableSurrogate G Q)
    (E : Finset V) (hE : ∀ v ∈ E, G.degree v / 8 ≤ outsidePart G plan.part v) :
    ∑ v ∈ E, G.degree v ≤ 32 * (plan.witnesses.card : ℝ) * Fintype.card V := by
  have h := exception_degree_mass_le_witness_budget G plan.part plan.witnesses E
    (2 * (Fintype.card V : ℝ)) plan.separated hE (fun S hs =>
      sharedCandidateFamily_actual_cut_le hQ (plan.witnesses_subset hs))
  convert h using 1 <;> ring

/-- One plan, one learned graph, and the original degrees suffice for all
terminal pairs. The known graph must include all interpart edges and
all edges incident to excluded vertices. Selection of the surrogate
and verification of the learning assumptions are separate stages. -/
theorem recover_all_pairs_from_stable_surrogate
    (K R : WeightedGraph V) (Q : Finset V → ℝ) {r : ℕ}
    (plan : CommonPlan Q (K + R).degree r) (hQ : IsStableSurrogate (K + R) Q)
    (live : Finset V) (d : ℝ) (hr : ((r - 1 : ℕ) : ℝ) ≤ d / 16)
    (hunit : ∀ u v, (K + R).w u v ≤ 1)
    (hdeg : ∀ v ∈ live, d ≤ (K + R).degree v)
    (houtside : ∀ v ∈ live, outsidePart (K + R) plan.part v < (K + R).degree v / 8)
    (hpart : ∀ u v, plan.part u ≠ plan.part v → R.w u v = 0)
    (hlive : ∀ u ∉ live, ∀ v, R.w u v = 0) :
    ∀ s t, s ≠ t → ∃ S ∈ candidateFamily Q (K + R).degree s t, IsSTMinCut (K + R) s t S ∧
      (K + R).cut S = candidateScore K (K + R).degree live plan.part s t S ∧
      ∀ T ∈ candidateFamily Q (K + R).degree s t,
        candidateScore K (K + R).degree live plan.part s t S ≤
          candidateScore K (K + R).degree live plan.part s t T := by
  intro s t hst
  apply recover_st_from_candidates K R (K + R).degree live plan.part s t
    (candidateFamily Q (K + R).degree s t) d hunit hdeg (fun _ => rfl) houtside hpart hlive
  · intro S hS
    exact ⟨(mem_candidateFamily.mp hS).1, (mem_candidateFamily.mp hS).2.1⟩
  · intro S hS v _ hvs hvt
    exact retained_actual_gain_le hQ (mem_candidateFamily.mp hS) hvs hvt
  · intro S hS p
    rcases plan.small S (candidateFamily_subset_shared Q (K + R).degree s t hS) p with h | h
    · left
      exact le_trans (by exact_mod_cast (show (S ∩ cell plan.part p).card ≤ r - 1 by omega)) hr
    · right
      exact le_trans (by exact_mod_cast (show (Sᶜ ∩ cell plan.part p).card ≤ r - 1 by omega)) hr
  · obtain ⟨S, hS, _⟩ := GHReduction.exists_stMinCut (K + R) hst
    exact ⟨S, st_opt_mem_candidateFamily hQ hunit hS, hS⟩

end

end CutQueryComplexity.Cut48.QuantumSimple
