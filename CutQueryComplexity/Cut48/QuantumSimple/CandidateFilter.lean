import CutQueryComplexity.Cut48.QuantumSimple.OfflineFinish

/-!
# Shared offline candidate generation from a certified surrogate

The surrogate cut values and all true degrees are public inputs to the
filter. The analysis assumes explicit pointwise cut and local gain
bounds, rather than assuming that the filter contains an optimum.
Construction of the spectral surrogate is not part of this file.
-/

set_option autoImplicit false

namespace CutQueryComplexity.Cut48.QuantumSimple

open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Sufficient guarantees for the shared candidate filter. The cost
bound is global; the gain bound is needed only on cheap true cuts. -/
structure IsStableSurrogate (G : WeightedGraph V) (Q : Finset V → ℝ) : Prop where
  cut_error : ∀ S, |Q S - G.cut S| ≤ G.cut S / 16 + Fintype.card V / 32
  gain_error : ∀ S, G.cut S ≤ 2 * (Fintype.card V : ℝ) → ∀ v,
    |(Q S - Q (flipVertex S v)) - (G.cut S - G.cut (flipVertex S v))| ≤ G.degree v / 32

/-- A retained shore is legal for its tagged pair, cheap according to
the public surrogate, and locally stable according to that surrogate. -/
def retained (Q : Finset V → ℝ) (degree : V → ℝ) (s t : V) (S : Finset V) : Prop :=
  s ∈ S ∧ t ∉ S ∧ Q S ≤ 6 * (Fintype.card V : ℝ) / 5 ∧
    ∀ v, v ≠ s → v ≠ t → Q S - Q (flipVertex S v) ≤ degree v / 16

def candidateFamily (Q : Finset V → ℝ) (degree : V → ℝ) (s t : V) : Finset (Finset V) :=
  Finset.univ.filter (retained Q degree s t)

/-- The common untagged family for the balanced partition: union over
all ordered terminal pairs before inspecting any candidate's true cut. -/
def sharedCandidateFamily (Q : Finset V → ℝ) (degree : V → ℝ) : Finset (Finset V) :=
  Finset.univ.filter fun S => ∃ s t, retained Q degree s t S

@[simp] theorem mem_candidateFamily {Q : Finset V → ℝ} {degree : V → ℝ}
    {s t : V} {S : Finset V} :
    S ∈ candidateFamily Q degree s t ↔ retained Q degree s t S := by
  simp [candidateFamily]

@[simp] theorem mem_sharedCandidateFamily {Q : Finset V → ℝ} {degree : V → ℝ}
    {S : Finset V} :
    S ∈ sharedCandidateFamily Q degree ↔ ∃ s t, retained Q degree s t S := by
  simp [sharedCandidateFamily]

theorem candidateFamily_subset_shared (Q : Finset V → ℝ) (degree : V → ℝ) (s t : V) :
    candidateFamily Q degree s t ⊆ sharedCandidateFamily Q degree := by
  intro S hS
  exact mem_sharedCandidateFamily.mpr ⟨s, t, mem_candidateFamily.mp hS⟩

private theorem cut_flip_ge_of_st_opt {G : WeightedGraph V} {s t v : V} {S : Finset V}
    (hopt : IsSTMinCut G s t S) (hvs : v ≠ s) (hvt : v ≠ t) :
    G.cut S ≤ G.cut (flipVertex S v) := by
  apply hopt.2.2
  · by_cases hv : v ∈ S <;> simp [flipVertex, hv, hopt.1, Ne.symm hvs]
  · by_cases hv : v ∈ S <;> simp [flipVertex, hv, hopt.2.1, Ne.symm hvt]

private theorem unit_degree_le_card (G : WeightedGraph V) (hunit : ∀ u v, G.w u v ≤ 1)
    (u : V) : G.degree u ≤ (Fintype.card V : ℝ) := by
  calc
    _ ≤ ∑ _ : V, (1 : ℝ) := Finset.sum_le_sum (fun v _ => hunit u v)
    _ = _ := by simp

/-- Every true optimum passes the public filter when weights are at
most one. -/
theorem st_opt_mem_candidateFamily {G : WeightedGraph V} {Q : Finset V → ℝ}
    (hQ : IsStableSurrogate G Q) (hunit : ∀ u v, G.w u v ≤ 1) {s t : V} {S : Finset V}
    (hopt : IsSTMinCut G s t S) :
    S ∈ candidateFamily Q G.degree s t := by
  have hst : s ≠ t := by
    intro h
    exact hopt.2.1 (h ▸ hopt.1)
  have hcut := hopt.2.2 {s} (by simp) (by simpa [Ne.symm hst])
  rw [G.cut_singleton] at hcut
  have hd := unit_degree_le_card G hunit s
  have hn : 0 ≤ (Fintype.card V : ℝ) := by positivity
  have hcheap : G.cut S ≤ 2 * (Fintype.card V : ℝ) := by linarith
  refine mem_candidateFamily.mpr ⟨hopt.1, hopt.2.1, ?_, ?_⟩
  · have h := (abs_le.mp (hQ.cut_error S)).2
    linarith
  · intro v hvs hvt
    have h := (abs_le.mp (hQ.gain_error S hcheap v)).2
    have hflip := cut_flip_ge_of_st_opt hopt hvs hvt
    have hp : 0 ≤ G.degree v := Finset.sum_nonneg (fun u _ => G.nonneg _ u)
    linarith

/-- Every retained candidate has small true cost. This direction applies
to every pair at once and is independent of local gain guarantees. -/
theorem retained_actual_cut_le {G : WeightedGraph V} {Q : Finset V → ℝ}
    (hQ : IsStableSurrogate G Q) {s t : V} {S : Finset V}
    (hS : retained Q G.degree s t S) :
    G.cut S ≤ 2 * (Fintype.card V : ℝ) := by
  have h := (abs_le.mp (hQ.cut_error S)).1
  have hn : 0 ≤ (Fintype.card V : ℝ) := by positivity
  linarith [hS.2.2.1]

theorem sharedCandidateFamily_actual_cut_le {G : WeightedGraph V} {Q : Finset V → ℝ}
    (hQ : IsStableSurrogate G Q) {S : Finset V}
    (hS : S ∈ sharedCandidateFamily Q G.degree) :
    G.cut S ≤ 2 * (Fintype.card V : ℝ) := by
  obtain ⟨s, t, h⟩ := mem_sharedCandidateFamily.mp hS
  exact retained_actual_cut_le hQ h

/-- True local stability for retained candidates, at the threshold used
by the minority lemma. -/
theorem retained_actual_gain_le {G : WeightedGraph V} {Q : Finset V → ℝ}
    (hQ : IsStableSurrogate G Q) {s t : V} {S : Finset V}
    (hS : retained Q G.degree s t S) {v : V} (hvs : v ≠ s) (hvt : v ≠ t) :
    G.cut S - G.cut (flipVertex S v) ≤ G.degree v / 4 := by
  have h := (abs_le.mp (hQ.gain_error S (retained_actual_cut_le hQ hS) v)).1
  have hg := hS.2.2.2 v hvs hvt
  have hp : 0 ≤ G.degree v := Finset.sum_nonneg (fun u _ => G.nonneg _ u)
  linarith

end

end CutQueryComplexity.Cut48.QuantumSimple
