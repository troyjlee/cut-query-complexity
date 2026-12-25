import CutQueryComplexity.Graph.EdgeSum

/-!
# Exact evaluation after the common-part recovery step

The simple-graph quantum min-cut algorithm uses one learned graph for all
terminal pairs. This module gives its deterministic final correctness
step. It does not provide the partition, the spectral approximation, or a
quantum query bound for acquiring the learned graph.
-/

namespace CutQueryComplexity.Cut48.QuantumSimple

open CutQueryComplexity
open scoped Classical

noncomputable section

variable {V : Type} {P : Type*} [Fintype V] [DecidableEq V]

/-- The ordered sum of weights between differently colored endpoints counts
an undirected cut twice. -/
theorem twice_cut_eq_separated_sum (G : WeightedGraph V) (S : Finset V) :
    2 * G.cut S =
      ∑ u, ∑ v, if (u ∈ S ↔ v ∈ S) then 0 else G.w u v := by
  calc
    2 * G.cut S = G.cut S + G.cut Sᶜ := by rw [G.cut_compl, two_mul]
    _ = _ := by
      simp only [G.cut_eq_sum_ite, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]

/-- Live vertices whose shore membership disagrees with the assigned color of
their part. The choice of color in a part without any live nonterminals need
not be canonical. -/
def mismatch (live S : Finset V) (part : V → P) (color : P → Bool) : Finset V :=
  live.filter (fun v => ¬ (v ∈ S ↔ color (part v) = true))

omit [Fintype V] in
@[simp] theorem mem_mismatch {live S : Finset V} {part : V → P} {color : P → Bool} {v : V} :
    v ∈ mismatch live S part color ↔ v ∈ live ∧ ¬ (v ∈ S ↔ color (part v) = true) := by
  simp [mismatch]

/-- If all unknown edges stay inside parts and touch only live vertices, the
cut is unchanged by complementing the shore separately on chosen parts and
discarding isolated vertices. -/
theorem residual_cut_eq_mismatch (R : WeightedGraph V) (live S : Finset V)
    (part : V → P) (color : P → Bool)
    (hpart : ∀ u v, part u ≠ part v → R.w u v = 0)
    (hlive : ∀ u ∉ live, ∀ v, R.w u v = 0) :
    R.cut S = R.cut (mismatch live S part color) := by
  have hsum :
      (∑ u, ∑ v, if (u ∈ S ↔ v ∈ S) then 0 else R.w u v) =
        ∑ u, ∑ v, if (u ∈ mismatch live S part color ↔ v ∈ mismatch live S part color)
          then 0 else R.w u v := by
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    by_cases hu : u ∈ live
    · by_cases hv : v ∈ live
      · by_cases hp : part u = part v
        · by_cases a : u ∈ S <;> by_cases b : v ∈ S <;>
            cases c : color (part v) <;> simp [hp, hu, hv, a, b, c]
        · simp [hpart u v hp]
      · simp [R.symm u v, hlive v hv u]
    · simp [hlive u hu v]
  rw [← twice_cut_eq_separated_sum, ← twice_cut_eq_separated_sum] at hsum
  linarith

/-- If at most one live vertex per part disagrees with the assigned color,
the residual cut is exactly the sum of the residual degrees of those
vertices. This includes the case of two opposing terminals in a part with
no live nonterminals. -/
theorem residual_cut_eq_sum_degrees (R : WeightedGraph V) (live S : Finset V)
    (part : V → P) (color : P → Bool)
    (hpart : ∀ u v, part u ≠ part v → R.w u v = 0)
    (hlive : ∀ u ∉ live, ∀ v, R.w u v = 0)
    (huniq : ∀ u ∈ mismatch live S part color, ∀ v ∈ mismatch live S part color,
      part u = part v → u = v) :
    R.cut S = ∑ v ∈ mismatch live S part color, R.degree v := by
  rw [residual_cut_eq_mismatch R live S part color hpart hlive]
  have hinternal :
      (∑ u ∈ mismatch live S part color, ∑ v ∈ mismatch live S part color, R.w u v) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    apply Finset.sum_eq_zero
    intro v hv
    by_cases hp : part u = part v
    · rw [huniq u hu v hv hp, R.diag]
    · exact hpart u v hp
  simpa [hinternal] using R.cut_add_internal (mismatch live S part color)

/-- Use the color of a live nonterminal in the part if any, otherwise use
false. This choice uses only the public proposed shore and known live set. -/
def bulkColor (live S : Finset V) (part : V → P) (s t : V) (p : P) : Bool :=
  decide (∃ v ∈ live, v ≠ s ∧ v ≠ t ∧ part v = p ∧ v ∈ S)

omit [Fintype V] in
private theorem bulkColor_spec (live S : Finset V) (part : V → P) (s t v : V)
    (hv : v ∈ live) (hvs : v ≠ s) (hvt : v ≠ t)
    (hmono : ∀ u ∈ live, ∀ w ∈ live, u ≠ s → u ≠ t → w ≠ s → w ≠ t →
      part u = part w → (u ∈ S ↔ w ∈ S)) :
    v ∈ S ↔ bulkColor live S part s t (part v) = true := by
  simp only [bulkColor, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨v, hv, hvs, hvt, rfl, h⟩
  · rintro ⟨u, hu, hus, hut, hp, h⟩
    exact (hmono u hu v hv hus hut hvs hvt hp).mp h

omit [Fintype V] in
private theorem mismatch_terminal (live S : Finset V) (part : V → P) (s t v : V)
    (hmono : ∀ u ∈ live, ∀ w ∈ live, u ≠ s → u ≠ t → w ≠ s → w ≠ t →
      part u = part w → (u ∈ S ↔ w ∈ S))
    (hv : v ∈ mismatch live S part (bulkColor live S part s t)) :
    v = s ∨ v = t := by
  rw [mem_mismatch] at hv
  by_cases hvs : v = s
  · exact Or.inl hvs
  by_cases hvt : v = t
  · exact Or.inr hvt
  exact False.elim (hv.2 (bulkColor_spec live S part s t v hv.1 hvs hvt hmono))

/-- For a legal s–t candidate, monochromatic live nonterminals imply exact
evaluation from the known graph and the original terminal degrees. Every
additional summand is indexed by a terminal, and no unknown adjacency is
needed. -/
theorem cut_eq_known_plus_terminal_corrections
    (K R : WeightedGraph V) (live S : Finset V) (part : V → P) (s t : V)
    (hs : s ∈ S) (ht : t ∉ S)
    (hpart : ∀ u v, part u ≠ part v → R.w u v = 0)
    (hlive : ∀ u ∉ live, ∀ v, R.w u v = 0)
    (hmono : ∀ u ∈ live, ∀ v ∈ live, u ≠ s → u ≠ t → v ≠ s → v ≠ t →
      part u = part v → (u ∈ S ↔ v ∈ S)) :
    (K + R).cut S = K.cut S +
      ∑ v ∈ mismatch live S part (bulkColor live S part s t),
        ((K + R).degree v - K.degree v) := by
  have huniq : ∀ u ∈ mismatch live S part (bulkColor live S part s t),
      ∀ v ∈ mismatch live S part (bulkColor live S part s t), part u = part v → u = v := by
    intro u hu v hv hp
    have hu' := mismatch_terminal live S part s t u hmono hu
    have hv' := mismatch_terminal live S part s t v hmono hv
    rw [mem_mismatch] at hu hv
    rcases hu' with hus | hut <;> rcases hv' with hvs | hvt
    · exact hus.trans hvs.symm
    · subst u
      subst v
      rw [hp] at hu
      cases hc : bulkColor live S part s t (part t) <;> simp [hc, hs, ht] at hu hv
    · subst u
      subst v
      rw [hp] at hu
      cases hc : bulkColor live S part s t (part s) <;> simp [hc, hs, ht] at hu hv
    · exact hut.trans hvt.symm
  rw [WeightedGraph.cut_addition,
    residual_cut_eq_sum_degrees R live S part (bulkColor live S part s t) hpart hlive huniq]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  simp [WeightedGraph.degree, Finset.sum_add_distrib]

omit [Fintype V] in
/-- The mismatch set in the terminal correction formula can be computed by
testing the two terminals alone. -/
theorem mismatch_subset_terminals (live S : Finset V) (part : V → P) (s t : V)
    (hmono : ∀ u ∈ live, ∀ v ∈ live, u ≠ s → u ≠ t → v ≠ s → v ≠ t →
      part u = part v → (u ∈ S ↔ v ∈ S)) :
    mismatch live S part (bulkColor live S part s t) ⊆ {s, t} := by
  intro v hv
  simpa using mismatch_terminal live S part s t v hmono hv

end

end CutQueryComplexity.Cut48.QuantumSimple
