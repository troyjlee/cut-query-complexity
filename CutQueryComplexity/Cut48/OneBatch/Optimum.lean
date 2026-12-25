import CutQueryComplexity.Cut48.OneBatch.Candidates
import CutQueryComplexity.Cut48.OneBatch.Shape

namespace CutQueryComplexity.Cut48.OneBatch
open scoped Classical
noncomputable section

theorem data_cut_B {k : ℕ} (x : Table k) (a : Address k) :
    (dataGraph x).cut (canonical a {1}) =
      2 * (k : ℝ) - 2 * (if x a then 0 else 1) := by
  rw [← data_cut_selected x a]
  apply data_cut_congr x
  · intro i b
    by_cases hi : i = a.1 <;> cases b <;> simp [primary, hi]
  · intro j b
    by_cases hj : j = a.2 <;> cases b <;> simp [primary, hj]

theorem graph_cut_A {k : ℕ} (x : Table k) (a : Address k) :
    (graph x a).cut (canonical a {0}) =
      2 * (k : ℝ) - 1 + 2 * (if x a then 1 else 0) := by
  rw [graph_cut, data_cut_A, known_cut_canonical]
  cases h : x a <;> norm_num [h] <;> ring

theorem graph_cut_B {k : ℕ} (x : Table k) (a : Address k) :
    (graph x a).cut (canonical a {1}) =
      (2 * (k : ℝ) - 1 + 2 * (if x a then 1 else 0)) + 2 * (k : ℝ) := by
  rw [graph_cut, data_cut_B, known_cut_canonical]
  cases h : x a <;> norm_num [h] <;> ring

theorem graph_cut_C {k : ℕ} (x : Table k) (a : Address k) :
    (graph x a).cut (canonical a {2}) = 2 * (k : ℝ) := by
  rw [graph_cut, data_cut_C, known_cut_canonical]
  norm_num

abbrev stSource (k : ℕ) : Vertex k := C 0 0
abbrev stTarget (k : ℕ) : Vertex k := C 2 0
abbrev marker (k : ℕ) : Vertex k := C 1 0

def optimalShore {k : ℕ} (x : Table k) (a : Address k) : Finset (Vertex k) :=
  if x a then (canonical a {2})ᶜ else canonical a {0}

theorem optimalShore_terminals {k : ℕ} (x : Table k) (a : Address k) :
    stSource k ∈ optimalShore x a ∧ stTarget k ∉ optimalShore x a := by
  cases h : x a <;> simp [optimalShore, h, primary]

theorem optimalShore_value {k : ℕ} (x : Table k) (a : Address k) :
    (graph x a).cut (optimalShore x a) =
     2 * (k : ℝ) - 1 + (if x a then 1 else 0) := by
  cases h : x a
  · change (graph x a).cut (if x a then (canonical a {2})ᶜ else canonical a {0}) = _
    rw [h]
    simp only [Bool.false_eq_true, ite_false, graph_cut_A, Bool.false_eq_true]
    rw [h]
    norm_num
  · change (graph x a).cut (if x a then (canonical a {2})ᶜ else canonical a {0}) = _
    rw [h]
    simp only [ite_true, WeightedGraph.cut_compl, graph_cut_C]
    ring

theorem optimalShore_le_rival {k : ℕ} (x : Table k) (a : Address k) :
    (graph x a).cut (optimalShore x a) ≤ 2 * (k : ℝ) := by
  rw [optimalShore_value]
  cases h : x a <;> simp [h] <;> linarith

private theorem cliqueLifts_proper {k : ℕ} (a : Address k) {U : Finset (Fin 3)}
    (h : ProperShore (canonical a U)) : U.Nonempty ∧ U ≠ Finset.univ := by
  obtain ⟨⟨v,hv⟩,huniv⟩ := h
  refine ⟨⟨primary a v, (mem_canonical a U v).mp hv⟩, fun h => huniv ?_⟩
  subst U
  ext w
  simp

private theorem quotient_cases :
    ∀ U : Finset (Fin 3), U.Nonempty → U ≠ Finset.univ →
      U = {0} ∨ U = {1} ∨ U = {2} ∨ Uᶜ = {0} ∨ Uᶜ = {1} ∨ Uᶜ = {2} := by decide

private theorem cost_A_or_C {k : ℕ} (x : Table k) (a : Address k) (g : Fin 3) :
    (graph x a).cut (optimalShore x a) ≤ (graph x a).cut (canonical a {g}) := by
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from Nat.succ_le_of_lt (Nat.zero_lt_of_lt a.1.isLt))
  rw [optimalShore_value]
  fin_cases g
  · change _ ≤ (graph x a).cut (canonical a {0})
    rw [graph_cut_A]
    cases h : x a <;> simp [h] <;> linarith
  · change _ ≤ (graph x a).cut (canonical a {1})
    rw [graph_cut_B]
    cases h : x a <;> simp [h] <;> linarith
  · change _ ≤ (graph x a).cut (canonical a {2})
    rw [graph_cut_C]
    cases h : x a <;> simp [h] <;> linarith

/-- The canonical optimum is a legal global cut and a legal fixed-pair cut. -/
theorem optimalShore_global {k : ℕ} (x : Table k) (a : Address k) :
    IsMinCut (graph x a) (optimalShore x a) := by
  obtain ⟨hs,ht⟩ := optimalShore_terminals x a
  refine ⟨⟨⟨_,hs⟩,fun h => ht (h ▸ Finset.mem_univ _)⟩, ?_⟩
  intro S hS
  by_cases hsmall : (graph x a).cut S ≤ 2 * (k : ℝ)
  · obtain ⟨U,rfl⟩ := canonical_of_small_cut x a S hsmall
    obtain ⟨hne,hproper⟩ := cliqueLifts_proper a hS
    have hc : (graph x a).cut (canonical a Uᶜ) = (graph x a).cut (canonical a U) := by
      rw [canonical_compl, WeightedGraph.cut_compl]
    rcases quotient_cases U hne hproper with h | h | h | h | h | h
    · rw [h]; exact cost_A_or_C x a 0
    · rw [h]; exact cost_A_or_C x a 1
    · rw [h]; exact cost_A_or_C x a 2
    · rw [← hc, h]; exact cost_A_or_C x a 0
    · rw [← hc, h]; exact cost_A_or_C x a 1
    · rw [← hc, h]; exact cost_A_or_C x a 2
  · exact (optimalShore_le_rival x a).trans (le_of_lt (lt_of_not_ge hsmall))

theorem optimalShore_st {k : ℕ} (x : Table k) (a : Address k) :
    IsSTMinCut (graph x a) (stSource k) (stTarget k) (optimalShore x a) := by
  obtain ⟨hs,ht⟩ := optimalShore_terminals x a
  exact ⟨hs, ht, fun S h₁ h₂ => (optimalShore_global x a).2 S
    ⟨⟨_,h₁⟩, fun h => h₂ (h ▸ Finset.mem_univ _)⟩⟩

/-- The global and fixed-pair optimal values coincide and recover the addressed bit. -/
theorem hard_mincutValue {k : ℕ} (x : Table k) (a : Address k) :
    mincutValue (graph x a) = 2 * (k : ℝ) - 1 + (if x a then 1 else 0) := by
  have hopt := optimalShore_global x a
  rw [← optimalShore_value x a]
  obtain ⟨S,hS,hvalue⟩ := exists_isMinCut (graph x a)
    ⟨optimalShore x a, (mem_properShores _).mpr hopt.1⟩
  rw [← hvalue]
  exact le_antisymm (hS.2 _ hopt.1) (hopt.2 S hS.1)

end
end CutQueryComplexity.Cut48.OneBatch
