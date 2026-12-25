import CutQueryComplexity.Cut48.OneBatch.Optimum
import CutQueryComplexity.SupportForest.Support

set_option autoImplicit false

namespace CutQueryComplexity.Cut48.OneBatch

open scoped Classical
noncomputable section
variable {k : ℕ}

/-- Any optimal proper shore of the hard graph is the displayed shore or its complement. -/
theorem optimum_or_complement (x : Table k) (a : Address k) (S : Finset (Vertex k))
    (hS : ProperShore S) (hcost : (graph x a).cut S = (graph x a).cut (optimalShore x a)) :
    S = optimalShore x a ∨ S = (optimalShore x a)ᶜ := by
  have hsmall := optimalShore_le_rival x a
  rw [← hcost] at hsmall
  obtain ⟨U,rfl⟩ := canonical_of_small_cut x a S hsmall
  have hsing (g : Fin 3) (h : (graph x a).cut (canonical a {g}) =
      (graph x a).cut (optimalShore x a)) :
      canonical a {g} = optimalShore x a ∨ canonical a {g} = (optimalShore x a)ᶜ := by
    have hk : (1 : ℝ) ≤ k := by
      exact_mod_cast (show 1 ≤ k from Nat.succ_le_of_lt (Nat.zero_lt_of_lt a.1.isLt))
    rw [optimalShore_value] at h
    fin_cases g
    · change (graph x a).cut (canonical a {0}) = _ at h
      rw [graph_cut_A] at h
      cases hx : x a
      · left
        simp [optimalShore, hx]
      · rw [hx] at h
        norm_num at h
        linarith
    · change (graph x a).cut (canonical a {1}) = _ at h
      rw [graph_cut_B] at h
      have hk0 : k ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt a.1.isLt)
      cases hx : x a <;> rw [hx] at h <;> norm_num at h <;> first | contradiction | linarith
    · change (graph x a).cut (canonical a {2}) = _ at h
      rw [graph_cut_C] at h
      cases hx : x a
      · rw [hx] at h
        norm_num at h
        linarith
      · right
        simp [optimalShore, hx]
  have hcompl : (graph x a).cut (canonical a Uᶜ) = (graph x a).cut (canonical a U) := by
    rw [canonical_compl, WeightedGraph.cut_compl]
  have htmp (g : Fin 3) (h : Uᶜ = {g}) :
      canonical a U = optimalShore x a ∨ canonical a U = (optimalShore x a)ᶜ := by
    obtain hopt | hopt := hsing g (by rw [← h, hcompl, hcost])
    · right
      have hEq := congrArg (fun T : Finset (Vertex k) => Tᶜ) (h ▸ rfl : canonical a Uᶜ = canonical a {g})
      simpa [canonical_compl, hopt] using hEq
    · left
      have hEq := congrArg (fun T : Finset (Vertex k) => Tᶜ) (h ▸ rfl : canonical a Uᶜ = canonical a {g})
      simpa [canonical_compl, hopt] using hEq
  have hp : U.Nonempty ∧ U ≠ Finset.univ := by
    obtain ⟨⟨v,hv⟩,huniv⟩ := hS
    refine ⟨⟨primary a v, (mem_canonical a U v).mp hv⟩, fun h => huniv ?_⟩
    subst U
    ext w
    simp
  have hc : ∀ U : Finset (Fin 3), U.Nonempty → U ≠ Finset.univ →
      U = {0} ∨ U = {1} ∨ U = {2} ∨ Uᶜ = {0} ∨ Uᶜ = {1} ∨ Uᶜ = {2} := by decide
  rcases hc U hp.1 hp.2 with h | h | h | h | h | h
  · subst U; exact hsing 0 hcost
  · subst U; exact hsing 1 hcost
  · subst U; exact hsing 2 hcost
  · exact htmp 0 h
  · exact htmp 1 h
  · exact htmp 2 h

theorem global_optimum_unique (x : Table k) (a : Address k) {S : Finset (Vertex k)}
    (h : IsMinCut (graph x a) S) : S = optimalShore x a ∨ S = (optimalShore x a)ᶜ := by
  have ho := optimalShore_global x a
  exact optimum_or_complement x a S h.1 (le_antisymm (h.2 _ ho.1) (ho.2 _ h.1))

/-- A value-only answer for the fixed pair is the cut of any (unreturned) optimal shore. -/
def IsSTValue (x : Table k) (a : Address k) (v : ℝ) : Prop :=
  ∃ S, IsSTMinCut (graph x a) (stSource k) (stTarget k) S ∧ (graph x a).cut S = v

theorem st_optimum_cut_eq (x : Table k) (a : Address k) {S : Finset (Vertex k)}
    (h : IsSTMinCut (graph x a) (stSource k) (stTarget k) S) :
    (graph x a).cut S = (graph x a).cut (optimalShore x a) := by
  obtain ⟨hs,ht,hle⟩ := optimalShore_st x a
  exact le_antisymm (h.2.2 _ hs ht) (hle _ h.1 h.2.1)

theorem st_optimum_unique (x : Table k) (a : Address k) {S : Finset (Vertex k)}
    (h : IsSTMinCut (graph x a) (stSource k) (stTarget k) S) : S = optimalShore x a := by
  obtain hh | hh := optimum_or_complement x a S
    ⟨⟨_,h.1⟩, fun hS => h.2.1 (hS ▸ Finset.mem_univ _)⟩ (st_optimum_cut_eq x a h)
  · exact hh
  · exact False.elim ((Finset.mem_compl.mp (hh ▸ h.1)) (optimalShore_terminals x a).1)

theorem st_value_eq_global (x : Table k) (a : Address k) (v : ℝ) :
    IsSTValue x a v ↔ v = mincutValue (graph x a) := by
  have hv : (graph x a).cut (optimalShore x a) = mincutValue (graph x a) := by
    rw [optimalShore_value, hard_mincutValue]
  constructor
  · rintro ⟨S,hS,rfl⟩
    exact (st_optimum_cut_eq x a hS).trans hv
  · intro h
    exact ⟨optimalShore x a, optimalShore_st x a, hv.trans h.symm⟩

/-- Read the bit without a cut query: the two public markers are on the same side. -/
def shoreIndexBit (S : Finset (Vertex k)) : Bool := decide (stSource k ∈ S ↔ marker k ∈ S)

theorem shoreIndexBit_compl (S : Finset (Vertex k)) :
    shoreIndexBit Sᶜ = shoreIndexBit S := by
  by_cases hs : stSource k ∈ S <;> by_cases hm : marker k ∈ S <;>
    simp [shoreIndexBit, hs, hm]

theorem shoreIndexBit_optimal (x : Table k) (a : Address k) :
    shoreIndexBit (optimalShore x a) = x a := by
  cases hx : x a <;> simp [optimalShore, hx, shoreIndexBit, primary]

theorem shoreIndexBit_global (x : Table k) (a : Address k) {S : Finset (Vertex k)}
    (h : IsMinCut (graph x a) S) : shoreIndexBit S = x a := by
  obtain rfl | rfl := global_optimum_unique x a h
  · exact shoreIndexBit_optimal x a
  · rw [shoreIndexBit_compl, shoreIndexBit_optimal]

theorem shoreIndexBit_st (x : Table k) (a : Address k) {S : Finset (Vertex k)}
    (h : IsSTMinCut (graph x a) (stSource k) (stTarget k) S) : shoreIndexBit S = x a := by
  rw [st_optimum_unique x a h, shoreIndexBit_optimal]

/-- The hard inputs are connected simple graphs. -/
theorem graph_connected (x : Table k) (a : Address k) : (graph x a).support.Connected := by
  apply (SupportForest.support_connected_iff_pos _ (by rw [card_vertex]; omega)).mpr
  rw [hard_mincutValue]
  have hk : (1 : ℝ) ≤ k := by
    exact_mod_cast (show 1 ≤ k from Nat.succ_le_of_lt (Nat.zero_lt_of_lt a.1.isLt))
  split <;> linarith

theorem graph_support_toWeighted (x : Table k) (a : Address k) :
    SimpleGraph.toWeighted (graph x a).support = graph x a := by
  ext u v
  rw [SimpleGraph.toWeighted_w]
  rcases graph_w_unit x a u v with h | h <;> simp [WeightedGraph.support, h]

end
end CutQueryComplexity.Cut48.OneBatch
