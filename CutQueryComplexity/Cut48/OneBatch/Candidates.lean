import CutQueryComplexity.Cut48.OneBatch.Gadget

namespace CutQueryComplexity.Cut48.OneBatch
open scoped Classical
noncomputable section

/-- The contribution of the data graph depends only on the membership of data vertices. -/
theorem data_cut_congr {k : ℕ} (x : Table k) {S T : Finset (Vertex k)}
    (hL : ∀ i b, L i b ∈ S ↔ L i b ∈ T)
    (hR : ∀ j b, R j b ∈ S ↔ R j b ∈ T) :
    (dataGraph x).cut S = (dataGraph x).cut T := by
  simp only [dataGraph, ofOriented_cut]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rcases u with u | (u | u) <;> rcases v with v | (v | v) <;>
    rcases u with ⟨_,_⟩ <;> rcases v with ⟨_,_⟩ <;> simp [dataArc, ← hL, ← hR, L, R]

/-- The data contributions to the canonical A- and C-cuts. -/
theorem data_cut_A {k : ℕ} (x : Table k) (a : Address k) :
    (dataGraph x).cut (canonical a {0}) =
      2 * (k : ℝ) - 2 * (if x a then 0 else 1) := by
  rw [← data_cut_selected x a, ← WeightedGraph.cut_compl]
  apply data_cut_congr x
  · intro i b
    by_cases hi : i = a.1 <;> cases b <;> simp [primary, hi]
  · intro j b
    by_cases hj : j = a.2 <;> cases b <;> simp [primary, hj]

theorem data_cut_C {k : ℕ} (x : Table k) (a : Address k) :
    (dataGraph x).cut (canonical a {2}) = 0 := by
  rw [← (dataGraph x).cut_empty]
  apply data_cut_congr x
  · intro i b
    by_cases hi : i = a.1 <;> cases b <;> simp [primary, hi]
  · intro j b
    by_cases hj : j = a.2 <;> cases b <;> simp [primary, hj]



private def bridgeArc {k : ℕ} : Vertex k → Vertex k → ℝ
  | .inl (g, u), .inl (h, v) =>
      if (g = 0 ∧ h = 1 ∧ u = 0 ∧ v = 0) ∨
        (g = 1 ∧ h = 2 ∧ u = v ∧ u.val < 2*k) then 1 else 0
  | _, _ => 0

private theorem bridges_only {k : ℕ} (a : Address k) (U : Finset (Fin 3)) (u v : Vertex k) :
    (if (u ∈ canonical a U ∧ v ∉ canonical a U) ∨
        (v ∈ canonical a U ∧ u ∉ canonical a U) then knownArc a u v else 0) =
    (if (u ∈ canonical a U ∧ v ∉ canonical a U) ∨
        (v ∈ canonical a U ∧ u ∉ canonical a U) then bridgeArc u v else 0) := by
  rcases u with ⟨g,p⟩ | (⟨i,b⟩ | ⟨j,c⟩)
  · rcases v with ⟨h,q⟩ | (⟨i,b⟩ | ⟨j,c⟩)
    · by_cases hgh : g = h
      · subst h; simp [primary]
      · simp [primary, knownArc, bridgeArc, hgh]
    · simp [knownArc, bridgeArc]
    · simp [knownArc, bridgeArc]
  · rcases v with ⟨h,q⟩ | (⟨i',b'⟩ | ⟨j',c'⟩)
    · by_cases hh : primary a (L i b) = h
      · have hq : primary a (C h q) = h := rfl
        simpa only [mem_canonical, hq, hh, and_not_self, or_self, ite_false]
      · simp [knownArc, bridgeArc, hh]
    · simp [knownArc, bridgeArc]
    · simp [knownArc, bridgeArc]
  · rcases v with ⟨h,q⟩ | (⟨i',b'⟩ | ⟨j',c'⟩)
    · by_cases hh : primary a (R j c) = h
      · have hq : primary a (C h q) = h := rfl
        simpa only [mem_canonical, hq, hh, and_not_self, or_self, ite_false]
      · simp [knownArc, bridgeArc, hh]
    · simp [knownArc, bridgeArc]
    · simp [knownArc, bridgeArc]

/-- The two public bridges are the only public edges crossing a canonical cut. -/
theorem known_cut_canonical {k : ℕ} (a : Address k) (U : Finset (Fin 3)) :
    (knownGraph a).cut (canonical a U) =
      (if ((0 : Fin 3) ∈ U ∧ (1 : Fin 3) ∉ U) ∨ ((1 : Fin 3) ∈ U ∧ (0 : Fin 3) ∉ U)
       then 1 else 0) +
      (if ((1 : Fin 3) ∈ U ∧ (2 : Fin 3) ∉ U) ∨ ((2 : Fin 3) ∈ U ∧ (1 : Fin 3) ∉ U)
       then 2 * (k : ℝ) else 0) := by
  rw [knownGraph, ofOriented_cut]
  trans (∑ u : Vertex k, ∑ v : Vertex k,
      if (u ∈ canonical a U ∧ v ∉ canonical a U) ∨
        (v ∈ canonical a U ∧ u ∉ canonical a U) then bridgeArc u v else 0)
  · refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
    by_cases h : (u ∈ canonical a U ∧ v ∉ canonical a U) ∨
        (v ∈ canonical a U ∧ u ∉ canonical a U) <;> simpa [h] using bridges_only a U u v
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, mem_canonical, bridgeArc, primary]
  simp only [Fin.sum_univ_three]
  simp only [ite_self, Finset.sum_const_zero, add_zero, zero_add, and_not_self,
    or_self, ite_false]
  norm_num only [show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    false_and, and_true, true_and, false_or, or_false, ite_false,
    ite_self, Finset.sum_const_zero, add_zero, zero_add]
  by_cases hAB : (0 : Fin 3) ∈ U ∧ (1 : Fin 3) ∉ U ∨ (1 : Fin 3) ∈ U ∧ (0 : Fin 3) ∉ U <;>
    by_cases hBC : (1 : Fin 3) ∈ U ∧ (2 : Fin 3) ∉ U ∨ (2 : Fin 3) ∈ U ∧ (1 : Fin 3) ∉ U
  all_goals simp [hAB, hBC, ite_and, Finset.sum_ite_irrel, Finset.sum_boole, Fin.card_filter_val_lt,
    show min (CliqueSize k) (2*k) = 2*k from Nat.min_eq_right (by change 2*k≤4*k+4; omega),
    min_eq_right (show 2 * (k : ℝ) ≤ 4 * k + 4 by linarith [Nat.cast_nonneg (α := ℝ) k])]

end
end CutQueryComplexity.Cut48.OneBatch
