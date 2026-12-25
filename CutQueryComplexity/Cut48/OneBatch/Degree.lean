import CutQueryComplexity.Cut48.OneBatch.Gadget

set_option autoImplicit false

namespace CutQueryComplexity.Cut48.OneBatch
open scoped Classical
noncomputable section
variable {k : ℕ}

/-- Count invariance for a tag attached to one vertex with a distinguished false label. -/
private theorem selector_count (a b : Fin k) (g : Fin 3)
    (p r : Fin k → Bool → Fin 3)
    (hp : ∀ i l, p i l = (if i = a ∧ l = false then 1 else 0))
    (hr : ∀ i l, r i l = (if i = b ∧ l = false then 1 else 0)) :
    (∑ i : Fin k, ∑ l : Bool, if p i l = g then (1 : ℝ) else 0) =
      ∑ i : Fin k, ∑ l : Bool, if r i l = g then (1 : ℝ) else 0 := by
  let e := Equiv.swap a b
  have h (i : Fin k) : e i = b ↔ i = a := by
    have he : e a = b := Equiv.swap_apply_left a b
    rw [← he, e.injective.eq_iff]
  let f : Fin k → ℝ := fun i => ∑ l : Bool, if r i l = g then 1 else 0
  calc
    _ = ∑ i : Fin k, f (e i) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
      have hpr : p i l = r (e i) l := by rw [hp, hr]; simp only [h]
      by_cases he : p i l = g
      · have he' : r (e i) l = g := hpr ▸ he
        simp [f, he, he']
      · have he' : r (e i) l ≠ g := hpr ▸ he
        simp [f, he, he']
    _ = _ := Equiv.sum_comp e f

private theorem allSpokeSum (k : ℕ) (z : Fin 3) :
    (∑ g : Fin 3, ∑ _ : Fin (CliqueSize k), if z = g then (1 : ℝ) else 0) =
      (CliqueSize k : ℝ) := by
  calc
    _ = ∑ g : Fin 3, if g = z then (CliqueSize k : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases h : g = z
      · simp [h]
      · simp [h, Ne.symm h]
    _ = _ := by simp

/-- The public-gadget contribution to every labeled degree is address-independent. -/
theorem known_degree_invariant (a b : Address k) (v : Vertex k) :
    (knownGraph a).degree v = (knownGraph b).degree v := by
  rcases v with ⟨g,u⟩ | (⟨i,l⟩ | ⟨j,l⟩)
  · simp only [WeightedGraph.degree, knownGraph, ofOriented, Fintype.sum_sum_type,
      Fintype.sum_prod_type, knownArc, zero_add]
    have hL := selector_count a.1 b.1 g (fun i l => primary a (L i l))
      (fun i l => primary b (L i l)) (fun _ _ => rfl) (fun _ _ => rfl)
    have hR := selector_count a.2 b.2 g (fun j l => primary a (R j l))
      (fun j l => primary b (R j l)) (fun _ _ => rfl) (fun _ _ => rfl)
    rw [hL, hR]
  · simp only [WeightedGraph.degree, knownGraph, ofOriented, Fintype.sum_sum_type,
      Fintype.sum_prod_type, knownArc, zero_add, add_zero, Finset.sum_const_zero]
    change (∑ g : Fin 3, ∑ _ : Fin (CliqueSize k), if primary a (L i l) = g then (1 : ℝ) else 0) =
      ∑ g : Fin 3, ∑ _ : Fin (CliqueSize k), if primary b (L i l) = g then (1 : ℝ) else 0
    rw [allSpokeSum, allSpokeSum]
  · simp only [WeightedGraph.degree, knownGraph, ofOriented, Fintype.sum_sum_type,
      Fintype.sum_prod_type, knownArc, zero_add, add_zero, Finset.sum_const_zero]
    change (∑ g : Fin 3, ∑ _ : Fin (CliqueSize k), if primary a (R j l) = g then (1 : ℝ) else 0) =
      ∑ g : Fin 3, ∑ _ : Fin (CliqueSize k), if primary b (R j l) = g then (1 : ℝ) else 0
    rw [allSpokeSum, allSpokeSum]

theorem data_degree_invariant (x y : Table k) (v : Vertex k) :
    (dataGraph x).degree v = (dataGraph y).degree v := by
  rcases v with ⟨g,u⟩ | (⟨i,l⟩ | ⟨j,l⟩)
  · change (dataGraph x).degree (C g u) = (dataGraph y).degree (C g u)
    rw [data_degree_clique, data_degree_clique]
  · change (dataGraph x).degree (L i l) = (dataGraph y).degree (L i l)
    rw [data_degree_left, data_degree_left]
  · change (dataGraph x).degree (R j l) = (dataGraph y).degree (R j l)
    rw [data_degree_right, data_degree_right]

/-- Revealing the exact degree vector supplies no information about the bits or address. -/
theorem graph_degree_invariant (x y : Table k) (a b : Address k) (v : Vertex k) :
    (graph x a).degree v = (graph y b).degree v := by
  have h (u : Table k) (i : Address k) :
      (graph u i).degree v = (dataGraph u).degree v + (knownGraph i).degree v := by
    simp only [WeightedGraph.degree, graph, WeightedGraph.add_w, Finset.sum_add_distrib]
  rw [h, h, data_degree_invariant x y, known_degree_invariant a b]

#print axioms graph_degree_invariant
end
end CutQueryComplexity.Cut48.OneBatch
