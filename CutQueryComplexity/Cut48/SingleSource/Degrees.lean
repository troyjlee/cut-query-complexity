import CutQueryComplexity.Cut48.SingleSource.Route

set_option autoImplicit false

namespace CutQueryComplexity.Cut48.SingleSource.Serial

open Finset
variable {g k : ℕ}

/-- Flatten a vertex sum into its seven class sums. -/
theorem sum_vertex {M : Type*} [AddCommMonoid M] (f : Vertex g k → M) :
    ∑ v, f v =
      f .src + (f .snk + ((∑ p : Layer g × Side k, f (.left p.1 p.2)) +
      ((∑ p : Layer g × Side k, f (.right p.1 p.2)) +
      ((∑ p : Side k × Fin k, f (.feed p.1 p.2)) +
      ((∑ p : Side k × Fin (k - 1), f (.drain p.1 p.2)) +
        ∑ p : Fin (supply g k), f (.amp p)))))) := by
  rw [Fintype.sum_equiv (vertexEquiv g k) f (f ∘ (vertexEquiv g k).symm)]
  · simp only [Fintype.sum_sum_type, Fintype.sum_unique, Function.comp_apply]
    rfl
  · simp

/-- Number of equal-label, different-pair neighbors. -/
theorem regular_interlayer (a : Side k) :
    (∑ b : Side k, if a.2 = b.2 ∧ a.1 ≠ b.1 then 1 else 0) = k - 1 := by
  rw [Fintype.sum_prod_type]
  have he : ∀ x : Fin k, (∑ y : Bool,
      if a.2 = y ∧ a.1 ≠ x then (1 : ℕ) else 0) = if a.1 ≠ x then 1 else 0 := by
    intro x
    by_cases hx : a.1 = x <;> cases h : a.2 <;> simp [hx]
  simp only [he, Finset.sum_boole]
  have hc : (univ.filter fun x : Fin k => a.1 ≠ x) = univ.erase a.1 := by
    ext x; simp [ne_comm]
  rw [hc, Finset.card_erase_of_mem (mem_univ _)]
  simp

theorem regular_interlayer' (a : Side k) :
    (∑ b : Side k, if b.2 = a.2 ∧ b.1 ≠ a.1 then 1 else 0) = k - 1 := by
  simpa only [eq_comm, ne_comm] using regular_interlayer a

private theorem sum_succ_layer (h : Layer g) (d : ℕ) :
    (∑ j : Layer g, if h.val + 1 = j.val then d else 0) =
      if h.val = g then 0 else d := by
  by_cases hh : h.val = g
  · rw [ite_eq_left hh]
    apply Finset.sum_eq_zero
    intro j _
    have hj := j.isLt
    simp [show h.val + 1 ≠ j.val by omega]
  · let j₀ : Layer g := ⟨h.val + 1, by have := h.isLt; omega⟩
    rw [ite_eq_right hh, Finset.sum_eq_single j₀]
    · simp [j₀]
    · intro j _ hj
      have hne : h.val + 1 ≠ j.val := fun he => hj (Fin.ext he.symm)
      simp [hne]
    · simp

private theorem sum_pred_layer (h : Layer g) (d : ℕ) :
    (∑ j : Layer g, if j.val + 1 = h.val then d else 0) =
      if h.val = 0 then 0 else d := by
  by_cases hh : h.val = 0
  · simp [hh]
  · let j₀ : Layer g := ⟨h.val - 1, by have := h.isLt; omega⟩
    rw [ite_eq_right hh, Finset.sum_eq_single j₀]
    · have he : j₀.val + 1 = h.val := by dsimp [j₀]; omega
      simp [he]
    · intro j _ hj
      have hne : j.val + 1 ≠ h.val := by
        intro he
        apply hj
        apply Fin.ext
        dsimp [j₀]; omega
      simp [hne]
    · simp

private theorem sum_val_layer (x : Layer g) (d : ℕ) :
    (∑ j : Layer g, if j.val = x.val then d else 0) = d := by
  simp [Fin.val_inj]

private theorem sum_val_layer' (x : Layer g) (d : ℕ) :
    (∑ j : Layer g, if x.val = j.val then d else 0) = d := by
  simp [Fin.val_inj]

@[simp] theorem flow_outdeg_src :
    (flow g k).outdeg Vertex.src = supply g k := by
  unfold DiGraph.outdeg
  rw [sum_vertex]
  simp only [flow, flowCap, Finset.sum_const_zero, zero_add, add_zero, Fintype.sum_prod_type]
  simp only [ite_not, Finset.sum_const, card_univ,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, mul_one]
  rw [Fin.sum_univ_succ]
  simp [supply, mul_comm, add_comm]

@[simp] theorem flow_indeg_src : (flow g k).indeg Vertex.src = 0 := by
  unfold DiGraph.indeg
  rw [sum_vertex]
  simp [flow, flowCap]

@[simp] theorem flow_indeg_left (h : Layer g) (a : Side k) :
    (flow g k).indeg (.left h a) = k := by
  unfold DiGraph.indeg
  rw [sum_vertex]
  simp only [flow, flowCap, Finset.sum_const_zero, zero_add, add_zero, Fintype.sum_prod_type]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, sum_tileBackward_right,
    Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  simp

@[simp] theorem flow_outdeg_right (h : Layer g) (b : Side k) :
    (flow g k).outdeg (.right h b) = k := by
  unfold DiGraph.outdeg
  rw [sum_vertex]
  simp only [flow, flowCap, Finset.sum_const_zero, zero_add, add_zero, Fintype.sum_prod_type]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, sum_tileBackward_left,
    Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  simp

private theorem sum_layer_class (f : Layer g × Side k → ℕ) :
    (∑ p, f p) = ∑ j : Layer g, ∑ a : Side k, f (j, a) :=
  Fintype.sum_prod_type f

private theorem sum_feed_class (f : Side k × Fin k → ℕ) :
    (∑ p, f p) = ∑ a : Side k, ∑ j : Fin k, f (a, j) :=
  Fintype.sum_prod_type f

private theorem sum_drain_class (f : Side k × Fin (k - 1) → ℕ) :
    (∑ p, f p) = ∑ a : Side k, ∑ j : Fin (k - 1), f (a, j) :=
  Fintype.sum_prod_type f

@[simp] theorem flow_outdeg_left (h : Layer g) (a : Side k) :
    (flow g k).outdeg (.left h a) = k - 1 := by
  unfold DiGraph.outdeg
  rw [sum_vertex]
  simp only [flow, flowCap, Finset.sum_const_zero, zero_add, add_zero,
    sum_layer_class, sum_drain_class]
  simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Finset.sum_ite_eq, mem_univ, ite_true]
  simp only [← ite_and, regular_interlayer]
  rw [sum_succ_layer]
  by_cases hh : h.val = g <;> simp [hh]

@[simp] theorem flow_indeg_right (h : Layer g) (b : Side k) :
    (flow g k).indeg (.right h b) = k := by
  unfold DiGraph.indeg
  rw [sum_vertex]
  simp only [flow, flowCap, Finset.sum_const_zero, zero_add, add_zero,
    sum_layer_class, sum_feed_class]
  simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Finset.sum_ite_eq', mem_univ, ite_true]
  simp only [← ite_and, regular_interlayer']
  rw [sum_pred_layer]
  by_cases hh : h.val = 0
  · simp [hh]
  · have hk : 0 < k := Nat.zero_lt_of_lt b.1.isLt
    simp [hh]; omega

@[simp] theorem flow_outdeg_feed (b : Side k) (j : Fin k) :
    (flow g k).outdeg (.feed b j) = 1 := by
  unfold DiGraph.outdeg
  rw [sum_vertex]
  simp only [flow, flowCap, Finset.sum_const_zero, zero_add, add_zero,
    sum_layer_class]
  simp [ite_and, Finset.sum_ite_irrel, Fin.val_eq_zero_iff]

@[simp] theorem flow_indeg_feed (b : Side k) (j : Fin k) :
    (flow g k).indeg (.feed b j) = 1 := by
  unfold DiGraph.indeg
  rw [sum_vertex]
  simp [flow, flowCap]

@[simp] theorem flow_outdeg_drain (a : Side k) (j : Fin (k - 1)) :
    (flow g k).outdeg (.drain a j) = 1 := by
  unfold DiGraph.outdeg
  rw [sum_vertex]
  simp [flow, flowCap]

@[simp] theorem flow_indeg_drain (a : Side k) (j : Fin (k - 1)) :
    (flow g k).indeg (.drain a j) = 1 := by
  unfold DiGraph.indeg
  rw [sum_vertex]
  simp only [flow, flowCap, Finset.sum_const_zero, zero_add, add_zero,
    sum_layer_class]
  calc
    _ = ∑ j : Layer g, if j.val = g then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j.val = g <;> simp [hj]
    _ = 1 := sum_val_layer (Fin.last g) 1

@[simp] theorem flow_outdeg_amp (j : Fin (supply g k)) :
    (flow g k).outdeg (.amp j) = 0 := by
  unfold DiGraph.outdeg
  rw [sum_vertex]
  simp [flow, flowCap]

@[simp] theorem flow_indeg_amp (j : Fin (supply g k)) :
    (flow g k).indeg (.amp j) = 0 := by
  unfold DiGraph.indeg
  rw [sum_vertex]
  simp [flow, flowCap]

end CutQueryComplexity.Cut48.SingleSource.Serial
