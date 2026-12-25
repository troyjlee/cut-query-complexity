import CutQueryComplexity.Cut48.SingleSource.Serial

set_option autoImplicit false

/-! # Simple-graph legality for the concrete serial layout -/

namespace CutQueryComplexity.Cut48.SingleSource.Serial

open Finset

variable {g k : ℕ}

private theorem tileCap_lr (i : Tile g k) (z : ℤ)
    (h j : Layer g) (a b : Side k) :
    tileCap (L i) (R i) z (.left h a) (.right j b) =
      if i = (h, a.1, b.1) ∧ h = j then tileForward z a.2 b.2 else 0 := by
  rcases i with ⟨u, v, w⟩
  rcases a with ⟨a, p⟩
  rcases b with ⟨b, q⟩
  by_cases hu : h = u <;> by_cases hj : j = u <;> by_cases ha : a = v <;> by_cases hb : b = w <;>
    cases p <;> cases q <;>
    simp_all [tileCap, arc, L, R, eq_comm]

private theorem tileCap_rl (i : Tile g k) (z : ℤ)
    (h j : Layer g) (a b : Side k) :
    tileCap (L i) (R i) z (.right j b) (.left h a) =
      if i = (h, a.1, b.1) ∧ h = j then tileBackward z a.2 b.2 else 0 := by
  rcases i with ⟨u, v, w⟩
  rcases a with ⟨a, p⟩
  rcases b with ⟨b, q⟩
  by_cases hu : h = u <;> by_cases hj : j = u <;> by_cases ha : a = v <;> by_cases hb : b = w <;>
    cases p <;> cases q <;>
    simp_all [tileCap, arc, L, R, eq_comm]

theorem graph_cap_lr (z : Tile g k → ℤ) (h j : Layer g) (a b : Side k) :
    (graph g k z).c (.left h a) (.right j b) =
      if h = j then tileForward (z (h, a.1, b.1)) a.2 b.2
      else publicCap (.left h a) (.right j b) := by
  unfold graph family publicGraph
  simp only [tileCap_lr]
  by_cases hj : h = j
  · subst j
    simp only [ite_true]
    have hp : publicCap (.left h a : Vertex g k) (.right h b) = 0 := by
      simp [publicCap]
    rw [hp, zero_add]
    simp only [and_true]
    rw [Finset.sum_ite_eq']
    simp
  · simp [hj]

theorem graph_cap_rl (z : Tile g k → ℤ) (h j : Layer g) (a b : Side k) :
    (graph g k z).c (.right j b) (.left h a) =
      if h = j then tileBackward (z (h, a.1, b.1)) a.2 b.2 else 0 := by
  unfold graph family publicGraph
  simp only [tileCap_rl, publicCap, zero_add]
  by_cases hj : h = j
  · subst j
    simp only [ite_true]
    simp only [and_true]
    rw [Finset.sum_ite_eq']
    simp
  · simp [hj]

private theorem publicCap_le_one (u v : Vertex g k) : publicCap u v ≤ 1 := by
  cases u <;> cases v <;>
    simp [publicCap] <;> split <;> omega

theorem graph_simple (z : Tile g k → ℤ) : (graph g k z).Simple := by
  intro u v
  cases u <;> cases v <;> first
  | rw [graph_cap_lr]; split
    · exact tileForward_le_one _ _ _
    · exact publicCap_le_one _ _
  | rw [graph_cap_rl]; split
    · exact tileBackward_le_one _ _ _
    · omega
  | simpa [graph, family, publicGraph, tileCap, arc, L, R] using publicCap_le_one (g := g) (k := k) _ _

end CutQueryComplexity.Cut48.SingleSource.Serial
