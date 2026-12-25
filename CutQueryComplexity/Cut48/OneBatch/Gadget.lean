import CutQueryComplexity.Graph.Integral
import Mathlib.Tactic

/-! # The public-degree three-clique INDEX family -/

namespace CutQueryComplexity.Cut48.OneBatch
open scoped Classical
noncomputable section

abbrev CliqueSize (k : ℕ) := 4 * k + 4
abbrev Vertex (k : ℕ) :=
  (Fin 3 × Fin (CliqueSize k)) ⊕ ((Fin k × Bool) ⊕ (Fin k × Bool))
abbrev Address (k : ℕ) := Fin k × Fin k
abbrev Table (k : ℕ) := Address k → Bool

abbrev C {k : ℕ} (g : Fin 3) (u : Fin (CliqueSize k)) : Vertex k :=
  .inl (g, u)
abbrev L {k : ℕ} (i : Fin k) (b : Bool) : Vertex k := .inr (.inl (i, b))
abbrev R {k : ℕ} (j : Fin k) (b : Bool) : Vertex k := .inr (.inr (j, b))

@[simp] theorem card_vertex (k : ℕ) : Fintype.card (Vertex k) = 16 * k + 12 := by
  simp [Vertex, CliqueSize]
  omega

/-- The first or second live clique is selected by one left and one right coordinate. -/
def primary {k : ℕ} (a : Address k) : Vertex k → Fin 3
  | .inl (g, _) => g
  | .inr (.inl (i, b)) => if i = a.1 ∧ b = false then 1 else 0
  | .inr (.inr (j, b)) => if j = a.2 ∧ b = false then 1 else 0

/-- Orient all data arcs from left to right. -/
def dataArc {k : ℕ} (x : Table k) : Vertex k → Vertex k → ℝ
  | .inr (.inl (i, b)), .inr (.inr (j, c)) => if c = (b ^^ x (i, j)) then 1 else 0
  | _, _ => 0

/-- Orient clique edges in increasing vertex order, spokes from data to clique, and
    bridges in increasing clique order. -/
def knownArc {k : ℕ} (a : Address k) : Vertex k → Vertex k → ℝ
  | .inl (g, u), .inl (h, v) =>
      if (g = h ∧ u < v) ∨
        (g = 0 ∧ h = 1 ∧ u = 0 ∧ v = 0) ∨
        (g = 1 ∧ h = 2 ∧ u = v ∧ u.val < 2*k) then 1 else 0
  | .inr (.inl (i, b)), .inl (g, _) => if primary a (L i b) = g then 1 else 0
  | .inr (.inr (j, b)), .inl (g, _) => if primary a (R j b) = g then 1 else 0
  | _, _ => 0

def ofOriented {V : Type*} (f : V → V → ℝ) (hn : ∀ u v, 0 ≤ f u v)
    (hz : ∀ v, f v v = 0) : WeightedGraph V where
  w u v := f u v + f v u
  symm _ _ := add_comm _ _
  nonneg u v := add_nonneg (hn u v) (hn v u)
  diag u := by simp [hz u]

def dataGraph {k : ℕ} (x : Table k) : WeightedGraph (Vertex k) :=
  ofOriented (dataArc x)
    (by intro u v; rcases u with u | (u | u) <;> rcases v with v | (v | v) <;>
        rcases u with ⟨_,_⟩ <;> rcases v with ⟨_,_⟩ <;> simp [dataArc] <;>
        split <;> norm_num)
    (by intro v; rcases v with v | v; · rcases v with ⟨_,_⟩; rfl
        rcases v with v | v <;> rcases v with ⟨_,_⟩ <;> rfl)

def knownGraph {k : ℕ} (a : Address k) : WeightedGraph (Vertex k) :=
  ofOriented (knownArc a)
    (by intro u v; rcases u with u | (u | u) <;> rcases v with v | (v | v) <;>
        rcases u with ⟨_,_⟩ <;> rcases v with ⟨_,_⟩ <;> simp [knownArc] <;>
        split <;> norm_num)
    (by intro v; rcases v with ⟨g,u⟩ | (⟨i,b⟩ | ⟨j,c⟩)
        · fin_cases g <;> simp [knownArc]
        · rfl
        · rfl)

def graph {k : ℕ} (x : Table k) (a : Address k) : WeightedGraph (Vertex k) :=
  (dataGraph x).add (knownGraph a)

@[simp] theorem graph_cut {k : ℕ} (x : Table k) (a : Address k) (S : Finset (Vertex k)) :
    (graph x a).cut S = (dataGraph x).cut S + (knownGraph a).cut S := by
  simp [graph]

/-- Pull a set of clique locations back to the full vertex set. -/
def canonical {k : ℕ} (a : Address k) (U : Finset (Fin 3)) : Finset (Vertex k) :=
  Finset.univ.filter fun v => primary a v ∈ U

@[simp] theorem mem_canonical {k : ℕ} (a : Address k) (U : Finset (Fin 3)) (v : Vertex k) :
    v ∈ canonical a U ↔ primary a v ∈ U := by simp [canonical]

theorem canonical_compl {k : ℕ} (a : Address k) (U : Finset (Fin 3)) :
    canonical a Uᶜ = (canonical a U)ᶜ := by ext v; simp


/-- Split the weight sum over originally oriented edges without double counting. -/
theorem ofOriented_cut {V : Type*} [Fintype V] [DecidableEq V] (f : V → V → ℝ)
    (hn : ∀ u v, 0 ≤ f u v) (hz : ∀ v, f v v = 0) (S : Finset V) :
    (ofOriented f hn hz).cut S =
      ∑ u, ∑ v, if (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S) then f u v else 0 := by
  rw [WeightedGraph.cut_eq_sum_ite]
  simp only [ofOriented]
  simp_rw [show ∀ (P : Prop) [Decidable P] (x y : ℝ),
      (if P then x + y else 0) = (if P then x else 0) + (if P then y else 0) from
      fun P _ x y => by split <;> simp_all, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun u v => if u ∈ S ∧ v ∉ S then f v u else 0)]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]

theorem graph_w_unit {k : ℕ} (x : Table k) (a : Address k) (u v : Vertex k) :
    (graph x a).w u v = 0 ∨ (graph x a).w u v = 1 := by
  rcases u with (⟨g,p⟩ | (⟨i,b⟩ | ⟨j,c⟩)) <;>
  rcases v with (⟨h,q⟩ | (⟨i',b'⟩ | ⟨j',c'⟩)) <;>
  simp [graph, dataGraph, knownGraph, ofOriented, dataArc, knownArc] <;>
  try exact em' _
  all_goals split_ifs <;> simp_all
  fin_cases g <;> fin_cases h <;> simp_all <;> omega



private theorem sum_right_label (b z : Bool) :
    (∑ c : Bool, if c = (b ^^ z) then (1 : ℝ) else 0) = 1 := by
  cases b <;> cases z <;> norm_num [Fintype.sum_bool]

private theorem sum_left_label (b z : Bool) :
    (∑ c : Bool, if b = (c ^^ z) then (1 : ℝ) else 0) = 1 := by
  cases b <;> cases z <;> norm_num [Fintype.sum_bool]

@[simp] theorem data_degree_left {k : ℕ} (x : Table k) (i : Fin k) (b : Bool) :
    (dataGraph x).degree (L i b) = k := by
  simp only [L, WeightedGraph.degree, Fintype.sum_sum_type, dataGraph, ofOriented, dataArc,
    add_zero, zero_add, Finset.sum_const_zero, Fintype.sum_prod_type]
  calc
    _ = ∑ _ : Fin k, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      exact sum_right_label b (x (i,j))
    _ = _ := by simp

@[simp] theorem data_degree_right {k : ℕ} (x : Table k) (j : Fin k) (b : Bool) :
    (dataGraph x).degree (R j b) = k := by
  simp only [R, WeightedGraph.degree, Fintype.sum_sum_type, dataGraph, ofOriented, dataArc,
    add_zero, zero_add, Finset.sum_const_zero, Fintype.sum_prod_type]
  calc
    _ = ∑ _ : Fin k, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact sum_left_label b (x (i,j))
    _ = _ := by simp

@[simp] theorem data_degree_clique {k : ℕ} (x : Table k) (g : Fin 3)
    (u : Fin (CliqueSize k)) : (dataGraph x).degree (C g u) = 0 := by
  simp [C, WeightedGraph.degree, dataGraph, ofOriented, dataArc]

/-- The hidden data contribution to the cut on the two selected vertices. -/
theorem data_cut_selected {k : ℕ} (x : Table k) (a : Address k) :
    (dataGraph x).cut {L a.1 false, R a.2 false} =
      2 * (k : ℝ) - 2 * (if x a then 0 else 1) := by
  have hne : L a.1 false ≠ R a.2 false := by simp [L, R]
  have h := (dataGraph x).cut_add_internal {L a.1 false, R a.2 false}
  have hval : (dataGraph x).w (L a.1 false) (R a.2 false) =
      (if x a then 0 else 1) := by
    rcases a with ⟨i,j⟩
    cases hv : x (i,j) <;> simp [dataGraph, ofOriented, dataArc, hv]
  simp [Finset.sum_pair hne, (dataGraph x).diag, (dataGraph x).symm (R a.2 false) (L a.1 false),
     hval] at h
  linarith

end
end CutQueryComplexity.Cut48.OneBatch
