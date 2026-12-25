import CutQueryComplexity.Cut48.SingleSource.Assembly
import CutQueryComplexity.Cut48.SingleSource.Ledger

set_option autoImplicit false

/-! # Concrete serial fixed-source layout

There are g+1 layers of size 2k per side. In place of an arbitrary regular
interlayer graph, connect equal Boolean labels in different pairs. This gives
exactly k−1 outgoing and incoming interlayer arcs. -/

namespace CutQueryComplexity.Cut48.SingleSource.Serial

open Finset

abbrev Layer (g : ℕ) := Fin (g + 1)
abbrev Side (k : ℕ) := Fin k × Bool
abbrev Tile (g k : ℕ) := Layer g × Fin k × Fin k

/-- Divergence at the fixed source. -/
def supply (g k : ℕ) : ℕ := 2 * k * k + g * (2 * k)

inductive Vertex (g k : ℕ) where
  | src | snk
  | left (h : Layer g) (a : Side k)
  | right (h : Layer g) (b : Side k)
  | feed (b : Side k) (j : Fin k)
  | drain (a : Side k) (j : Fin (k - 1))
  | amp (j : Fin (supply g k))
  deriving DecidableEq, Fintype

variable {g k : ℕ}

def L (i : Tile g k) (a : Bool) : Vertex g k := .left i.1 (i.2.1, a)
def R (i : Tile g k) (b : Bool) : Vertex g k := .right i.1 (i.2.2, b)

theorem L_ne_R (i : Tile g k) (a b : Bool) : L i a ≠ R i b := by
  simp [L, R]

/-- All arcs besides the variable same-layer tiles. -/
def publicCap : Vertex g k → Vertex g k → ℕ
  | .src, .feed _ _ => 1
  | .src, .right h _ => if h.val ≠ 0 then 1 else 0
  | .feed a _, .right h b => if h.val = 0 ∧ a = b then 1 else 0
  | .left h a, .right j b =>
      if (h.val + 1 = j.val ∧ a.2 = b.2 ∧ a.1 ≠ b.1) ∨ j.val < h.val then 1 else 0
  | .left h a, .drain b _ => if h.val = g ∧ a = b then 1 else 0
  | .drain _ _, .snk => 1
  | .snk, .amp _ => 1
  | .amp _, .right _ _ => 1
  | _, _ => 0

def publicGraph (g k : ℕ) : DiGraph (Vertex g k) where
  c := publicCap
  diag v := by cases v <;> rfl

/-- The actual input digraph, with ternary perturbations on exactly the same-layer tiles. -/
def graph (g k : ℕ) (z : Tile g k → ℤ) : DiGraph (Vertex g k) :=
  family (publicGraph g k) L R L_ne_R z

theorem graph_affine (z : Tile g k → ℤ) (hz : Legal z) (S : Finset (Vertex g k)) :
    ((graph g k z).out S : ℤ) = (graph g k 0).out S +
      ∑ i, coefficient L R S i * z i :=
  family_affine (publicGraph g k) L R L_ne_R z hz S

/-- Witness shore choosing just the single distinguished left endpoint in the target layer. -/
noncomputable def witness (i : Tile g k) (a b : Bool) : Finset (Vertex g k) := by
  classical
  exact univ.filter fun v => match v with
    | .src | .feed _ _ => True
    | .left h x => h.val < i.1.val ∨ (h = i.1 ∧ x = (i.2.1, a))
    | .right h y => h.val < i.1.val ∨ (h = i.1 ∧ y ≠ (i.2.2, b))
    | _ => False

@[simp] theorem src_mem_witness (i : Tile g k) (a b : Bool) :
    Vertex.src ∈ witness i a b := by simp [witness]
@[simp] theorem target_not_mem_witness (i : Tile g k) (a b : Bool) :
    R i b ∉ witness i a b := by simp [witness, R]

theorem coefficient_witness_self (i : Tile g k) (a b : Bool) :
    coefficient L R (witness i a b) i = if a = b then 1 else -1 := by
  have hL : (fun l => decide (L i l ∈ witness i a b)) = (fun l => decide (l = a)) := by
    funext l
    simp [L, witness]
  have hR : (fun r => decide (R i r ∈ witness i a b)) = (fun r => decide (r ≠ b)) := by
    funext r
    simp [R, witness]
  unfold coefficient
  rw [hL, hR, tileCoef_selector]

theorem coefficient_witness_other {i j : Tile g k} (hji : j ≠ i) (a b : Bool) :
    coefficient L R (witness i a b) j = 0 := by
  by_cases he : j.1 = i.1
  · by_cases hl : j.2.1 = i.2.1
    · have hr : j.2.2 ≠ i.2.2 := by
        intro hr
        exact hji (Prod.ext he (Prod.ext hl hr))
      have hR : (fun r => decide (R j r ∈ witness i a b)) = (fun _ => true) := by
        funext r
        simp [R, witness, he, hr]
      unfold coefficient
      rw [hR, tileCoef_const_right]
    · have hL : (fun l => decide (L j l ∈ witness i a b)) = (fun _ => false) := by
        funext l
        simp [L, witness, he, hl]
      unfold coefficient
      rw [hL, tileCoef_const_left]
  · have hR : (fun r => decide (R j r ∈ witness i a b)) =
          (fun _ => decide (j.1.val < i.1.val)) := by
        funext r
        simp [R, witness, he]
    unfold coefficient
    rw [hR, tileCoef_const_right]

/-- The concrete serial witness changes by +zᵢ or −zᵢ and no other tile enters. -/
theorem witness_capacity (z : Tile g k → ℤ) (hz : Legal z) (i : Tile g k) (a b : Bool) :
    ((graph g k z).out (witness i a b) : ℤ) =
      (graph g k 0).out (witness i a b) + (if a = b then 1 else -1) * z i :=
  family_isolates (publicGraph g k) L R L_ne_R i _ _
    (coefficient_witness_self i a b) (fun _j hj => coefficient_witness_other hj a b) z hz

@[simp] theorem card_tile (g k : ℕ) : Fintype.card (Tile g k) = (g + 1) * k ^ 2 := by
  simp [Tile, Layer, pow_two]

/-- Sum decomposition over the seven public vertex classes. -/
def vertexEquiv (g k : ℕ) : Vertex g k ≃ (Unit ⊕ Unit ⊕ (Layer g × Side k) ⊕
      (Layer g × Side k) ⊕ (Side k × Fin k) ⊕ (Side k × Fin (k - 1)) ⊕ Fin (supply g k)) :=
    { toFun := fun
      | .src => .inl ()
      | .snk => .inr (.inl ())
      | .left h a => .inr (.inr (.inl (h, a)))
      | .right h b => .inr (.inr (.inr (.inl (h, b))))
      | .feed b j => .inr (.inr (.inr (.inr (.inl (b, j)))))
      | .drain a j => .inr (.inr (.inr (.inr (.inr (.inl (a, j))))))
      | .amp j => .inr (.inr (.inr (.inr (.inr (.inr j)))))
      invFun := fun
      | .inl () => .src
      | .inr (.inl ()) => .snk
      | .inr (.inr (.inl (h, a))) => .left h a
      | .inr (.inr (.inr (.inl (h, b)))) => .right h b
      | .inr (.inr (.inr (.inr (.inl (b, j))))) => .feed b j
      | .inr (.inr (.inr (.inr (.inr (.inl (a, j)))))) => .drain a j
      | .inr (.inr (.inr (.inr (.inr (.inr j))))) => .amp j
      left_inv := by intro v; cases v <;> rfl
      right_inv := by intro v; rcases v with _ | _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | _ <;> rfl }

/-- The exact vertex budget, including feed, drain and amplifier auxiliaries. -/
theorem card_vertex (g k : ℕ) : Fintype.card (Vertex g k) =
    2 + 2 * ((g + 1) * (2 * k)) + (2 * k) * k +
      (2 * k) * (k - 1) + supply g k := by
  rw [Fintype.card_congr (vertexEquiv g k)]
  simp [Layer, Side]
  ring

/-- The public terminal set and the requested lower cut values for the fixed source. -/
noncomputable def targets (g k : ℕ) : Finset (Vertex g k) :=
  Finset.univ.image (fun p : Layer g × Side k => Vertex.right p.1 p.2)

def threshold (v : Vertex g k) : ℕ :=
  match v with
  | .right h _ => supply g k - h.val * (2 * k)
  | _ => 0

theorem target_mem (i : Tile g k) (b : Bool) : R i b ∈ targets g k := by
  exact Finset.mem_image.mpr ⟨(i.1, i.2.2, b), mem_univ _, rfl⟩

/-- Counting wrapper for the explicit serial family. The graph-specific remaining obligations
are simplicity and the center's min-cut computation, not cut linearity or the isolation. -/
theorem certificate_count_of_center
    (simpG : ∀ z, Legal z → (graph g k z).Simple)
    (center : Meets Vertex.src (targets g k) threshold (graph g k 0))
    (tight : ∀ (i : Tile g k) a b,
      (graph g k 0).out (witness i a b) = threshold (R i b))
    (Q : Finset (Finset (Vertex g k)))
    (cert : Certifies (Meets Vertex.src (targets g k) threshold) (graph g k 0) Q) :
    2 ^ ((g + 1) * k ^ 2) ≤ (Fintype.card (Vertex g k) ^ 2 + 1) ^ Q.card := by
  rw [← card_tile]
  apply terminal_certificate_count (graph g k) simpG (coefficient L R) graph_affine
    Vertex.src (targets g k) threshold center _ Q cert
  intro i sign hsign
  rcases hsign with rfl | rfl
  · refine ⟨R i false, witness i false false, target_mem i false, src_mem_witness _ _ _,
      target_not_mem_witness _ _ _, fun z hz => ?_⟩
    rw [witness_capacity z hz, tight]
    simp
  · refine ⟨R i true, witness i false true, target_mem i true, src_mem_witness _ _ _,
      target_not_mem_witness _ _ _, fun z hz => ?_⟩
    rw [witness_capacity z hz, tight]
    simp

end CutQueryComplexity.Cut48.SingleSource.Serial
