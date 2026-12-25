import CutQueryComplexity.Cut48.SingleSource.Capacity
import CutQueryComplexity.Cut48.SingleSource.Decision

set_option autoImplicit false

namespace CutQueryComplexity.Cut48.SingleSource.Serial

open Finset

variable {g k : ℕ}

/-- The fixed saturating flow in the center: backward tile arcs, forward interlayer arcs,
and the public feed and drain paths; unused backward interlayer and amplifier arcs are omitted. -/
def flowCap : Vertex g k → Vertex g k → ℕ
  | .src, .feed _ _ => 1
  | .src, .right h _ => if h.val ≠ 0 then 1 else 0
  | .feed a _, .right h b => if h.val = 0 ∧ a = b then 1 else 0
  | .right j b, .left h a => if h = j then tileBackward 0 a.2 b.2 else 0
  | .left h a, .right j b => if h.val + 1 = j.val ∧ a.2 = b.2 ∧ a.1 ≠ b.1 then 1 else 0
  | .left h a, .drain b _ => if h.val = g ∧ a = b then 1 else 0
  | .drain _ _, .snk => 1
  | _, _ => 0

def flow (g k : ℕ) : DiGraph (Vertex g k) where
  c := flowCap
  diag v := by cases v <;> rfl

theorem flow_le_graph (u v : Vertex g k) : (flow g k).c u v ≤ (graph g k 0).c u v := by
  change flowCap u v ≤ _
  cases u <;> cases v <;>
    (try simp only [graph_cap_lr, graph_cap_rl]) <;>
    simp [flowCap, graph, family, publicGraph, publicCap,
      tileCap, arc, L, R] <;>
    split_ifs <;> simp_all <;> omega

theorem cut_ge_supply_of_snk (S : Finset (Vertex g k)) (h : Layer g) (b : Side k)
    (hs : Vertex.snk ∈ S) (ht : Vertex.right h b ∉ S) :
    supply g k ≤ (graph g k 0).out S := by
  apply amplifier_lower (graph g k 0) S hs ht Vertex.amp
  · intro i j he; cases he; rfl
  · intro i; simp
  · intro i; simp [graph, family, publicGraph, publicCap, tileCap, arc, L, R]
  · intro i; simp [graph, family, publicGraph, publicCap, tileCap, arc, L, R]

/-- Every left vertex at or after the target layer has one forward residual arc to that
target. Same-layer arcs combine unused forward and reversed saturated backward capacity. -/
theorem late_residual (h j : Layer g) (a b : Side k) (hh : j.val ≤ h.val) :
    1 ≤ (unused (graph g k 0) (flow g k)).c (.left h a) (.right j b) +
      (flow g k).c (.right j b) (.left h a) := by
  change 1 ≤ (graph g k 0).c (.left h a) (.right j b) -
    flowCap (.left h a) (.right j b) + flowCap (.right j b) (.left h a)
  rw [graph_cap_lr]
  have hn : h.val + 1 ≠ j.val := by omega
  by_cases he : h = j
  · subst j
    simp [flowCap, tile_sym_center]
  · have hj : j.val < h.val := by
      apply lt_of_le_of_ne hh
      exact fun hEq => he (Fin.ext hEq.symm)
    simp [flowCap, publicCap, he, hn, hj]

/-- In the explicit simple family, the only assumptions left are the two
centered min-cut obligations. -/
theorem certificate_count_serial
    (center : Meets Vertex.src (targets g k) threshold (graph g k 0))
    (tight : ∀ (i : Tile g k) a b,
      (graph g k 0).out (witness i a b) = threshold (R i b))
    (Q : Finset (Finset (Vertex g k)))
    (cert : Certifies (Meets Vertex.src (targets g k) threshold) (graph g k 0) Q) :
    2 ^ ((g + 1) * k ^ 2) ≤ (Fintype.card (Vertex g k) ^ 2 + 1) ^ Q.card :=
  certificate_count_of_center (fun z _ => graph_simple z) center tight Q cert

theorem decisionTree_count_serial
    (center : Meets Vertex.src (targets g k) threshold (graph g k 0))
    (tight : ∀ (i : Tile g k) a b,
      (graph g k 0).out (witness i a b) = threshold (R i b))
    {q : ℕ} (tree : DTree (Finset (Vertex g k)) ℕ Bool q)
    (correct : ∀ G : DiGraph (Vertex g k), G.Simple →
      (tree.eval G.out = true ↔ Meets Vertex.src (targets g k) threshold G)) :
    2 ^ ((g + 1) * k ^ 2) ≤ (Fintype.card (Vertex g k) ^ 2 + 1) ^ q := by
  obtain ⟨Q, hQ, hc⟩ := certificate_of_decisionTree _ tree correct (graph g k 0) (graph_simple 0)
  exact (certificate_count_serial center tight Q hc).trans (Nat.pow_le_pow_right (by omega) hQ)

end CutQueryComplexity.Cut48.SingleSource.Serial
