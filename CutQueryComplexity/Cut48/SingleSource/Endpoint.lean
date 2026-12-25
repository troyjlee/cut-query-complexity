import CutQueryComplexity.Cut48.SingleSource.Center

set_option autoImplicit false

namespace CutQueryComplexity.Cut48.SingleSource.Serial

open Finset
variable {g k : ℕ}

/-- Residual support at the center, with reverse flow arcs made explicit. -/
def residualCap : Vertex g k → Vertex g k → ℕ
  | .left h _, .right j _ => if j.val ≤ h.val then 1 else 0
  | .right j b, .left h a => if h.val + 1 = j.val ∧ a.2 = b.2 ∧ a.1 ≠ b.1 then 1 else 0
  | .feed _ _, .src => 1
  | .right h _, .src => if h.val ≠ 0 then 1 else 0
  | .right h b, .feed a _ => if h.val = 0 ∧ a = b then 1 else 0
  | .drain b _, .left h a => if h.val = g ∧ a = b then 1 else 0
  | .snk, .drain _ _ => 1
  | .snk, .amp _ => 1
  | .amp _, .right _ _ => 1
  | _, _ => 0

private theorem residual_lr (h j : Layer g) (a b : Side k) :
    (residual (graph g k 0) (flow g k)).c (.left h a) (.right j b) =
      residualCap (.left h a) (.right j b) := by
  change (graph g k 0).c (.left h a) (.right j b) - flowCap (.left h a) (.right j b) +
    flowCap (.right j b) (.left h a) = _
  rw [graph_cap_lr]
  by_cases hEq : h = j
  · subst j
    simp [residualCap, flowCap, tile_sym_center]
  · have hn : h.val ≠ j.val := fun he => hEq (Fin.ext he)
    by_cases hj : j.val < h.val
    · have hs : h.val + 1 ≠ j.val := by omega
      simp [hEq, flowCap, publicCap, residualCap, hs, hj, Nat.le_of_lt hj]
    · have hle : ¬ j.val ≤ h.val := by omega
      simp [hEq, flowCap, publicCap, residualCap, hj, hle]

private theorem residual_rl (j h : Layer g) (b a : Side k) :
    (residual (graph g k 0) (flow g k)).c (.right j b) (.left h a) =
      residualCap (.right j b) (.left h a) := by
  change (graph g k 0).c (.right j b) (.left h a) - flowCap (.right j b) (.left h a) +
    flowCap (.left h a) (.right j b) = _
  rw [graph_cap_rl]
  simp [residualCap, flowCap]

set_option maxHeartbeats 1600000 in
theorem residual_eq (u v : Vertex g k) :
    (residual (graph g k 0) (flow g k)).c u v = residualCap u v := by
  cases u <;> cases v
  case left.right h a j b => exact residual_lr h j a b
  case right.left j b h a => exact residual_rl j h b a
  all_goals simp [residual, unused, flow, flowCap, graph, family, publicGraph, publicCap,
    tileCap, arc, L, R, residualCap]

private theorem witness_residual_arc (i : Tile g k) (a b : Bool)
    (u v : Vertex g k) (hu : u ∈ witness i a b) (hv : v ∉ witness i a b) :
    residualCap u v = arc 1 (L i a) (R i b) u v := by
  cases u <;> cases v <;>
    simp [witness] at hu hv <;>
    simp [residualCap, arc, L, R] <;>
    (try split_ifs) <;> (try simp_all) <;>
    grind [Fin.ext_iff]

theorem witness_residual_out (i : Tile g k) (a b : Bool) :
    (residual (graph g k 0) (flow g k)).out (witness i a b) = 1 := by
  classical
  let S := witness i a b
  have hL : L i a ∈ S := by simp [L, S, witness]
  have hR : R i b ∉ S := target_not_mem_witness i a b
  unfold DiGraph.out DiGraph.arcs
  change (∑ u ∈ S, ∑ v ∈ Sᶜ, _) = 1
  calc
    _ = ∑ u ∈ S, ∑ v ∈ Sᶜ, arc 1 (L i a) (R i b) u v := by
      refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
      exact (residual_eq u v).trans (witness_residual_arc i a b u v hu (mem_compl.mp hv))
    _ = 1 := by simp [arc, ite_and, hL, hR]

theorem card_left_witness (i : Tile g k) (a b : Bool) :
    ((leftSet g k) ∩ witness i a b).card = i.1.val * (2 * k) + 1 := by
  classical
  have hSet : (leftSet g k) ∩ witness i a b = insert (L i a) (earlierLeft i.1 k) := by
    ext v
    constructor
    · intro hv
      obtain ⟨h, x, rfl⟩ := exists_left_of_mem (mem_inter.mp hv).1
      have hw := (mem_inter.mp hv).2
      simpa [witness, L, or_comm, and_comm] using hw
    · intro hv
      rcases mem_insert.mp hv with rfl | hp
      · simp [L, witness]
      · obtain ⟨p, _, rfl⟩ := mem_image.mp hp
        exact mem_inter.mpr ⟨left_mem_leftSet _ _,
          mem_filter.mpr ⟨mem_univ _, Or.inl p.1.isLt⟩⟩
  rw [hSet, Finset.card_insert_of_notMem, card_earlier]
  simp [L]

theorem witness_tight (i : Tile g k) (a b : Bool) :
    (graph g k 0).out (witness i a b) = threshold (R i b) := by
  have hf := cap_eq_div_plus (graph g k 0) (flow g k) flow_le_graph (witness i a b)
  have hres := witness_residual_out i a b
  rw [residual_out] at hres
  have hdiv := sum_div_on_shore (witness i a b) (src_mem_witness i a b) (by simp [witness])
  rw [card_left_witness] at hdiv
  change (graph g k 0).out (witness i a b) = supply g k - i.1.val * (2 * k)
  omega

/-- Exact finite fixed-source certificate lower bound for the concrete simple graph. -/
theorem certificate_count_unconditional
    (Q : Finset (Finset (Vertex g k)))
    (cert : Certifies (Meets Vertex.src (targets g k) threshold) (graph g k 0) Q) :
    2 ^ ((g + 1) * k ^ 2) ≤ (Fintype.card (Vertex g k) ^ 2 + 1) ^ Q.card :=
  certificate_count_serial center_meets witness_tight Q cert

/-- Also applies to adaptive deterministic decision trees. -/
theorem decisionTree_count_unconditional
    {q : ℕ} (tree : DTree (Finset (Vertex g k)) ℕ Bool q)
    (correct : ∀ G : DiGraph (Vertex g k), G.Simple →
      (tree.eval G.out = true ↔ Meets Vertex.src (targets g k) threshold G)) :
    2 ^ ((g + 1) * k ^ 2) ≤ (Fintype.card (Vertex g k) ^ 2 + 1) ^ q :=
  decisionTree_count_serial center_meets witness_tight tree correct

/-- The integer logarithmic form of the exact finite lower bound. -/
theorem certificate_log_bound
    (Q : Finset (Finset (Vertex g k)))
    (cert : Certifies (Meets Vertex.src (targets g k) threshold) (graph g k 0) Q) :
    (g + 1) * k ^ 2 ≤ Nat.clog 2 (Fintype.card (Vertex g k) ^ 2 + 1) * Q.card := by
  apply (Nat.pow_le_pow_iff_right (show 1 < (2 : ℕ) by decide)).mp
  calc
    _ ≤ (Fintype.card (Vertex g k) ^ 2 + 1) ^ Q.card :=
      certificate_count_unconditional Q cert
    _ ≤ (2 ^ Nat.clog 2 (Fintype.card (Vertex g k) ^ 2 + 1)) ^ Q.card :=
      Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
    _ = _ := (pow_mul _ _ _).symm

end CutQueryComplexity.Cut48.SingleSource.Serial
