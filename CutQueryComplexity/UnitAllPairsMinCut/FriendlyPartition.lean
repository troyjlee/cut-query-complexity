import CutQueryComplexity.UnitGlobalMinCut.Partition
import CutQueryComplexity.AllPairsAudit.Endpoint
import CutQueryComplexity.UnitAllPairsMinCut.Rect

/-! # The friendly partition pass (plan milestone 2)

A round carries a block map `p : V → V` with `PreservesFriendly G p`: every one-sixth-friendly
shore of cut value at most `2N` is a union of blocks. Given an explicit graph `H` of quality `a`
on the labels of `p` (`UnitGlobalMinCut.Quality G p H a`, `a ≥ 1`), set `θ = 2aN`,
`t = 1 + ⌊√θ⌋`, take the offline leaves `leafMap p H t θ` and shave them at `τ = t` with the
library's `AllPairs.shaveMap`, from validated degrees (`degreeQ`) and validated rectangles from
each vertex to the outside of its leaf (`rectQ`), `4N` queries. On a simple graph this is exactly
`AllPairs.shaveProgram` (`friendlyPass_eval`).

`friendlyPass_spec`: the new block map preserves friendly cuts again (old invariant,
`pull_image_of_respects`, `leafMap_leaf`, `shave_respects`), its ordered boundary is at most
`218 N t` (`leaf_boundary_le` gives `2θN/(t+1) ≤ 2Nt`, `shaveProgram_boundary_le` adds
`49 ×` and `120 N t`), and its nonsingleton blocks carry at most one label or at most
`N/(t+1)` labels (`card_leaves`, `card_pinnedLabels_shave`). `card_pinnedLabels_lt` turns the
last bound into `k' < B` for `B = ⌊√N⌋ + 1`.
-/

set_option autoImplicit false

namespace CutQueryComplexity.UnitAllPairsMinCut

open WeightedGraph Finset AllPairsAudit AllPairs UnitGlobalMinCut
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `θ = 2 a N`. -/
def passTheta (N a : ℕ) : ℕ := 2 * a * N

/-- `t = 1 + ⌊√θ⌋`. -/
def passT (N a : ℕ) : ℕ := 1 + Nat.sqrt (passTheta N a)

theorem passTheta_lt_sq (N a : ℕ) : passTheta N a < passT N a ^ 2 := by
  have h := Nat.lt_succ_sqrt (passTheta N a)
  unfold passT
  nlinarith

/-- The offline leaf map of a pass of quality `a`. -/
def friendlyLeaves (p : V → V) (H : WeightedGraph V) (a : ℕ) : V → V :=
  leafMap p H (passT (Fintype.card V) a) (passTheta (Fintype.card V) a)

/-- **The friendly pass**: validated degrees and leaf boundaries, then shaving the leaves at
`τ = t`; `4N` queries. -/
def friendlyPass (p : V → V) (H : WeightedGraph V) (a : ℕ) : Search.Comp (Finset V) ℝ (V → V) :=
  (Search.Comp.tabulate (fun v => (degreeQ v).bind fun d =>
      (rectQ {v} (fiber (friendlyLeaves p H a) (friendlyLeaves p H a v))ᶜ).map fun bd => (d, bd))
    univ.toList).map fun tab =>
    shaveMap (friendlyLeaves p H a) (fun v => (((tab v).getD (0, 0)).1 : ℝ))
      (fun v => (((tab v).getD (0, 0)).2 : ℝ)) (passT (Fintype.card V) a)

theorem incident_eq_card {G : WeightedGraph V} (hG : Unweighted G) (v : V) (S : Finset V) :
    incident G v S = ((S ∩ adj G v).card : ℝ) := by
  have h : incident G v S = G.cross {v} S := by simp [incident, cross]
  rw [h, cross_eq_crossNat hG, crossNat_singleton]

/-- On a simple graph the validated pass is the library's shaving program. -/
theorem friendlyPass_eval {G : WeightedGraph V} (hG : Unweighted G) (p : V → V)
    (H : WeightedGraph V) (a : ℕ) :
    (friendlyPass p H a).eval G.cut =
      (shaveProgram (friendlyLeaves p H a) (passT (Fintype.card V) a)).eval G.cut := by
  rw [shaveProgram_eval]
  simp only [friendlyPass, Search.Comp.eval_map, Search.Comp.eval_tabulate,
    ite_true_of (mem_toList.mpr (mem_univ _)), Option.getD_some, Search.Comp.eval_bind]
  congr 1
  · funext v; exact degreeQ_eval hG v
  · funext v
    rw [rectQ_eval hG (disjoint_singleton_left.mpr (by simp)), crossNat_singleton,
      incident_eq_card hG]

theorem friendlyPass_cost (p : V → V) (H : WeightedGraph V) (a : ℕ) (o : Finset V → ℝ) :
    (friendlyPass p H a).cost o = 4 * Fintype.card V := by
  simp only [friendlyPass, Search.Comp.cost_map, Search.Comp.cost_tabulate,
    Search.Comp.cost_bind, degreeQ_cost, rectQ_cost, sum_map_toList, sum_const, card_univ,
    smul_eq_mul]
  ring

/-- **One friendly pass.** -/
theorem friendlyPass_spec {G H : WeightedGraph V} (hG : Unweighted G) {p : V → V} {a : ℕ}
    (ha : 1 ≤ a) (hp : PreservesFriendly G p) (hq : Quality G p H a) :
    PreservesFriendly G ((friendlyPass p H a).eval G.cut) ∧
      (∑ b, G.cut (fiber ((friendlyPass p H a).eval G.cut) b)) ≤
        218 * Fintype.card V * passT (Fintype.card V) a ∧
      ((pinnedLabels ((friendlyPass p H a).eval G.cut)).card ≤ 1 ∨
        (passT (Fintype.card V) a + 1) *
          (pinnedLabels ((friendlyPass p H a).eval G.cut)).card ≤ Fintype.card V) := by
  set N := Fintype.card V
  set t := passT N a
  set θ := passTheta N a
  set ℓ := friendlyLeaves p H a
  have heval0 : (friendlyPass p H a).eval G.cut = (shaveProgram ℓ (t : ℝ)).eval G.cut :=
    friendlyPass_eval hG p H a
  have heval : (friendlyPass p H a).eval G.cut =
      shaveMap ℓ G.degree (boundaryTable G ℓ) (t : ℝ) := heval0.trans (shaveProgram_eval G ℓ _)
  have ht1 : 1 ≤ t := by simp [t, passT]
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hθR : (θ : ℝ) = 2 * a * N := by simp [θ, passTheta]
  refine ⟨?_, ?_, ?_⟩
  · intro S hf hcut
    rw [heval]
    have hSp := hp S hf hcut
    have hH : H.cut (S.image p) ≤ θ := by
      have h := (hq (S.image p)).2
      rw [pull_image_of_respects hSp] at h
      rw [hθR]
      calc H.cut (S.image p) ≤ a * G.cut S := h
        _ ≤ a * (2 * N) := mul_le_mul_of_nonneg_left hcut (by positivity)
        _ = 2 * a * N := by ring
    exact shave_respects hG (by positivity) (by linarith) (leafMap_leaf p H t θ) hSp hf hH
  · have huniv : H.cut ((univ : Finset V).image p) ≤ 0 := by
      have h := (hq ((univ : Finset V).image p)).2
      rwa [pull_image_of_respects (respects_univ p), G.cut_univ, mul_zero] at h
    have hleaf := leaf_boundary_le (t := t) (θ := (θ : ℝ)) (by positivity)
      (fun T => (hq T).1) huniv
    have hshave := shaveProgram_boundary_le G ℓ (τ := (t : ℝ)) (by positivity)
    have hsq : (θ : ℝ) ≤ t * t := by
      have := passTheta_lt_sq N a
      have h' : θ ≤ t * t := by simp only [θ, t]; nlinarith
      exact_mod_cast h'
    have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hfrac : 2 * (θ : ℝ) * N / ((t : ℝ) + 1) ≤ 2 * N * t := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    rw [heval0]
    have hl : (∑ b, G.cut (fiber ℓ b)) ≤ 2 * N * t := hleaf.trans hfrac
    nlinarith
  · rw [heval]
    have hp' := card_pinnedLabels_shave ℓ G.degree (boundaryTable G ℓ) (t : ℝ)
    rcases card_leaves p H t θ with h | h
    · exact Or.inl (hp'.trans h)
    · exact Or.inr ((Nat.mul_le_mul_left _ hp').trans h)

/-- With `B = ⌊√N⌋ + 1`, a pass of quality `a ≥ 1` leaves fewer than `B` labels on
nonsingleton blocks (or at most one). -/
theorem card_pinnedLabels_le_B {N a k : ℕ} (ha : 1 ≤ a)
    (h : k ≤ 1 ∨ (passT N a + 1) * k ≤ N) : k ≤ Nat.sqrt N + 1 := by
  rcases h with h | h
  · omega
  · have hs : Nat.sqrt N ≤ Nat.sqrt (passTheta N a) :=
      Nat.sqrt_le_sqrt (by unfold passTheta; nlinarith)
    have hlt := Nat.lt_succ_sqrt N
    have hB : Nat.sqrt N + 1 ≤ passT N a + 1 := by unfold passT; omega
    by_contra hk
    push Not at hk
    have : (passT N a + 1) * (Nat.sqrt N + 1) < (passT N a + 1) * k :=
      Nat.mul_lt_mul_of_pos_left hk (by omega)
    nlinarith

end

end CutQueryComplexity.UnitAllPairsMinCut
