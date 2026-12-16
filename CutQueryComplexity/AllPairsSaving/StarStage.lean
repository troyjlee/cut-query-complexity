import CutQueryComplexity.AllPairsSaving.GroupCalls
import CutQueryComplexity.AllPairsSaving.SinglePair
import CutQueryComplexity.UnitAllPairsMinCut.FriendlyPartition

/-! # The exact star below a friendliness threshold ([RAP] Theorem 7 as used in [LS])

Milestone M5 of `docs/RANDOMIZED_GOMORY_HU_PLAN.md`, step 2. On a vertex type `W` with `N`
vertices (the padded graph in the endpoint), given an explicit graph `H` of quality `a` on `W`
(`UnitGlobalMinCut.Quality G id H a`, `a ≥ 0`), a threshold `w` and parameters `θ ≥ a·w`,
`θ ≥ 0`, `t ≥ 1` with `θ ≤ t²`:

* `wPass H t θ`: the offline leaves `leafMap id H t θ`, then validated degrees (`degreeQ`) and
  validated rectangles from each vertex to the outside of its leaf (`rectQ`), and the library's
  shaving at `τ = t` (`AllPairs.shaveMap`); `4N` queries. The friendly pass of M1
  (`UnitAllPairsMinCut.friendlyPass`) is the case `w = 2N`. `wPass_spec`: the block map respects
  every friendly shore of value at most `w` (`PreservesFriendlyUpTo`), and its ordered boundary is
  at most `218 N t`.
* `starStage H t θ M β`: then the M2 decoder against the M3 family `graphFamily q q M` (with the
  order and block parts empty, all interblock edges in the small part, `M ≥ 218 N t`), and `N`
  validated degrees; the output is the public star `publicStar q R d`. `starStage_spec`: if
  `N ≥ 2`, `M ≥ 218 N t` and `β ≥ 14 (N^{3/2} + M log 2N)` (enough candidate signatures for the
  decoder; with smaller `β` it can return `none` on a simple graph), then on a simple graph the
  output is `some (star G q)` with `q` as above. The endpoint takes these values.
  `starStage_cost`: at most `5N + decBudget W β` queries on every oracle, for every `β`.

[LS] pads each vertex with a private four-clique before the star; the formalization pads with
triangles (`AllPairs.Padding`, minimum degree two), as M1 does, and the endpoint applies this stage
to the triangle-padded graph.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CutQueryComplexity.AllPairsSaving

open WeightedGraph Finset AllPairsAudit AllPairs UnitGlobalMinCut InterblockDecode Search
open UnitAllPairsMinCut (degreeQ rectQ degreeQ_eval degreeQ_cost rectQ_eval rectQ_cost
  crossNat_singleton)
open scoped Classical
noncomputable section

variable {W : Type} [Fintype W] [DecidableEq W]

/-! ## The pass at a threshold -/

/-- The offline leaves at size `t` and threshold `θ`. -/
def wLeaves (H : WeightedGraph W) (t : ℕ) (θ : ℝ) : W → W := leafMap id H t θ

/-- **The pass at a threshold**: validated degrees and leaf boundaries, then shaving the leaves
at `τ = t`; `4N` queries. -/
def wPass (H : WeightedGraph W) (t : ℕ) (θ : ℝ) : Comp (Finset W) ℝ (W → W) :=
  (Comp.tabulate (fun v => (degreeQ v).bind fun d =>
      (rectQ {v} (fiber (wLeaves H t θ) (wLeaves H t θ v))ᶜ).map fun bd => (d, bd))
    univ.toList).map fun tab =>
    AllPairs.shaveMap (wLeaves H t θ) (fun v => (((tab v).getD (0, 0)).1 : ℝ))
      (fun v => (((tab v).getD (0, 0)).2 : ℝ)) t

theorem wPass_eval {G : WeightedGraph W} (hG : Unweighted G) (H : WeightedGraph W) (t : ℕ)
    (θ : ℝ) :
    (wPass H t θ).eval G.cut =
      (shaveProgram (wLeaves H t θ) (t : ℝ)).eval G.cut := by
  rw [shaveProgram_eval]
  simp only [wPass, Comp.eval_map, Comp.eval_tabulate,
    UnitAllPairsMinCut.ite_true_of (mem_toList.mpr (mem_univ _)), Option.getD_some, Comp.eval_bind]
  congr 1
  · funext v; exact degreeQ_eval hG v
  · funext v
    rw [rectQ_eval hG (disjoint_singleton_left.mpr (by simp)), crossNat_singleton,
      UnitAllPairsMinCut.incident_eq_card hG]

theorem wPass_cost (H : WeightedGraph W) (t : ℕ) (θ : ℝ) (o : Finset W → ℝ) :
    (wPass H t θ).cost o = 4 * Fintype.card W := by
  simp only [wPass, Comp.cost_map, Comp.cost_tabulate, Comp.cost_bind, degreeQ_cost, rectQ_cost,
    sum_map_toList, sum_const, card_univ, smul_eq_mul]
  ring

/-- **The pass at a threshold.** The block map respects every friendly shore of value at most
`w`, and its ordered boundary is at most `218 N t`. -/
theorem wPass_spec {G H : WeightedGraph W} (hG : Unweighted G) {a w θ : ℝ} {t : ℕ}
    (ha : 0 ≤ a) (ht : 1 ≤ t) (hq : Quality G id H a) (haw : a * w ≤ θ)
    (hθ0 : 0 ≤ θ) (hθt : θ ≤ (t : ℝ) * t) :
    PreservesFriendlyUpTo G ((wPass H t θ).eval G.cut) w ∧
      (∑ b, G.cut (fiber ((wPass H t θ).eval G.cut) b)) ≤ 218 * Fintype.card W * t := by
  set N := Fintype.card W
  set ℓ := wLeaves H t θ
  have heval0 : (wPass H t θ).eval G.cut = (shaveProgram ℓ (t : ℝ)).eval G.cut :=
    wPass_eval hG H t θ
  have heval : (wPass H t θ).eval G.cut =
      AllPairs.shaveMap ℓ G.degree (boundaryTable G ℓ) (t : ℝ) :=
    heval0.trans (shaveProgram_eval G ℓ _)
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  refine ⟨?_, ?_⟩
  · intro S hf hcut
    rw [heval]
    have hSp : Respects (id : W → W) S := fun u v h => by rw [show u = v from h]
    have hH : H.cut (S.image id) ≤ θ := by
      have h := (hq (S.image id)).2
      rw [pull_image_of_respects hSp] at h
      calc H.cut (S.image id) ≤ a * G.cut S := h
        _ ≤ a * w := mul_le_mul_of_nonneg_left hcut ha
        _ ≤ θ := haw
    exact shave_respects hG (by positivity) (by linarith) (leafMap_leaf id H t θ) hSp hf hH
  · have huniv : H.cut ((univ : Finset W).image id) ≤ 0 := by
      have h := (hq ((univ : Finset W).image id)).2
      rwa [pull_image_of_respects (respects_univ id), G.cut_univ, mul_zero] at h
    have hleaf := leaf_boundary_le (t := t) (θ := θ) hθ0 (fun T => (hq T).1) huniv
    have hshave := shaveProgram_boundary_le G ℓ (τ := (t : ℝ)) (by positivity)
    have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hfrac : 2 * θ * N / ((t : ℝ) + 1) ≤ 2 * N * t := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    rw [heval0]
    have hl : (∑ b, G.cut (fiber ℓ b)) ≤ 2 * N * t := hleaf.trans hfrac
    nlinarith

/-! ## Counting interblock edges -/

/-- The edges between different blocks number at most the ordered boundary. -/
theorem card_cross_edges_le {G : WeightedGraph W} (hG : Unweighted G) (q : W → W) :
    ((edgesOf G ∩ crossPairs q).card : ℝ) ≤ ∑ b, G.cut (fiber q b) := by
  set T : W → Finset (W × W) := fun b =>
    ((fiber q b) ×ˢ (fiber q b)ᶜ).filter fun x => G.w x.1 x.2 = 1
  have hsub : edgesOf G ∩ crossPairs q ⊆
      univ.biUnion fun b => (T b).image fun x => s(x.1, x.2) := by
    intro e he
    induction e using Sym2.ind with
    | h u v =>
      obtain ⟨hE, hC⟩ := mem_inter.mp he
      obtain ⟨-, hw⟩ := mk_mem_edgesOf.mp hE
      obtain ⟨-, hq⟩ := mk_mem_crossPairs.mp hC
      refine mem_biUnion.mpr ⟨q u, mem_univ _, mem_image.mpr ⟨(u, v), ?_, rfl⟩⟩
      simp [T, fiber, hw, Ne.symm hq]
  have hT : ∀ b, ((T b).card : ℝ) = G.cut (fiber q b) := by
    intro b
    rw [card_filter, Nat.cast_sum, sum_product, WeightedGraph.cut]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rcases hG u v with h | h <;> simp [h]
  calc ((edgesOf G ∩ crossPairs q).card : ℝ)
      ≤ ((univ.biUnion fun b => (T b).image fun x => s(x.1, x.2)).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ b, (((T b).image fun x => s(x.1, x.2)).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ b, ((T b).card : ℝ) := by
        gcongr with b _
        exact_mod_cast card_image_le
    _ = ∑ b, G.cut (fiber q b) := sum_congr rfl fun b _ => hT b

/-! ## The star stage -/

/-- **The star stage**: the pass, the decoder against the family with every interblock edge in
the small part, and the degrees; the public star. -/
def starStage (H : WeightedGraph W) (t : ℕ) (θ : ℝ) (M : ℕ) (β : ℝ) :
    Comp (Finset W) ℝ (Option (WeightedGraph (W ⊕ W))) :=
  (wPass H t θ).bind fun q =>
    (ofTree (decoder q (graphFamily q q M) β)).bind fun oR =>
      (Comp.tabulate (fun v => degreeQ v) univ.toList).map fun tab =>
        oR.map fun R => publicStar q R (fun v => (((tab v).getD 0 : ℕ) : ℝ))

/-- The decoder's budget on `W` at log-size bound `β`. -/
theorem starStage_cost (H : WeightedGraph W) (t : ℕ) (θ : ℝ) (M : ℕ) (β : ℝ)
    (o : Finset W → ℝ) :
    (starStage H t θ M β).cost o ≤ 5 * Fintype.card W + decBudget W β := by
  simp only [starStage, Comp.cost_bind, Comp.cost_map, wPass_cost, Comp.cost_tabulate,
    degreeQ_cost, List.map_const', List.sum_replicate, length_toList, card_univ, smul_eq_mul,
    mul_one]
  have := ofTree_cost o (decoder ((wPass H t θ).eval o)
    (graphFamily ((wPass H t θ).eval o) ((wPass H t θ).eval o) M) β)
  unfold decBudget
  omega

/-- **The star stage is exact** on a simple graph: it returns the star of `G` on a block map
that respects every friendly shore of value at most `w`. -/
theorem starStage_spec {G H : WeightedGraph W} (hG : Unweighted G) (hN : 2 ≤ Fintype.card W)
    {a w θ : ℝ} {t M : ℕ} {β : ℝ} (ha : 0 ≤ a) (ht : 1 ≤ t) (hq : Quality G id H a)
    (haw : a * w ≤ θ) (hθ0 : 0 ≤ θ) (hθt : θ ≤ (t : ℝ) * t)
    (hM : 218 * Fintype.card W * t ≤ M)
    (hβ : 14 * ((Fintype.card W : ℝ) ^ (3 / 2 : ℝ) + M * Real.log (2 * Fintype.card W)) ≤ β) :
    ∃ q : W → W, PreservesFriendlyUpTo G q w ∧
      (starStage H t θ M β).eval G.cut = some (star G q) := by
  set q := (wPass H t θ).eval G.cut with hqdef
  obtain ⟨hpres, hbd⟩ := wPass_spec hG ha ht hq haw hθ0 hθt
  refine ⟨q, hpres, ?_⟩
  have hN1 : 1 ≤ Fintype.card W := by omega
  have hspec := graphFamily_spec q q M hN1
  -- every interblock edge is in the small part
  have hR : edgesOf G ∩ crossPairs q ∈ smallFamily W M := by
    refine mem_smallFamily.mpr ⟨fun e he => (mem_filter.mp (mem_inter.mp he).1).1, ?_⟩
    have h1 := card_cross_edges_le hG q
    have h2 : ((edgesOf G ∩ crossPairs q).card : ℝ) ≤ M := by
      have : ((218 * Fintype.card W * t : ℕ) : ℝ) ≤ M := by exact_mod_cast hM
      push_cast at this
      linarith
    exact_mod_cast h2
  have hmem : G.residual q ∈ graphFamily q q M :=
    hspec.2.2 G hG ∅ (empty_mem_orderFamily _) ∅ (empty_mem_blockFamily _ _) _ hR
      (by simp [inter_subset_left]) (by simp)
  have hdec := (decoder_spec q (graphFamily q q M) β hN hspec.1 (hspec.2.1.trans hβ) G hG).2 hmem
  simp only [starStage, Comp.eval_bind, Comp.eval_map, ofTree_eval, ← hqdef, hdec,
    Option.map_some, Comp.eval_tabulate, UnitAllPairsMinCut.ite_true_of (mem_toList.mpr (mem_univ _)),
    Option.getD_some]
  congr 1
  have hd : (fun v => (((degreeQ v).eval G.cut : ℕ) : ℝ)) = G.degree :=
    funext fun v => degreeQ_eval hG v
  rw [hd, publicStar_correct]

end

end CutQueryComplexity.AllPairsSaving
