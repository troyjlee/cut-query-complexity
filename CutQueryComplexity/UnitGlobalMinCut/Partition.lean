import CutQueryComplexity.UnitGlobalMinCut.Decode
import CutQueryComplexity.DeterministicAPMCExpansion.Decomposition.PartitionMap
import Mathlib.Order.Partition.Finpartition

/-! # One partition pass (plan milestone 2)

The input is an old block map `p : V → V` (blocks are the fibres) and an explicit weighted graph
`H` on the block labels. Its quality contract, assumed only in the proofs, is
`c_G(p⁻¹T) ≤ c_H(T) ≤ a c_G(p⁻¹T)` for every set of labels `T` (`pull p T = p⁻¹T`).

* **Leaves (offline choice).** A part `W` (a union of old blocks) is *splittable* if it has a
  sub-union `A` of old blocks with more than `t` original vertices on both sides and
  `H`-weight `c_H(p A, p (W \ A)) ≤ θ`. The program runs no splitting procedure. `leafPartition`
  is any partition of all vertices, fixed by choice from `p`, `H`, `t`, `θ`, that satisfies three
  *leaf conditions* (`leafPartition_spec`): every leaf is an unsplittable union of old blocks;
  `Σ_leaves c_H(p U) + 2θ ≤ c_H(p V) + 2θ · #leaves`; and either there is one leaf or every leaf
  has more than `t` vertices. The conditions do not certify a history of legal splits, and the
  proofs use nothing else. `exists_leafPartition` proves that such a partition exists, by strong
  induction on splits that each add at most `2θ` to the total `H`-boundary of the label sets.
  `leafMap p H t θ` is a public map `V → V` whose fibres are the leaves: the library's
  `Decomposition.representative` of `leafPartition`.
* **Leaves.** For a union of old blocks `S` with `c_H(p S) ≤ θ`, the induced bipartition of every
  leaf would be a legal split if both sides had more than `t` vertices (`leaf_side_small`).
  The original interleaf boundary is at most `2θ n / (t + 1)` (`leaf_boundary_le`).
* **Shaving.** The library's `AllPairs.shaveProgram` on the leaf map, with `τ` such that
  `60 τ ≤ d(v)` for every vertex. A kept vertex `v` of a leaf `W` and a friendly set `S ∋ v` have
  `|W ∩ S| ≥ 6τ > t` (`AllPairs.retained_side_card`), so all kept vertices of a leaf lie on one
  side of every one-sixth-friendly union of old blocks `S` with `c_H(p S) ≤ θ` (`shave_respects`).
  Only the boundary test can fail, so shaved vertices satisfy `d(v) < 24 d_out(v)` and the new
  boundary is at most `49` times the leaf boundary (`shave_boundary_le`).
* `pass_spec` packages the pass at `t = ⌊δ/16⌋`, `θ = a δ`, `τ = δ/60`, for a simple graph with
  minimum degree `δ ≥ 1`: respected minimum cuts with both sides of size at least two remain
  respected, the new boundary is at most `1568 a n` (twice `784 a n` interblock edges), and the
  vertices of nonsingleton new blocks carry at most as many labels as there are leaves, with
  `(t + 1) · #leaves ≤ n` unless there is only one leaf. `pass_contract` adds the cap of `3n` cut
  queries for the shaving program, for every answer function.

**Friendliness.** A global minimum cut with both sides of size at least two has
`2 crossing(v) ≤ d(v)` at every vertex (`two_crossing_le_of_isMinCut`: moving one vertex leaves a
proper shore), so it is one-sixth-friendly (`friendly_of_two_crossing`).
-/

set_option autoImplicit false

namespace CutQueryComplexity.UnitGlobalMinCut

open WeightedGraph Finset AllPairsAudit AllPairs
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Friendliness of nontrivial minimum cuts -/

/-- Moving one vertex of a minimum cut with both sides of size at least two leaves a proper shore,
so at most half of each degree crosses. -/
theorem two_crossing_le_of_isMinCut {G : WeightedGraph V} {S : Finset V} (hS : IsMinCut G S)
    (h2 : 2 ≤ S.card) (h2c : 2 ≤ Sᶜ.card) (v : V) : 2 * crossing G S v ≤ G.degree v := by
  have aux : ∀ T : Finset V, IsMinCut G T → 2 ≤ T.card → v ∈ T →
      2 * crossing G T v ≤ G.degree v := by
    intro T hT hTc hv
    have hp : ProperShore (T.erase v) := by
      refine ⟨?_, fun h => hT.1.2 ?_⟩
      · rw [← card_pos, card_erase_of_mem hv]; omega
      · apply eq_univ_of_forall
        intro x
        have hx : x ∈ T.erase v := h ▸ mem_univ x
        exact mem_of_mem_erase hx
    have hc := hT.2 _ hp
    rw [cut_erase G hv] at hc
    linarith
  by_cases hv : v ∈ S
  · exact aux S hS h2 hv
  · have h := aux Sᶜ (AllMinCuts.IsMinCut.compl hS) h2c (mem_compl.mpr hv)
    rwa [crossing_compl] at h

theorem friendly_of_two_crossing {G : WeightedGraph V} {S : Finset V}
    (h : ∀ v, 2 * crossing G S v ≤ G.degree v) : Friendly G S := fun v => by
  have h1 := h v
  have h2 := degree_nonneg G v
  linarith

/-! ## Unions of blocks -/

omit [Fintype V] in
theorem respects_sdiff {p : V → V} {W A : Finset V} (hW : Respects p W) (hA : Respects p A) :
    Respects p (W \ A) := fun u v h => by
  simp only [mem_sdiff, hW u v h, hA u v h]

omit [Fintype V] in
theorem respects_inter {p : V → V} {W A : Finset V} (hW : Respects p W) (hA : Respects p A) :
    Respects p (W ∩ A) := fun u v h => by
  simp only [mem_inter, hW u v h, hA u v h]

omit [Fintype V] in
theorem respects_union {p : V → V} {W A : Finset V} (hW : Respects p W) (hA : Respects p A) :
    Respects p (W ∪ A) := fun u v h => by
  simp only [mem_union, hW u v h, hA u v h]

omit [DecidableEq V] in
theorem respects_univ (p : V → V) : Respects p (univ : Finset V) := fun _ _ _ => by simp

omit [Fintype V] in
theorem image_disjoint_of_respects {p : V → V} {A B : Finset V} (hA : Respects p A)
    (hAB : Disjoint A B) : Disjoint (A.image p) (B.image p) := by
  rw [disjoint_left]
  intro x hxA hxB
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hxA
  obtain ⟨b, hb, hba⟩ := mem_image.mp hxB
  exact disjoint_left.mp hAB ((hA a b hba.symm).mp ha) hb

/-- A union of blocks is the pull-back of its labels. -/
theorem pull_image_of_respects {p : V → V} {S : Finset V} (hS : Respects p S) :
    pull p (S.image p) = S := by
  ext x
  simp only [mem_pull, mem_image]
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact (hS y x hyx).mp hy
  · intro hx
    exact ⟨x, hx, rfl⟩

/-! ## Splitting -/

/-- `W` has a sub-union of old blocks `A` with more than `t` vertices on both sides and
`H`-weight at most `θ` between their labels. -/
def Splittable (p : V → V) (H : WeightedGraph V) (t : ℕ) (θ : ℝ) (W : Finset V) : Prop :=
  ∃ A ⊆ W, Respects p A ∧ t < A.card ∧ t < (W \ A).card ∧
    H.cross (A.image p) ((W \ A).image p) ≤ θ

private def mergePartitions {A B : Finset V}
    (P : Finpartition A) (Q : Finpartition B) (hAB : Disjoint A B) :
    Finpartition (A ∪ B) where
  parts := P.parts ∪ Q.parts
  supIndep := P.supIndep.union Q.supIndep (by
    simpa only [P.sup_parts, Q.sup_parts] using hAB)
  sup_parts := by rw [sup_union, P.sup_parts, Q.sup_parts]; rfl
  bot_notMem := by
    intro h
    rcases mem_union.mp h with h | h
    · exact P.bot_notMem h
    · exact Q.bot_notMem h

omit [Fintype V] in
private theorem disjoint_partition_parts {A B : Finset V}
    (P : Finpartition A) (Q : Finpartition B) (hAB : Disjoint A B) :
    Disjoint P.parts Q.parts := by
  apply disjoint_left.mpr
  intro W hWP hWQ
  have hd : Disjoint W W := hAB.mono (P.le hWP) (Q.le hWQ)
  exact P.ne_bot hWP (disjoint_self.mp hd)

omit [Fintype V] in
/-- A partition with at most one part has the whole set as its part. -/
private theorem card_eq_of_card_parts_le_one {A : Finset V} (P : Finpartition A)
    (h : P.parts.card ≤ 1) {U : Finset V} (hU : U ∈ P.parts) : U.card = A.card := by
  have hs : P.parts = {U} := by
    rw [eq_singleton_iff_unique_mem]
    exact ⟨hU, fun x hx => card_le_one.mp h x hx U hU⟩
  have := P.sum_card_parts
  rw [hs, sum_singleton] at this
  exact this

/-- **Leaf partition.** Every nonempty union of old blocks splits into unsplittable unions of old
blocks. Each split adds at most `2θ` to the total `H`-boundary of the label sets, and once a part
splits all leaves have more than `t` vertices. -/
theorem exists_leafPartition (p : V → V) (H : WeightedGraph V) (t : ℕ) (θ : ℝ) :
    ∀ W : Finset V, W.Nonempty → Respects p W →
      ∃ P : Finpartition W, (∀ U ∈ P.parts, Respects p U ∧ ¬ Splittable p H t θ U) ∧
        (∑ U ∈ P.parts, H.cut (U.image p)) + 2 * θ ≤
          H.cut (W.image p) + 2 * θ * P.parts.card ∧
        (P.parts.card ≤ 1 ∨ ∀ U ∈ P.parts, t < U.card) := by
  intro W
  induction W using Finset.strongInductionOn with
  | _ W ih =>
  intro hne hW
  by_cases hs : Splittable p H t θ W
  · obtain ⟨A, hAW, hAp, htA, htB, hcross⟩ := hs
    have hAne : A.Nonempty := card_pos.mp (by omega)
    have hBne : (W \ A).Nonempty := card_pos.mp (by omega)
    have hAss : A ⊂ W := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hAW, fun h => ?_⟩
      rw [h, sdiff_self] at hBne
      exact not_nonempty_empty hBne
    have hBss : W \ A ⊂ W := sdiff_ssubset hAW hAne
    have hBp : Respects p (W \ A) := respects_sdiff hW hAp
    obtain ⟨P, hP, hPs, hPc⟩ := ih A hAss hAne hAp
    obtain ⟨Q, hQ, hQs, hQc⟩ := ih (W \ A) hBss hBne hBp
    have hd : Disjoint A (W \ A) := disjoint_sdiff_self_right
    have hu : A ∪ (W \ A) = W := union_sdiff_of_subset hAW
    let R : Finpartition W := (mergePartitions P Q hd).copy hu
    have hRparts : R.parts = P.parts ∪ Q.parts := rfl
    have hdp := disjoint_partition_parts P Q hd
    refine ⟨R, ?_, ?_, ?_⟩
    · intro U hU
      rw [hRparts] at hU
      exact (mem_union.mp hU).elim (hP U) (hQ U)
    · have hsum : (∑ U ∈ R.parts, H.cut (U.image p)) =
          (∑ U ∈ P.parts, H.cut (U.image p)) + ∑ U ∈ Q.parts, H.cut (U.image p) := by
        rw [hRparts]; exact sum_union hdp
      have hcard : (R.parts.card : ℝ) = P.parts.card + Q.parts.card := by
        rw [hRparts, card_union_of_disjoint hdp]; push_cast; ring
      have himg : A.image p ∪ (W \ A).image p = W.image p := by rw [← image_union, hu]
      have hc := H.cross_eq_three_cuts (image_disjoint_of_respects hAp hd)
      rw [himg] at hc
      rw [hsum, hcard]
      nlinarith
    · right
      intro U hU
      rw [hRparts] at hU
      rcases mem_union.mp hU with hU | hU
      · rcases hPc with h | h
        · rw [card_eq_of_card_parts_le_one P h hU]; exact htA
        · exact h U hU
      · rcases hQc with h | h
        · rw [card_eq_of_card_parts_le_one Q h hU]; exact htB
        · exact h U hU
  · have hW0 : W ≠ ⊥ := nonempty_iff_ne_empty.mp hne
    refine ⟨Finpartition.indiscrete hW0, ?_, ?_, ?_⟩
    · intro U hU
      rw [Finpartition.indiscrete_parts, mem_singleton] at hU
      subst hU
      exact ⟨hW, hs⟩
    · simp [Finpartition.indiscrete_parts]
    · left; simp [Finpartition.indiscrete_parts]

/-- **The leaf partition**: any partition of all vertices that satisfies the leaf conditions of
`leafPartition_spec`, fixed by choice from `p`, `H`, `t`, `θ` (offline; no queries). The recursive
splitting in `exists_leafPartition` only proves that one exists; the chosen partition need not
arise from a sequence of legal splits, and the proofs use only the conditions. -/
def leafPartition (p : V → V) (H : WeightedGraph V) (t : ℕ) (θ : ℝ) :
    Finpartition (univ : Finset V) :=
  if h : (univ : Finset V).Nonempty then
    Classical.choose (exists_leafPartition p H t θ univ h (respects_univ p))
  else ⊤

theorem leafPartition_spec (p : V → V) (H : WeightedGraph V) (t : ℕ) (θ : ℝ)
    (h : (univ : Finset V).Nonempty) :
    (∀ U ∈ (leafPartition p H t θ).parts, Respects p U ∧ ¬ Splittable p H t θ U) ∧
      (∑ U ∈ (leafPartition p H t θ).parts, H.cut (U.image p)) + 2 * θ ≤
        H.cut ((univ : Finset V).image p) + 2 * θ * (leafPartition p H t θ).parts.card ∧
      ((leafPartition p H t θ).parts.card ≤ 1 ∨
        ∀ U ∈ (leafPartition p H t θ).parts, t < U.card) := by
  rw [leafPartition, dite_eq_left h]
  exact Classical.choose_spec (exists_leafPartition p H t θ univ h (respects_univ p))

/-! ## The leaf map

The leaf map is the library's `Decomposition.representative` of the leaf partition. -/

open DeterministicAPMCExpansion.Decomposition (representative representative_eq_of_part_eq
  part_representative representative_idempotent representative_fiber representative_cut_sum)

private theorem representative_eq_iff (P : Finpartition (univ : Finset V)) (u v : V) :
    representative P u = representative P v ↔ P.part u = P.part v := by
  constructor
  · intro h
    rw [← part_representative P u, h, part_representative]
  · exact representative_eq_of_part_eq P

private theorem fiber_representative (P : Finpartition (univ : Finset V)) (v : V) :
    fiber (representative P) (representative P v) = P.part v :=
  (representative_fiber P (representative_idempotent P v)).trans (part_representative P v)

private theorem card_image_representative (P : Finpartition (univ : Finset V)) :
    (univ.image (representative P)).card ≤ P.parts.card := by
  apply card_le_card_of_injOn (fun b => fiber (representative P) b)
  · intro b hb
    obtain ⟨v, -, rfl⟩ := mem_image.mp (mem_coe.mp hb)
    show fiber (representative P) (representative P v) ∈ P.parts
    rw [fiber_representative]
    exact P.part_mem.mpr (mem_univ v)
  · intro b hb b' hb' h
    obtain ⟨v, -, rfl⟩ := mem_image.mp (mem_coe.mp hb)
    obtain ⟨v', -, rfl⟩ := mem_image.mp (mem_coe.mp hb')
    simp only [fiber_representative] at h
    exact (representative_eq_iff P v v').mpr h

/-- **The leaf map**: a public map whose fibres are the leaves. -/
def leafMap (p : V → V) (H : WeightedGraph V) (t : ℕ) (θ : ℝ) : V → V :=
  representative (leafPartition p H t θ)

theorem fiber_leafMap (p : V → V) (H : WeightedGraph V) (t : ℕ) (θ : ℝ) (v : V) :
    fiber (leafMap p H t θ) (leafMap p H t θ v) = (leafPartition p H t θ).part v :=
  fiber_representative _ v

/-- Every leaf is a union of old blocks and is not splittable. -/
theorem leafMap_leaf (p : V → V) (H : WeightedGraph V) (t : ℕ) (θ : ℝ) (v : V) :
    Respects p (fiber (leafMap p H t θ) (leafMap p H t θ v)) ∧
      ¬ Splittable p H t θ (fiber (leafMap p H t θ) (leafMap p H t θ v)) := by
  rw [fiber_leafMap]
  have hne : (univ : Finset V).Nonempty := ⟨v, mem_univ v⟩
  exact (leafPartition_spec p H t θ hne).1 _ ((leafPartition p H t θ).part_mem.mpr (mem_univ v))

/-- The number of leaves, as distinct labels of the leaf map. -/
theorem card_leaves (p : V → V) (H : WeightedGraph V) (t : ℕ) (θ : ℝ) :
    (univ.image (leafMap p H t θ)).card ≤ 1 ∨
      (t + 1) * (univ.image (leafMap p H t θ)).card ≤ Fintype.card V := by
  by_cases hne : (univ : Finset V).Nonempty
  · have hle := card_image_representative (leafPartition p H t θ)
    rcases (leafPartition_spec p H t θ hne).2.2 with h | h
    · exact Or.inl (hle.trans h)
    · right
      calc (t + 1) * (univ.image (leafMap p H t θ)).card
          ≤ (t + 1) * (leafPartition p H t θ).parts.card := Nat.mul_le_mul_left _ hle
        _ = ∑ _U ∈ (leafPartition p H t θ).parts, (t + 1) := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ U ∈ (leafPartition p H t θ).parts, U.card := sum_le_sum fun U hU => h U hU
        _ = Fintype.card V := by rw [(leafPartition p H t θ).sum_card_parts, card_univ]
  · left
    rw [not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- **Leaf boundary.** If `H` dominates the original cuts of unions of old blocks and vanishes on
the labels of all vertices, the original interleaf boundary is at most `2θ n / (t + 1)`. -/
theorem leaf_boundary_le {G H : WeightedGraph V} {p : V → V} {t : ℕ} {θ : ℝ} (hθ : 0 ≤ θ)
    (hlow : ∀ T, G.cut (pull p T) ≤ H.cut T) (huniv : H.cut ((univ : Finset V).image p) ≤ 0) :
    (∑ b, G.cut (fiber (leafMap p H t θ) b)) ≤ 2 * θ * Fintype.card V / (t + 1) := by
  by_cases hne : (univ : Finset V).Nonempty
  · obtain ⟨hleaf, hsum, hcard⟩ := leafPartition_spec p H t θ hne
    set P := leafPartition p H t θ
    have hs : (∑ b, G.cut (fiber (leafMap p H t θ) b)) = ∑ U ∈ P.parts, G.cut U :=
      representative_cut_sum G P
    have hGH : (∑ U ∈ P.parts, G.cut U) ≤ ∑ U ∈ P.parts, H.cut (U.image p) :=
      sum_le_sum fun U hU => by
        have := hlow (U.image p)
        rwa [pull_image_of_respects (hleaf U hU).1] at this
    have ht : (0 : ℝ) < t + 1 := by positivity
    rw [hs, le_div_iff₀ ht]
    rcases hcard with h | h
    · have hc : (P.parts.card : ℝ) ≤ 1 := by exact_mod_cast h
      have : (∑ U ∈ P.parts, G.cut U) ≤ 0 := by nlinarith
      have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
      nlinarith
    · have hc : ((t : ℝ) + 1) * P.parts.card ≤ Fintype.card V := by
        have : (t + 1) * P.parts.card ≤ Fintype.card V := by
          calc (t + 1) * P.parts.card = ∑ _U ∈ P.parts, (t + 1) := by
                rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ U ∈ P.parts, U.card := sum_le_sum fun U hU => h U hU
            _ = Fintype.card V := by rw [P.sum_card_parts, card_univ]
        exact_mod_cast this
      have h1 : (∑ U ∈ P.parts, G.cut U) ≤ 2 * θ * P.parts.card - 2 * θ := by linarith
      have h2 : (∑ U ∈ P.parts, G.cut U) * (t + 1) ≤ (2 * θ * P.parts.card) * (t + 1) := by
        have hs0 : 0 ≤ ∑ U ∈ P.parts, G.cut U := sum_nonneg fun U _ => G.cut_nonneg U
        nlinarith
      nlinarith
  · rw [not_nonempty_iff_eq_empty] at hne
    have hz : ∀ b : V, fiber (leafMap p H t θ) b = ∅ := fun b => by
      apply eq_empty_iff_forall_notMem.mpr
      intro x _
      have := mem_univ x
      rw [hne] at this
      exact notMem_empty x this
    simp only [hz, cut_empty, sum_const_zero]
    have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    positivity

/-- **A union of old blocks of small `H`-cut has a small side in every leaf.** -/
theorem leaf_side_small {H : WeightedGraph V} {p : V → V} {t : ℕ} {θ : ℝ} {U S : Finset V}
    (hU : Respects p U) (hleaf : ¬ Splittable p H t θ U) (hS : Respects p S)
    (hcut : H.cut (S.image p) ≤ θ) : (U ∩ S).card ≤ t ∨ (U \ S).card ≤ t := by
  by_contra hcon
  push Not at hcon
  apply hleaf
  have hdiff : U \ (U ∩ S) = U \ S := by ext x; simp
  refine ⟨U ∩ S, inter_subset_left, respects_inter hU hS, hcon.1, by rw [hdiff]; exact hcon.2, ?_⟩
  refine le_trans ?_ hcut
  apply H.cross_mono (image_subset_image inter_subset_right)
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  rw [hdiff] at hy
  rw [mem_compl, mem_image]
  rintro ⟨z, hz, hzy⟩
  exact (mem_sdiff.mp hy).2 ((hS z y hzy).mp hz)

/-! ## Shaving -/

/-- The boundary table used by the library's shaving program. -/
def boundaryTable (G : WeightedGraph V) (ℓ : V → V) (v : V) : ℝ :=
  incident G v (fiber ℓ (ℓ v))ᶜ

/-- **Shaving preserves friendly unions of old blocks of small `H`-cut.** -/
theorem shave_respects {G H : WeightedGraph V} (hG : Unweighted G) {p ℓ : V → V} {t : ℕ}
    {θ τ : ℝ} (hτ : 0 ≤ τ) (htτ : (t : ℝ) < 6 * τ)
    (hleaf : ∀ v, Respects p (fiber ℓ (ℓ v)) ∧ ¬ Splittable p H t θ (fiber ℓ (ℓ v)))
    {S : Finset V} (hSp : Respects p S) (hf : Friendly G S) (hH : H.cut (S.image p) ≤ θ) :
    Respects (shaveMap ℓ G.degree (boundaryTable G ℓ) τ) S := by
  intro u v he
  by_cases huv : u = v
  · subst v; rfl
  obtain ⟨hu, hv, hp⟩ := shaveMap_eq_cases ℓ _ _ τ huv he
  set U := fiber ℓ (ℓ u) with hUdef
  have huU : u ∈ U := by simp [U]
  have hvU : v ∈ U := by simp [U, hp]
  have hbu : 24 * incident G u Uᶜ ≤ G.degree u := hu.2
  have hbv : 24 * incident G v Uᶜ ≤ G.degree v := by
    have := hv.2
    simpa [boundaryTable, U, hp] using this
  have key : ∀ x y, x ∈ S → y ∉ S → x ∈ U → y ∈ U →
      60 * τ ≤ G.degree x → 60 * τ ≤ G.degree y →
      24 * incident G x Uᶜ ≤ G.degree x → 24 * incident G y Uᶜ ≤ G.degree y → False := by
    intro x y hx hy _ _ hxd hyd hxb hyb
    have h1 := retained_side_card hG hτ hf hx hxd hxb
    have h2 := retained_side_card hG hτ ((friendly_compl G S).mpr hf) (mem_compl.mpr hy) hyd hyb
    have hc2 : U ∩ Sᶜ = U \ S := by ext z; simp
    rw [hc2] at h2
    rcases leaf_side_small (hleaf u).1 (hleaf u).2 hSp hH with h | h
    · have : ((U ∩ S).card : ℝ) ≤ t := by exact_mod_cast h
      linarith
    · have : ((U \ S).card : ℝ) ≤ t := by exact_mod_cast h
      linarith
  constructor
  · intro hus
    by_contra hvs
    exact key u v hus hvs huU hvU hu.1 hv.1 hbu hbv
  · intro hvs
    by_contra hus
    exact key v u hvs hus hvU huU hv.1 hu.1 hbv hbu

/-- **Shaving boundary.** When every degree is at least `60τ`, only the boundary test can fail,
so the new boundary is at most `49` times the leaf boundary. -/
theorem shave_boundary_le (G : WeightedGraph V) (ℓ : V → V) {τ : ℝ}
    (hdeg : ∀ v, 60 * τ ≤ G.degree v) :
    (∑ b, G.cut (fiber (shaveMap ℓ G.degree (boundaryTable G ℓ) τ) b)) ≤
      49 * ∑ b, G.cut (fiber ℓ b) := by
  have hc := shaved_boundary_charge G ℓ G.degree (boundaryTable G ℓ) τ
  have hb : (∑ v, if Keep G.degree (boundaryTable G ℓ) τ v then 0 else G.degree v) ≤
      24 * ∑ b, G.cut (fiber ℓ b) := by
    calc _ ≤ ∑ v, 24 * boundaryTable G ℓ v := by
          apply sum_le_sum
          intro v _
          have hn : 0 ≤ boundaryTable G ℓ v := incident_nonneg G v _
          split_ifs with hk
          · positivity
          · simp only [Keep, not_and_or, not_le] at hk
            rcases hk with h | h
            · exact (not_lt.mpr (hdeg v) h).elim
            · linarith
      _ = 24 * ∑ b, G.cut (fiber ℓ b) := by
          rw [← mul_sum]
          exact congrArg _ (boundary_degree_sum G ℓ)
  linarith

/-- Vertices that share their block with another vertex. -/
def pinned (p : V → V) : Finset V := univ.filter fun v => ∃ u, u ≠ v ∧ p u = p v

/-- The labels of the nonsingleton blocks. -/
def pinnedLabels (p : V → V) : Finset V := (pinned p).image p

/-- After shaving, nonsingleton blocks carry at most as many labels as there are leaves. -/
theorem card_pinnedLabels_shave (ℓ : V → V) (d bnd : V → ℝ) (τ : ℝ) :
    (pinnedLabels (shaveMap ℓ d bnd τ)).card ≤ (univ.image ℓ).card := by
  have hsub : pinnedLabels (shaveMap ℓ d bnd τ) ⊆
      (univ.image ℓ).image (shaveRepresentative ℓ d bnd τ) := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    obtain ⟨u, huv, he⟩ := (mem_filter.mp hv).2
    obtain ⟨-, hkv, -⟩ := shaveMap_eq_cases ℓ d bnd τ huv he
    refine mem_image.mpr ⟨ℓ v, mem_image.mpr ⟨v, mem_univ v, rfl⟩, ?_⟩
    simp [shaveMap, hkv]
  exact (card_le_card hsub).trans card_image_le

/-! ## The pass -/

/-- The leaf map of a pass at minimum degree `δ` and quality `a`: `t = ⌊δ/16⌋`, `θ = a δ`. -/
def passLeaves (p : V → V) (H : WeightedGraph V) (a : ℝ) (δ : ℕ) : V → V :=
  leafMap p H (δ / 16) (a * δ)

/-- The shaving threshold of a pass, `τ = δ/60`. -/
def passTau (δ : ℕ) : ℝ := (δ : ℝ) / 60

/-- The quality contract of an explicit graph `H` on the labels of `p`. -/
def Quality (G : WeightedGraph V) (p : V → V) (H : WeightedGraph V) (a : ℝ) : Prop :=
  ∀ T : Finset V, G.cut (pull p T) ≤ H.cut T ∧ H.cut T ≤ a * G.cut (pull p T)

/-- **One partition pass.** For a simple graph of minimum degree `δ ≥ 1` and an explicit graph
`H` of quality `a ≥ 0` on the labels of `p`, the shaving program on the leaves returns a block
map `p'` that respects every minimum cut with both sides of size at least two that `p` respects,
has boundary at most `1568 a n`, and whose nonsingleton blocks have at most as many labels as
there are leaves. -/
theorem pass_spec {G H : WeightedGraph V} (hG : Unweighted G) {p : V → V} {a : ℝ} {δ : ℕ}
    (ha : 0 ≤ a) (hq : Quality G p H a) (hδ1 : 1 ≤ δ) (hdeg : ∀ v, (δ : ℝ) ≤ G.degree v)
    (hδmin : ∃ v, G.degree v = δ) :
    (∀ S, IsMinCut G S → 2 ≤ S.card → 2 ≤ Sᶜ.card → Respects p S →
        Respects ((shaveProgram (passLeaves p H a δ) (passTau δ)).eval G.cut) S) ∧
      (∑ b, G.cut (fiber ((shaveProgram (passLeaves p H a δ) (passTau δ)).eval G.cut) b)) ≤
        1568 * a * Fintype.card V ∧
      ((pinnedLabels ((shaveProgram (passLeaves p H a δ) (passTau δ)).eval G.cut)).card ≤ 1 ∨
        (δ / 16 + 1) * (pinnedLabels
          ((shaveProgram (passLeaves p H a δ) (passTau δ)).eval G.cut)).card ≤ Fintype.card V) := by
  set ℓ := passLeaves p H a δ
  have heval : (shaveProgram ℓ (passTau δ)).eval G.cut =
      shaveMap ℓ G.degree (boundaryTable G ℓ) (passTau δ) := shaveProgram_eval G ℓ _
  rw [heval]
  have hδR : (1 : ℝ) ≤ δ := by exact_mod_cast hδ1
  have htR : ((δ / 16 : ℕ) : ℝ) ≤ (δ : ℝ) / 16 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast Nat.div_mul_le_self δ 16
  have ht1R : (δ : ℝ) / 16 < ((δ / 16 : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ (by norm_num)]
    have := Nat.lt_succ_iff.mpr (le_refl (δ / 16))
    have h := Nat.lt_mul_div_succ δ (show 0 < 16 by norm_num)
    exact_mod_cast (by omega : δ < (δ / 16 + 1) * 16)
  have hτ0 : 0 ≤ passTau δ := by unfold passTau; positivity
  have htτ : ((δ / 16 : ℕ) : ℝ) < 6 * passTau δ := by unfold passTau; linarith
  have hdeg60 : ∀ v, 60 * passTau δ ≤ G.degree v := fun v => by
    unfold passTau; have := hdeg v; linarith
  refine ⟨?_, ?_, ?_⟩
  · intro S hS h2 h2c hSp
    have hf := friendly_of_two_crossing (two_crossing_le_of_isMinCut hS h2 h2c)
    obtain ⟨v₀, hv₀⟩ := hδmin
    have hn : 2 ≤ Fintype.card V := by
      have := card_le_univ S
      have := card_le_univ Sᶜ
      have := card_add_card_compl S
      omega
    have hcut : G.cut S ≤ δ := by
      have := hS.2 {v₀} (properShore_singleton v₀ hn)
      rw [G.cut_singleton, hv₀] at this
      exact this
    have hH : H.cut (S.image p) ≤ a * δ := by
      have h := (hq (S.image p)).2
      rw [pull_image_of_respects hSp] at h
      exact h.trans (mul_le_mul_of_nonneg_left hcut ha)
    exact shave_respects hG hτ0 htτ (leafMap_leaf p H (δ / 16) (a * δ)) hSp hf hH
  · have huniv : H.cut ((univ : Finset V).image p) ≤ 0 := by
      have h := (hq ((univ : Finset V).image p)).2
      rwa [pull_image_of_respects (respects_univ p), G.cut_univ, mul_zero] at h
    have hleaf := leaf_boundary_le (t := δ / 16) (mul_nonneg ha (by positivity : (0 : ℝ) ≤ δ))
      (fun T => (hq T).1) huniv
    have hshave := shave_boundary_le G ℓ hdeg60
    have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    have hfrac : 2 * (a * δ) * Fintype.card V / (((δ / 16 : ℕ) : ℝ) + 1) ≤
        32 * a * Fintype.card V := by
      rw [div_le_iff₀ (by positivity)]
      have : (δ : ℝ) ≤ 16 * (((δ / 16 : ℕ) : ℝ) + 1) := by linarith
      have h0 : 0 ≤ a * Fintype.card V := mul_nonneg ha hn
      nlinarith
    have hleaf' : (∑ b, G.cut (fiber ℓ b)) ≤ 32 * a * Fintype.card V := hleaf.trans hfrac
    linarith
  · have hp := card_pinnedLabels_shave ℓ G.degree (boundaryTable G ℓ) (passTau δ)
    rcases card_leaves p H (δ / 16) (a * δ) with h | h
    · exact Or.inl (hp.trans h)
    · exact Or.inr ((Nat.mul_le_mul_left _ hp).trans h)

/-- **One partition pass with its cost**: the three guarantees of `pass_spec`, together with the
cap of `3n` cut queries for the shaving program on every answer function
(`AllPairs.shaveProgram_cost`). -/
theorem pass_contract {G H : WeightedGraph V} (hG : Unweighted G) {p : V → V} {a : ℝ} {δ : ℕ}
    (ha : 0 ≤ a) (hq : Quality G p H a) (hδ1 : 1 ≤ δ) (hdeg : ∀ v, (δ : ℝ) ≤ G.degree v)
    (hδmin : ∃ v, G.degree v = δ) :
    ((∀ S, IsMinCut G S → 2 ≤ S.card → 2 ≤ Sᶜ.card → Respects p S →
        Respects ((shaveProgram (passLeaves p H a δ) (passTau δ)).eval G.cut) S) ∧
      (∑ b, G.cut (fiber ((shaveProgram (passLeaves p H a δ) (passTau δ)).eval G.cut) b)) ≤
        1568 * a * Fintype.card V ∧
      ((pinnedLabels ((shaveProgram (passLeaves p H a δ) (passTau δ)).eval G.cut)).card ≤ 1 ∨
        (δ / 16 + 1) * (pinnedLabels
          ((shaveProgram (passLeaves p H a δ) (passTau δ)).eval G.cut)).card ≤ Fintype.card V)) ∧
      ∀ oracle : Finset V → ℝ,
        (shaveProgram (passLeaves p H a δ) (passTau δ)).cost oracle ≤ 3 * Fintype.card V :=
  ⟨pass_spec hG ha hq hδ1 hdeg hδmin, shaveProgram_cost _ _⟩

end

end CutQueryComplexity.UnitGlobalMinCut
