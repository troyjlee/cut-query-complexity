import CutQueryComplexity.MatVecLowerBound.Spec

/-!
# Relabelling a capacity graph along a bijection

`G.comap σ` is the graph `G` with its vertices renamed along an equivalence `σ : V' ≃ V`. Cuts,
proper and minimum shores, the minimum cut value, connectivity of the support and the number of
edges are all invariant. The matrix-vector query of the renamed graph reads `G` at the renamed
vertices.

The file also states two facts about cuts of capacity graphs in natural numbers: the cut of a
shore equals the cut of its complement, and the cut plus the internal weight equals the degree mass.
-/

namespace CutQueryComplexity

namespace CapacityGraph

variable {V V' : Type*} {W : ℕ}

/-- Rename the vertices of `G` along `σ : V' ≃ V`. -/
def comap (G : CapacityGraph V W) (σ : V' ≃ V) : CapacityGraph V' W where
  w a b := G.w (σ a) (σ b)
  symm _ _ := G.symm _ _
  diag _ := G.diag _

@[simp] theorem comap_w (G : CapacityGraph V W) (σ : V' ≃ V) (a b : V') :
    (G.comap σ).w a b = G.w (σ a) (σ b) := rfl

@[simp] theorem comap_comap_symm (G : CapacityGraph V W) (σ : V' ≃ V) :
    (G.comap σ).comap σ.symm = G := by
  ext a b; simp

variable [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']

/-- The cut of a shore equals the cut of its complement. -/
theorem cut_compl (G : CapacityGraph V W) (S : Finset V) : G.cut Sᶜ = G.cut S := by
  have h := G.toWeighted.cut_compl S
  rw [toWeighted_cut, toWeighted_cut] at h
  exact_mod_cast h

/-- The cut plus the internal weight equals the sum of the degrees on the shore. -/
theorem cut_add_internal (G : CapacityGraph V W) (S : Finset V) :
    G.cut S + ∑ a ∈ S, ∑ b ∈ S, (G.w a b : ℕ) = ∑ a ∈ S, ∑ b, (G.w a b : ℕ) := by
  rw [cut, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_compl_add_sum S _

theorem map_compl (σ : V' ≃ V) (X : Finset V') :
    (X.map σ.toEmbedding)ᶜ = Xᶜ.map σ.toEmbedding := by
  ext b; simp [Finset.mem_map_equiv]

theorem cut_comap (G : CapacityGraph V W) (σ : V' ≃ V) (X : Finset V') :
    (G.comap σ).cut X = G.cut (X.map σ.toEmbedding) := by
  rw [cut, cut, map_compl, Finset.sum_map]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_map]
  rfl

theorem toWeighted_cut_comap (G : CapacityGraph V W) (σ : V' ≃ V) (X : Finset V') :
    (G.comap σ).toWeighted.cut X = G.toWeighted.cut (X.map σ.toEmbedding) := by
  rw [toWeighted_cut, toWeighted_cut, cut_comap]

end CapacityGraph

open CapacityGraph

variable {V V' : Type*} {W : ℕ} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']

omit [DecidableEq V] [DecidableEq V'] in
theorem properShore_map_iff (σ : V' ≃ V) (X : Finset V') :
    ProperShore (X.map σ.toEmbedding) ↔ ProperShore X := by
  unfold ProperShore
  rw [Finset.map_nonempty]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun h => h2 (by rw [h, Finset.map_univ_equiv])⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun h => h2 (Finset.eq_univ_iff_forall.mpr fun a => ?_)⟩
    have : σ a ∈ X.map σ.toEmbedding := by rw [h]; exact Finset.mem_univ _
    simpa [Finset.mem_map_equiv] using this

omit [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] in
theorem map_map_symm (σ : V' ≃ V) (T : Finset V) :
    (T.map σ.symm.toEmbedding).map σ.toEmbedding = T := by
  ext b; simp [Finset.mem_map_equiv]

/-- Minimum shores correspond under renaming. -/
theorem isMinCut_comap_iff (G : CapacityGraph V W) (σ : V' ≃ V) (S : Finset V') :
    IsMinCut (G.comap σ).toWeighted S ↔ IsMinCut G.toWeighted (S.map σ.toEmbedding) := by
  unfold IsMinCut
  rw [properShore_map_iff]
  constructor
  · rintro ⟨hS, hmin⟩
    refine ⟨hS, fun T hT => ?_⟩
    have h := hmin (T.map σ.symm.toEmbedding)
      ((properShore_map_iff σ _).mp (by rwa [map_map_symm]))
    rwa [toWeighted_cut_comap, toWeighted_cut_comap, map_map_symm] at h
  · rintro ⟨hS, hmin⟩
    refine ⟨hS, fun T hT => ?_⟩
    rw [toWeighted_cut_comap, toWeighted_cut_comap]
    exact hmin _ ((properShore_map_iff σ T).mpr hT)

theorem mincutValue_comap_le (G : CapacityGraph V W) (σ : V' ≃ V) :
    mincutValue (G.comap σ).toWeighted ≤ mincutValue G.toWeighted := by
  by_cases h : (properShores V).Nonempty
  · obtain ⟨T, hT, hval⟩ := exists_isMinCut G.toWeighted h
    have hT' : ProperShore (T.map σ.symm.toEmbedding) :=
      (properShore_map_iff σ _).mp (by rw [map_map_symm]; exact hT.1)
    calc mincutValue (G.comap σ).toWeighted
        ≤ (G.comap σ).toWeighted.cut (T.map σ.symm.toEmbedding) := mincutValue_le _ hT'
      _ = mincutValue G.toWeighted := by rw [toWeighted_cut_comap, map_map_symm, hval]
  · have h' : ¬ (properShores V').Nonempty := by
      rintro ⟨X, hX⟩
      exact h ⟨X.map σ.toEmbedding,
        (mem_properShores _).mpr ((properShore_map_iff σ X).mpr ((mem_properShores X).mp hX))⟩
    simp [mincutValue, h, h']

/-- The minimum cut value is invariant under renaming. -/
theorem mincutValue_comap (G : CapacityGraph V W) (σ : V' ≃ V) :
    mincutValue (G.comap σ).toWeighted = mincutValue G.toWeighted := by
  refine le_antisymm (mincutValue_comap_le G σ) ?_
  have := mincutValue_comap_le (G.comap σ) σ.symm
  rwa [comap_comap_symm] at this

/-- The positive-edge supports are isomorphic along `σ`. -/
def supportIso (G : CapacityGraph V W) (σ : V' ≃ V) :
    (G.comap σ).toWeighted.support ≃g G.toWeighted.support where
  toEquiv := σ
  map_rel_iff' := Iff.rfl

omit [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] in
theorem connected_comap_iff (G : CapacityGraph V W) (σ : V' ≃ V) :
    (G.comap σ).toWeighted.support.Connected ↔ G.toWeighted.support.Connected :=
  (supportIso G σ).connected_iff

omit [DecidableEq V] [DecidableEq V'] in
theorem edgeCount_comap (G : CapacityGraph V W) (σ : V' ≃ V) :
    (G.comap σ).toWeighted.edgeCount = G.toWeighted.edgeCount := by
  classical
  unfold WeightedGraph.edgeCount
  exact (supportIso G σ).card_edgeFinset_eq

namespace MatVecLowerBound

omit [Fintype V] [DecidableEq V] in
/-- The matrix-vector query of a renamed graph reads `G` at the renamed vertices. -/
theorem matVecRead_comap {n : ℕ} (G : CapacityGraph V W) (σ : Fin n ≃ V) (x : Finset (Fin n))
    (v : Fin n) :
    matVecRead (G.comap σ) x v = ∑ a ∈ x.map σ.toEmbedding, (G.w a (σ v) : ℕ) := by
  rw [Finset.sum_map]
  rfl

/-- `FamilyFacts` passes to every subfamily. -/
theorem FamilyFacts.mono {n W : ℕ} {𝒢 𝒢' : Set (CapacityGraph (Fin n) W)}
    {L : Finset (Finset (Fin n))} {H : CapacityGraph (Fin n) W} (h : FamilyFacts 𝒢 L H)
    (hsub : 𝒢' ⊆ 𝒢) : FamilyFacts 𝒢' L H :=
  ⟨h.1, h.2.1, h.2.2.1, fun G hG => h.2.2.2 G (hsub hG)⟩

end MatVecLowerBound

end CutQueryComplexity
