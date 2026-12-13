import CutQueryComplexity.DeterministicSparsifier.Spectral
import CutQueryComplexity.Graph.EdgeSum
import CutQueryComplexity.Spectral.Energy

/-! # Basic facts about the Laplacian form and spectral approximation (det-sparsifier.tex, §2)

Facts about `quad` (the energy `E_G(x) = Σ_{ {u,v} } w(u,v) (x_u − x_v)²`) and `SpectralApprox`
(`L_G ⪯ L_H ⪯ α L_G`) used throughout Section 4 of det-sparsifier.tex.

* The form: `quad_nonneg`, `quad_zero`, `quad_congr`, additivity over `+` (`quad_add`), finite
  sums (`quad_finiteSum`) and lists (`quad_sumGraphs`), scaling (`quad_scale`), monotonicity in
  the weights (`quad_mono`), invariance under constant shifts (`quad_add_const`), and the shore
  indicator identity `quad_indicator`: `E_G(1_S) = c_G(S)`.
* The order: `SpectralApprox.cut_le` (so `c_G(S) ≤ c_H(S) ≤ α c_G(S)` for every shore,
  including cuts of value zero), reflexivity, monotonicity in `α`, transitivity with multiplied
  factors (`SpectralApprox.trans`: `G ⪯ H ⪯ aG` and `H ⪯ K ⪯ bH` give `G ⪯ K ⪯ abG`, with no
  sign hypothesis), additivity over pieces (`SpectralApprox.add`, `.finiteSum`,
  `.sumGraphs_map`), scaling, and rescaling a two-sided bound (`spectralApprox_scale_of_bounds`).
* The Loewner order: `laplacian G` is the library's `Spectral.lap` of the edge conductances
  `edgeWeight G` over all unordered pairs, `Σ_{ {u,v} } w(u,v) (1_u − 1_v)(1_u − 1_v)ᵀ`;
  `quad_eq_energy` (the form is `Spectral.energy`, by `sum_sum_sym2_mk`),
  `quad_eq_dotProduct_laplacian` (`E_G(x) = xᵀ L_G x`), and `spectralApprox_iff_loewner`:
  `SpectralApprox G H α ↔ L_H − L_G ⪰ 0 ∧ α L_G − L_H ⪰ 0` (the lower side through
  `Spectral.loewner_iff`).
* Relabelling: `comapGraph f G` (pull back along a map) and `pushGraph f H` (push forward along
  an embedding) with `quad_pushGraph`, `cut_pushGraph`, `quad_comapGraph`, `cut_comapGraph`, and
  `SpectralApprox.pushGraph`: an approximation of the pulled-back graph on the small vertex type
  pushes forward to an approximation of a graph supported on the image.
* Edge counts: `edgeCount_le_card_of_cover` (positive edges are at most the size of any set of
  ordered pairs that covers each positive edge in one orientation), `edgeCount_add_le`,
  `edgeCount_le_of_support_le`, `edgeCount_zero`.
-/

set_option autoImplicit false

namespace CutQueryComplexity.DeterministicSparsifier

open Finset

noncomputable section

variable {V : Type} [Fintype V]

/-! ### The Laplacian form -/

theorem quad_nonneg (G : WeightedGraph V) (x : V → ℝ) : 0 ≤ quad G x := by
  unfold quad
  exact div_nonneg (sum_nonneg fun u _ => sum_nonneg fun v _ =>
    mul_nonneg (G.nonneg u v) (sq_nonneg _)) (by norm_num)

@[simp] theorem quad_zero (x : V → ℝ) : quad (0 : WeightedGraph V) x = 0 := by
  simp [quad]

/-- Two graphs with the same weights have the same form. -/
theorem quad_congr {G H : WeightedGraph V} (h : ∀ u v, G.w u v = H.w u v) (x : V → ℝ) :
    quad G x = quad H x := by
  simp only [quad, h]

/-- The form is additive over sums of weighted graphs. -/
theorem quad_add (G H : WeightedGraph V) (x : V → ℝ) :
    quad (G + H) x = quad G x + quad H x := by
  simp only [quad, WeightedGraph.add_weight, add_mul, sum_add_distrib, add_div]

/-- Scaling the weights by `c ≥ 0` scales the form. -/
theorem quad_scale (G : WeightedGraph V) (c : ℝ) (hc : 0 ≤ c) (x : V → ℝ) :
    quad (G.scale c hc) x = c * quad G x := by
  simp only [quad, WeightedGraph.scale, mul_assoc, ← mul_sum, mul_div_assoc]

/-- The form of a finite sum of graphs is the sum of the forms. -/
theorem quad_finiteSum {ι : Type*} (s : Finset ι) (F : ι → WeightedGraph V) (x : V → ℝ) :
    quad (WeightedGraph.finiteSum s F) x = ∑ i ∈ s, quad (F i) x := by
  simp only [quad, WeightedGraph.finiteSum, div_eq_mul_inv]
  rw [← sum_mul]
  congr 1
  simp_rw [sum_mul]
  exact (sum_congr rfl fun u _ => sum_comm).trans sum_comm

/-- The form of the sum of a list of graphs is the sum of the forms. -/
theorem quad_sumGraphs (gs : List (WeightedGraph V)) (x : V → ℝ) :
    quad (WeightedGraph.sumGraphs gs) x = (gs.map fun G => quad G x).sum := by
  induction gs with
  | nil => simp [WeightedGraph.sumGraphs]
  | cons G gs ih => simp [WeightedGraph.sumGraphs, quad_add, ih]

/-- Pointwise smaller weights give a smaller form. -/
theorem quad_mono {G H : WeightedGraph V} (h : ∀ u v, G.w u v ≤ H.w u v) (x : V → ℝ) :
    quad G x ≤ quad H x := by
  unfold quad
  gcongr with u _ v _
  exact h u v

/-- Adding a constant to the potential does not change the form. -/
theorem quad_add_const (G : WeightedGraph V) (x : V → ℝ) (c : ℝ) :
    quad G (fun v => x v + c) = quad G x := by
  simp only [quad, add_sub_add_right_eq_sub]

/-- **Shore indicators.** `E_G(1_S) = c_G(S)`. -/
theorem quad_indicator [DecidableEq V] (G : WeightedGraph V) (S : Finset V) :
    quad G (fun v => if v ∈ S then 1 else 0) = G.cut S := by
  have key : ∀ u v, G.w u v * ((if u ∈ S then (1 : ℝ) else 0) - if v ∈ S then 1 else 0) ^ 2 =
      (if u ∈ S ∧ v ∉ S then G.w u v else 0) + (if v ∈ S ∧ u ∉ S then G.w v u else 0) := by
    intro u v
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv, G.symm u v]
  simp only [quad, key, sum_add_distrib]
  rw [← G.cut_eq_sum_ite, sum_comm, ← G.cut_eq_sum_ite]
  ring

/-! ### Spectral approximation -/

section Approx

variable {G H K G' H' : WeightedGraph V} {α β a b : ℝ}

/-- **Cuts.** `L_G ⪯ L_H ⪯ α L_G` gives `c_G(S) ≤ c_H(S) ≤ α c_G(S)` for every shore. -/
theorem SpectralApprox.cut_le [DecidableEq V] (h : SpectralApprox G H α) (S : Finset V) :
    G.cut S ≤ H.cut S ∧ H.cut S ≤ α * G.cut S := by
  have := h (fun v => if v ∈ S then 1 else 0)
  rwa [quad_indicator, quad_indicator] at this

/-- Reflexivity: `G ⪯ G ⪯ αG` for `α ≥ 1`. -/
theorem SpectralApprox.refl (G : WeightedGraph V) (hα : 1 ≤ α) : SpectralApprox G G α :=
  fun x => ⟨le_rfl, le_mul_of_one_le_left (quad_nonneg G x) hα⟩

/-- Monotonicity in the factor. -/
theorem SpectralApprox.mono (h : SpectralApprox G H α) (hαβ : α ≤ β) : SpectralApprox G H β :=
  fun x => ⟨(h x).1, (h x).2.trans (mul_le_mul_of_nonneg_right hαβ (quad_nonneg G x))⟩

/-- **Transitivity.** `G ⪯ H ⪯ aG` and `H ⪯ K ⪯ bH` give `G ⪯ K ⪯ (ab) G`. No sign hypothesis
is needed: if `b < 0`, both `E_H(x)` and `E_K(x)` vanish. -/
theorem SpectralApprox.trans (h₁ : SpectralApprox G H a) (h₂ : SpectralApprox H K b) :
    SpectralApprox G K (a * b) := by
  intro x
  obtain ⟨h1, h2⟩ := h₁ x
  obtain ⟨h3, h4⟩ := h₂ x
  have hG := quad_nonneg G x
  refine ⟨h1.trans h3, ?_⟩
  rcases le_or_gt 0 b with hb | hb
  · calc quad K x ≤ b * quad H x := h4
      _ ≤ b * (a * quad G x) := mul_le_mul_of_nonneg_left h2 hb
      _ = a * b * quad G x := by ring
  · have hH : quad H x = 0 := by nlinarith
    have hG0 : quad G x = 0 := by linarith
    rw [hG0, mul_zero]
    nlinarith

/-- Additivity over two pieces. -/
theorem SpectralApprox.add (h : SpectralApprox G H α) (h' : SpectralApprox G' H' α) :
    SpectralApprox (G + G') (H + H') α := fun x => by
  rw [quad_add, quad_add]
  obtain ⟨h1, h2⟩ := h x
  obtain ⟨h3, h4⟩ := h' x
  exact ⟨by linarith, by linarith⟩

/-- The zero graph approximates itself with every factor. -/
theorem SpectralApprox.zero (α : ℝ) : SpectralApprox (0 : WeightedGraph V) 0 α :=
  fun x => by simp

/-- Additivity over a finite family of pieces. -/
theorem SpectralApprox.finiteSum {ι : Type*} (s : Finset ι) {F F' : ι → WeightedGraph V}
    (h : ∀ i ∈ s, SpectralApprox (F i) (F' i) α) :
    SpectralApprox (WeightedGraph.finiteSum s F) (WeightedGraph.finiteSum s F') α := fun x => by
  rw [quad_finiteSum, quad_finiteSum, mul_sum]
  exact ⟨sum_le_sum fun i hi => (h i hi x).1, sum_le_sum fun i hi => (h i hi x).2⟩

/-- Additivity over a list of pieces. -/
theorem SpectralApprox.sumGraphs_map {ι : Type*} (L : List ι) {F F' : ι → WeightedGraph V}
    (h : ∀ i ∈ L, SpectralApprox (F i) (F' i) α) :
    SpectralApprox (WeightedGraph.sumGraphs (L.map F)) (WeightedGraph.sumGraphs (L.map F')) α := by
  induction L with
  | nil => exact SpectralApprox.zero α
  | cons i L ih =>
      simp only [List.map_cons, WeightedGraph.sumGraphs]
      exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

/-- Scaling both graphs by the same `c ≥ 0`. -/
theorem SpectralApprox.scale (h : SpectralApprox G H α) (c : ℝ) (hc : 0 ≤ c) :
    SpectralApprox (G.scale c hc) (H.scale c hc) α := fun x => by
  rw [quad_scale, quad_scale]
  obtain ⟨h1, h2⟩ := h x
  constructor
  · exact mul_le_mul_of_nonneg_left h1 hc
  · calc c * quad H x ≤ c * (α * quad G x) := mul_le_mul_of_nonneg_left h2 hc
      _ = α * (c * quad G x) := by ring

/-- **Rescaling a two-sided bound.** If `c₁ E_G ≤ E_H ≤ c₂ E_G` with `c₁ > 0`, then
`G ⪯ H/c₁ ⪯ (c₂/c₁) G`. -/
theorem spectralApprox_scale_of_bounds {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hlo : ∀ x, c₁ * quad G x ≤ quad H x) (hup : ∀ x, quad H x ≤ c₂ * quad G x) :
    SpectralApprox G (H.scale c₁⁻¹ (inv_nonneg.mpr hc₁.le)) (c₂ / c₁) := fun x => by
  rw [quad_scale]
  constructor
  · rw [le_inv_mul_iff₀ hc₁]
    exact hlo x
  · rw [inv_mul_le_iff₀ hc₁]
    have e : c₁ * (c₂ / c₁ * quad G x) = c₂ * quad G x := by
      field_simp
    rw [e]
    exact hup x

/-- The lower side alone. -/
theorem SpectralApprox.lower (h : SpectralApprox G H α) (x : V → ℝ) : quad G x ≤ quad H x :=
  (h x).1

/-- The upper side alone. -/
theorem SpectralApprox.upper (h : SpectralApprox G H α) (x : V → ℝ) : quad H x ≤ α * quad G x :=
  (h x).2

end Approx

/-! ### The Loewner order of Laplacians -/

section Loewner

open Matrix

variable [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- The conductance `w(u, v)` of the unordered pair `{u, v}`. -/
def edgeWeight (G : WeightedGraph V) : Sym2 V → ℝ := Sym2.lift ⟨G.w, G.symm⟩

omit [Fintype V] [DecidableEq V] in
@[simp] theorem edgeWeight_mk (G : WeightedGraph V) (u v : V) :
    edgeWeight G s(u, v) = G.w u v := rfl

omit [Fintype V] [DecidableEq V] in
theorem edgeWeight_nonneg (G : WeightedGraph V) (e : Sym2 V) : 0 ≤ edgeWeight G e := by
  induction e using Sym2.ind with | h u v => exact G.nonneg u v

/-- The Laplacian `L_G = Σ_{ {u,v} } w(u,v) (1_u − 1_v)(1_u − 1_v)ᵀ`, the library's `Spectral.lap`
of the conductances `edgeWeight G` over all unordered pairs (loops have conductance zero). -/
def laplacian (G : WeightedGraph V) : Matrix V V ℝ := Spectral.lap (edgeWeight G) univ

/-- Summing a function of unordered pairs that vanishes on loops over ordered pairs counts
every pair twice. -/
theorem sum_sum_sym2_mk (g : Sym2 V → ℝ) (hg : ∀ v, g s(v, v) = 0) :
    ∑ u, ∑ v, g s(u, v) = 2 * ∑ e, g e := by
  classical
  rw [← Fintype.sum_prod_type' (fun u v => g s(u, v))]
  rw [Finset.sum_comp (s := (univ : Finset (V × V))) g (fun p => s(p.1, p.2))]
  have himage : (univ : Finset (V × V)).image (fun p => s(p.1, p.2)) = univ := by
    apply eq_univ_of_forall
    intro e
    induction e using Sym2.ind with
    | h u v => exact mem_image.mpr ⟨(u, v), mem_univ _, rfl⟩
  rw [himage, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | h u v =>
      by_cases huv : u = v
      · subst huv; simp [hg]
      · have hfib : ({p ∈ (univ : Finset (V × V)) | s(p.1, p.2) = s(u, v)} : Finset (V × V)) =
            {(u, v), (v, u)} := by
          ext ⟨a, b⟩
          simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
          exact Sym2.eq_iff
        rw [hfib, card_pair (by simp [huv]), nsmul_eq_mul]
        norm_num

/-- The form is the library's energy of the edge conductances. -/
theorem quad_eq_energy (G : WeightedGraph V) (x : V → ℝ) :
    quad G x = Spectral.energy (edgeWeight G) univ x := by
  unfold quad Spectral.energy
  have h := sum_sum_sym2_mk (fun e => edgeWeight G e * Spectral.pairSq x e)
    (fun v => by simp [G.diag])
  simp only [edgeWeight_mk, Spectral.pairSq_mk] at h
  rw [h]
  ring

/-- `E_G(x) = xᵀ L_G x`. -/
theorem quad_eq_dotProduct_laplacian (G : WeightedGraph V) (x : V → ℝ) :
    quad G x = x ⬝ᵥ (laplacian G *ᵥ x) := by
  rw [laplacian, Spectral.quad_lap, quad_eq_energy]

theorem laplacian_isHermitian (G : WeightedGraph V) : (laplacian G).IsHermitian :=
  Spectral.lap_isHermitian _ _

theorem laplacian_posSemidef (G : WeightedGraph V) : (laplacian G).PosSemidef :=
  Spectral.lap_posSemidef (edgeWeight_nonneg G) univ

/-- **Loewner form of spectral approximation.** `SpectralApprox G H α` is exactly
`L_G ⪯ L_H ⪯ α L_G` in the Loewner order of Laplacian matrices. The lower side is
`Spectral.loewner_iff` for the edge conductances. -/
theorem spectralApprox_iff_loewner (G H : WeightedGraph V) (α : ℝ) :
    SpectralApprox G H α ↔
      (laplacian H - laplacian G).PosSemidef ∧ (α • laplacian G - laplacian H).PosSemidef := by
  have hlow : (laplacian H - laplacian G).PosSemidef ↔ ∀ x, quad G x ≤ quad H x := by
    rw [laplacian, laplacian, Spectral.loewner_iff]
    simp only [quad_eq_energy]
  have hup : (α • laplacian G - laplacian H).PosSemidef ↔ ∀ x, quad H x ≤ α * quad G x := by
    rw [Spectral.posSemidef_iff_of_isHermitian
      (((laplacian_isHermitian G).smul (IsSelfAdjoint.all α)).sub (laplacian_isHermitian H))]
    refine forall_congr' fun x => ?_
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      ← quad_eq_dotProduct_laplacian, ← quad_eq_dotProduct_laplacian, smul_eq_mul, sub_nonneg]
  rw [hlow, hup]
  exact ⟨fun h => ⟨fun x => (h x).1, fun x => (h x).2⟩, fun h x => ⟨h.1 x, h.2 x⟩⟩

end Loewner

/-! ### Relabelling vertices -/

section Relabel

variable {W : Type}

omit [Fintype V] in
/-- Pull a graph back along a map of vertex types: `w'(i, j) = w(f i, f j)`. -/
def comapGraph (f : W → V) (G : WeightedGraph V) : WeightedGraph W where
  w i j := G.w (f i) (f j)
  symm _ _ := G.symm _ _
  nonneg _ _ := G.nonneg _ _
  diag _ := G.diag _

omit [Fintype V] in
@[simp] theorem comapGraph_w (f : W → V) (G : WeightedGraph V) (i j : W) :
    (comapGraph f G).w i j = G.w (f i) (f j) := rfl

variable [Fintype W]

omit [Fintype V] in
/-- Push a graph forward along an embedding of vertex types; pairs outside the image get weight
zero. -/
def pushGraph [DecidableEq V] (f : W ↪ V) (H : WeightedGraph W) : WeightedGraph V where
  w u v := ∑ i, ∑ j, if f i = u ∧ f j = v then H.w i j else 0
  symm u v := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by
      simp only [H.symm i j, and_comm]
  nonneg u v := sum_nonneg fun i _ => sum_nonneg fun j _ => by
    split
    · exact H.nonneg i j
    · exact le_rfl
  diag v := sum_eq_zero fun i _ => sum_eq_zero fun j _ => by
    split
    · rename_i h
      rw [f.injective (h.1.trans h.2.symm), H.diag]
    · rfl

omit [Fintype V] in
theorem pushGraph_w_apply [DecidableEq V] (f : W ↪ V) (H : WeightedGraph W) (i j : W) :
    (pushGraph f H).w (f i) (f j) = H.w i j := by
  simp only [pushGraph, f.injective.eq_iff]
  rw [sum_eq_single i, sum_eq_single j]
  · simp
  · intro j' _ hj'; simp [hj']
  · simp
  · intro i' _ hi'
    exact sum_eq_zero fun j' _ => by simp [hi']
  · simp

omit [Fintype V] in
theorem pushGraph_w_eq_zero [DecidableEq V] (f : W ↪ V) (H : WeightedGraph W) {u v : V}
    (h : u ∉ Set.range f ∨ v ∉ Set.range f) : (pushGraph f H).w u v = 0 := by
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  rw [ite_eq_right]
  rintro ⟨rfl, rfl⟩
  rcases h with h | h
  · exact h ⟨i, rfl⟩
  · exact h ⟨j, rfl⟩

/-- `E_{f_* H}(x) = E_H(x ∘ f)`. -/
theorem quad_pushGraph [DecidableEq V] (f : W ↪ V) (H : WeightedGraph W) (x : V → ℝ) :
    quad (pushGraph f H) x = quad H (x ∘ f) := by
  unfold quad
  congr 1
  simp only [pushGraph, sum_mul, Function.comp_apply]
  have hin : ∀ u v i j, (if f i = u ∧ f j = v then H.w i j else 0) * (x u - x v) ^ 2 =
      if f i = u ∧ f j = v then H.w i j * (x (f i) - x (f j)) ^ 2 else 0 := by
    intro u v i j
    split
    · rename_i h; rw [h.1, h.2]
    · simp
  simp only [hin]
  calc (∑ u, ∑ v, ∑ i, ∑ j,
          if f i = u ∧ f j = v then H.w i j * (x (f i) - x (f j)) ^ 2 else 0)
      = ∑ u, ∑ i, ∑ v, ∑ j,
          if f i = u ∧ f j = v then H.w i j * (x (f i) - x (f j)) ^ 2 else 0 :=
        sum_congr rfl fun u _ => sum_comm
    _ = ∑ i, ∑ u, ∑ v, ∑ j,
          if f i = u ∧ f j = v then H.w i j * (x (f i) - x (f j)) ^ 2 else 0 := sum_comm
    _ = ∑ i, ∑ u, ∑ j, ∑ v,
          if f i = u ∧ f j = v then H.w i j * (x (f i) - x (f j)) ^ 2 else 0 :=
        sum_congr rfl fun i _ => sum_congr rfl fun u _ => sum_comm
    _ = ∑ i, ∑ j, ∑ u, ∑ v,
          if f i = u ∧ f j = v then H.w i j * (x (f i) - x (f j)) ^ 2 else 0 :=
        sum_congr rfl fun i _ => sum_comm
    _ = ∑ i, ∑ j, H.w i j * (x (f i) - x (f j)) ^ 2 := by
        simp [ite_and]

/-- A cut of the pushed-forward graph is the cut of the preimage shore. -/
theorem cut_pushGraph [DecidableEq V] [DecidableEq W] (f : W ↪ V) (H : WeightedGraph W)
    (S : Finset V) : (pushGraph f H).cut S = H.cut (univ.filter fun i => f i ∈ S) := by
  rw [← quad_indicator, quad_pushGraph, ← quad_indicator]
  congr 1
  ext i
  simp

/-- If `G` has no positive edge leaving the image of `f`, then
`E_{f^* G}(x ∘ f) = E_G(x)`. -/
theorem quad_comapGraph [DecidableEq V] (f : W ↪ V) (G : WeightedGraph V)
    (hG : ∀ u v, v ∉ Set.range f → G.w u v = 0) (x : V → ℝ) :
    quad (comapGraph f G) (x ∘ f) = quad G x := by
  unfold quad
  congr 1
  have hG' : ∀ u v, u ∉ Set.range f → G.w u v = 0 := fun u v hu => by
    rw [G.symm]; exact hG v u hu
  have hsub : (univ.map f : Finset V) ⊆ univ := subset_univ _
  have hrange : ∀ u, u ∉ (univ.map f : Finset V) → u ∉ Set.range f := by
    intro u hu ⟨i, hi⟩
    exact hu (mem_map.mpr ⟨i, mem_univ _, hi⟩)
  symm
  rw [← sum_subset hsub fun u _ hu => sum_eq_zero fun v _ => by
    rw [hG' u v (hrange u hu), zero_mul], sum_map]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_subset hsub fun v _ hv => by rw [hG _ v (hrange v hv), zero_mul], sum_map]
  rfl

/-- If `G` has no positive edge leaving the image of `f`, a cut of the pulled-back graph is the
cut of the image shore. -/
theorem cut_comapGraph [DecidableEq V] [DecidableEq W] (f : W ↪ V) (G : WeightedGraph V)
    (hG : ∀ u v, v ∉ Set.range f → G.w u v = 0) (S : Finset W) :
    (comapGraph f G).cut S = G.cut (S.map f) := by
  unfold WeightedGraph.cut
  rw [sum_map]
  refine sum_congr rfl fun i hi => ?_
  have hsub : (Sᶜ.map f : Finset V) ⊆ (S.map f)ᶜ := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hv
    rw [mem_compl, mem_map]
    rintro ⟨j', hj', he⟩
    rw [f.injective he] at hj'
    exact (mem_compl.mp hj) hj'
  rw [← sum_subset hsub, sum_map]
  · rfl
  · intro v hv hv'
    apply hG
    rintro ⟨j, rfl⟩
    apply hv'
    rw [mem_map]
    refine ⟨j, mem_compl.mpr fun hj => ?_, rfl⟩
    exact (mem_compl.mp hv) (mem_map.mpr ⟨j, hj, rfl⟩)

/-- **Pushing an approximation forward.** If `G` has no positive edge leaving the image of `f`
and `H` approximates the pulled-back graph `f^* G` within `α`, then `f_* H` approximates `G`
within `α`. -/
theorem SpectralApprox.pushGraph [DecidableEq V] {f : W ↪ V} {G : WeightedGraph V}
    {H : WeightedGraph W} {α : ℝ} (hG : ∀ u v, v ∉ Set.range f → G.w u v = 0)
    (h : SpectralApprox (comapGraph f G) H α) :
    SpectralApprox G (DeterministicSparsifier.pushGraph f H) α := fun x => by
  rw [quad_pushGraph, ← quad_comapGraph f G hG x]
  exact h (x ∘ f)

end Relabel

/-! ### Edge counts -/

section Edges

/-- **Counting edges by a cover.** If every positive pair `(u, v)` has `(u, v)` or `(v, u)` in
`P`, then `G` has at most `|P|` positive edges. -/
theorem edgeCount_le_card_of_cover (G : WeightedGraph V) (P : Finset (V × V))
    (h : ∀ u v, G.w u v ≠ 0 → (u, v) ∈ P ∨ (v, u) ∈ P) : G.edgeCount ≤ P.card := by
  classical
  unfold WeightedGraph.edgeCount
  calc G.support.edgeFinset.card ≤ (P.image fun p => s(p.1, p.2)).card := by
        apply card_le_card
        intro e he
        induction e using Sym2.ind with
        | h u v =>
            have hadj : G.w u v ≠ 0 := by
              rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
              exact he
            rw [mem_image]
            rcases h u v hadj with huv | hvu
            · exact ⟨(u, v), huv, rfl⟩
            · exact ⟨(v, u), hvu, Sym2.eq_swap⟩
    _ ≤ P.card := card_image_le

/-- Support containment bounds the number of edges. -/
theorem edgeCount_le_of_support_le {G H : WeightedGraph V} (h : G.support ≤ H.support) :
    G.edgeCount ≤ H.edgeCount := by
  classical
  unfold WeightedGraph.edgeCount
  exact card_le_card (SimpleGraph.edgeFinset_mono h)

@[simp] theorem edgeCount_zero : (0 : WeightedGraph V).edgeCount = 0 := by
  classical
  unfold WeightedGraph.edgeCount
  rw [card_eq_zero, SimpleGraph.edgeFinset_eq_empty]
  ext u v
  simp [WeightedGraph.support]

/-- The positive edges of a sum are among those of the summands. -/
theorem edgeCount_add_le (G H : WeightedGraph V) :
    (G + H).edgeCount ≤ G.edgeCount + H.edgeCount := by
  classical
  unfold WeightedGraph.edgeCount
  calc (G + H).support.edgeFinset.card ≤ (G.support ⊔ H.support).edgeFinset.card := by
        apply card_le_card
        apply SimpleGraph.edgeFinset_mono
        intro u v huv
        simp only [WeightedGraph.support, WeightedGraph.add_weight, SimpleGraph.sup_adj] at huv ⊢
        by_contra hc
        push Not at hc
        exact huv (by rw [hc.1, hc.2, add_zero])
    _ ≤ G.support.edgeFinset.card + H.support.edgeFinset.card := by
        rw [SimpleGraph.edgeFinset_sup]
        exact card_union_le _ _

end Edges

end

end CutQueryComplexity.DeterministicSparsifier
