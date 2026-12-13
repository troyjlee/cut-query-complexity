import CutQueryComplexity.UnitAllPairsMinCut.Layout
import CutQueryComplexity.AllPairsAudit.Endpoint

/-! # Interval routing (plan milestone 3)

The learned data of a round (`RouteData`): exact block rectangles for every pair of blocks with
a nonsingleton block (`pinTab`), exact single edges inside each group (`grpTab`), the row counts
`cnt v g = |N(v) ∩ group g|`, the rank endpoints `ep v g r`, and the middle rectangles
`mid x y = e({y}, midSet g (pos x) (pos y))` for singleton vertices `x, y` of one group `g` with
`pos y < pos x`, where `midSet g a u` is the public set of later singleton rows whose rank
interval containing position `u` of group `g` ends at position `a`.

`routedH` is the explicit graph on block labels: the exact block graph `pinGraph`, plus the
contraction by `p` of the vertex-level graph of exact group edges (`groupGraph`) and routed
edges (`routeGraph`). Each edge `vu` from a later singleton row `v` to group `g` is routed
`v → a → u`, `a` the endpoint vertex of the rank interval of `u`: `loadW v a` carries the
interval size (at most `s`, on a true edge `va`), `midW a u` the number of such `v` adjacent to
`u`.

`routedH_quality`: on honest data the graph has quality `1 + 2s`:
`c_G(p⁻¹T) ≤ c_H(T) ≤ (1 + 2s) c_G(p⁻¹T)`. The proof splits `G` into edges with a pinned
endpoint (exact, `pinGraph = pinPart.contract p`), edges inside a group (exact,
`groupGraph = samePart`) and the cross-group edges (`crossPart`), for which every routed path
crosses a shore at least as often as its endpoints separate and at most that plus twice the
first-edge separation (`sepI_triangle`), and the first edges carry at most `s` routed edges each
and are distinct true edges (`load_sum_le`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CutQueryComplexity.UnitAllPairsMinCut

open WeightedGraph Finset AllPairsAudit UnitGlobalMinCut
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The learned data of a routing round. -/
structure RouteData (V : Type) where
  pinTab : V → V → ℕ
  grpTab : V → V → ℕ
  cnt : V → ℕ → ℕ
  ep : V → ℕ → ℕ → ℕ
  mid : V → V → ℕ

/-- Exact weights between two blocks, at least one nonsingleton (label level). -/
def pinGraph (p : V → V) (T : V → V → ℕ) : WeightedGraph V where
  w α β := if α = β then 0 else
    if α ∈ pinnedLabels p ∧ β ∈ pinnedLabels p then ((T α β : ℝ) + T β α) / 2
    else if α ∈ pinnedLabels p then (T α β : ℝ)
    else if β ∈ pinnedLabels p then (T β α : ℝ) else 0
  symm α β := by
    by_cases h : α = β
    · subst h; rfl
    · simp only [h, Ne.symm h, ↓reduceIte]
      by_cases ha : α ∈ pinnedLabels p <;> by_cases hb : β ∈ pinnedLabels p <;>
        simp [ha, hb, add_comm]
  nonneg α β := by split_ifs <;> positivity
  diag α := by simp

/-- Exact single edges inside a group (vertex level). -/
def groupGraph (Λ : Layout V) (T : V → V → ℕ) : WeightedGraph V where
  w x y := if x ∈ Λ.single ∧ y ∈ Λ.single ∧ Λ.grp x = Λ.grp y then
    (if Λ.ord x < Λ.ord y then (T x y : ℝ) else if Λ.ord y < Λ.ord x then (T y x : ℝ) else 0)
    else 0
  symm x y := by
    by_cases h : x ∈ Λ.single ∧ y ∈ Λ.single ∧ Λ.grp x = Λ.grp y
    · have h' : y ∈ Λ.single ∧ x ∈ Λ.single ∧ Λ.grp y = Λ.grp x := ⟨h.2.1, h.1, h.2.2.symm⟩
      rw [ite_true_of h, ite_true_of h']
      rcases lt_trichotomy (Λ.ord x) (Λ.ord y) with hl | he | hg
      · rw [ite_true_of hl, ite_false_of (not_lt.mpr hl.le), ite_true_of hl]
      · rw [he]; simp
      · rw [ite_false_of (not_lt.mpr hg.le), ite_true_of hg, ite_true_of hg]
    · have h' : ¬ (y ∈ Λ.single ∧ x ∈ Λ.single ∧ Λ.grp y = Λ.grp x) := by
        rintro ⟨a, b, c⟩; exact h ⟨b, a, c.symm⟩
      rw [ite_false_of h, ite_false_of h']
  nonneg x y := by split_ifs <;> positivity
  diag x := by simp

/-- The vertex of a slot, if any. -/
def slotVertex (Λ : Layout V) (g i : ℕ) (dflt : V) : V :=
  if h : (Λ.cell g i (i + 1)).Nonempty then h.choose else dflt

theorem slotVertex_eq {Λ : Layout V} {g i : ℕ} {dflt a : V} (h : Λ.cell g i (i + 1) = {a}) :
    slotVertex Λ g i dflt = a := by
  have hne : (Λ.cell g i (i + 1)).Nonempty := by rw [h]; exact singleton_nonempty a
  have key : ∀ z ∈ Λ.cell g i (i + 1), z = a := fun z hz => by
    rw [h] at hz; exact mem_singleton.mp hz
  simp only [slotVertex, hne, ↓reduceDIte]
  exact key _ hne.choose_spec

/-- First-edge loads: the size of each rank interval, on the edge to its endpoint. -/
def loadW (Λ : Layout V) (s : ℕ) (D : RouteData V) (x y : V) : ℝ :=
  if x ∈ Λ.single then
    ∑ g ∈ range (Λ.grp x), ∑ r ∈ rankSet s (D.cnt x g),
      if y ∈ Λ.cell g (D.ep x g r) (D.ep x g r + 1) then ((r - predRank s r : ℕ) : ℝ) else 0
  else 0

/-- The later rows with a request in group `g` whose endpoint is position `a` and whose rank
interval starts at or before position `u`. It is used only for `u < a` (`midPairs`); there, on
honest data, these are the rows whose rank interval containing `u` ends at `a`. -/
def midSet (Λ : Layout V) (s : ℕ) (cnt : V → ℕ → ℕ) (ep : V → ℕ → ℕ → ℕ) (g a u : ℕ) :
    Finset V :=
  Λ.single.filter fun v => g < Λ.grp v ∧
    ∃ r ∈ rankSet s (cnt v g), ep v g r = a ∧ intervalLo s (ep v g) r ≤ u

/-- Middle weights, from the endpoint `x` to an earlier vertex `y` of its group. -/
def midW (Λ : Layout V) (D : RouteData V) (x y : V) : ℝ :=
  if x ∈ Λ.single ∧ y ∈ Λ.single ∧ Λ.grp x = Λ.grp y ∧ Λ.pos y < Λ.pos x then
    (D.mid x y : ℝ) else 0

theorem loadW_nonneg (Λ : Layout V) (s : ℕ) (D : RouteData V) (x y : V) : 0 ≤ loadW Λ s D x y := by
  unfold loadW
  split_ifs
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity
  · exact le_rfl

theorem midW_nonneg (Λ : Layout V) (D : RouteData V) (x y : V) : 0 ≤ midW Λ D x y := by
  unfold midW; split_ifs <;> positivity

/-- The routed edges (vertex level). -/
def routeGraph (Λ : Layout V) (s : ℕ) (D : RouteData V) : WeightedGraph V where
  w x y := if x = y then 0 else
    loadW Λ s D x y + loadW Λ s D y x + midW Λ D x y + midW Λ D y x
  symm x y := by
    by_cases h : x = y
    · subst h; rfl
    · simp only [h, Ne.symm h, ↓reduceIte]; ring
  nonneg x y := by
    split_ifs
    · exact le_rfl
    · have := loadW_nonneg Λ s D x y
      have := loadW_nonneg Λ s D y x
      have := midW_nonneg Λ D x y
      have := midW_nonneg Λ D y x
      linarith
  diag x := by simp

/-- **The routed graph on block labels.** -/
def routedH (p : V → V) (Λ : Layout V) (s : ℕ) (D : RouteData V) : WeightedGraph V :=
  (pinGraph p D.pinTab).add (((groupGraph Λ D.grpTab).add (routeGraph Λ s D)).contract p)

/-! ## Splitting the input graph -/

/-- Edges with a nonsingleton endpoint. -/
def pinPart (G : WeightedGraph V) (Λ : Layout V) : WeightedGraph V where
  w x y := if x ∈ Λ.single ∧ y ∈ Λ.single then 0 else G.w x y
  symm x y := by simp only [and_comm, G.symm]
  nonneg x y := by split_ifs <;> simp [G.nonneg]
  diag x := by simp [G.diag]

/-- Single edges inside a group. -/
def samePart (G : WeightedGraph V) (Λ : Layout V) : WeightedGraph V where
  w x y := if x ∈ Λ.single ∧ y ∈ Λ.single ∧ Λ.grp x = Λ.grp y then G.w x y else 0
  symm x y := by
    rw [G.symm]
    congr 1
    exact propext ⟨fun h => ⟨h.2.1, h.1, h.2.2.symm⟩, fun h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  nonneg x y := by split_ifs <;> simp [G.nonneg]
  diag x := by simp [G.diag]

/-- Single edges between different groups. -/
def crossPart (G : WeightedGraph V) (Λ : Layout V) : WeightedGraph V where
  w x y := if x ∈ Λ.single ∧ y ∈ Λ.single ∧ Λ.grp x ≠ Λ.grp y then G.w x y else 0
  symm x y := by
    rw [G.symm]
    congr 1
    exact propext ⟨fun h => ⟨h.2.1, h.1, Ne.symm h.2.2⟩, fun h => ⟨h.2.1, h.1, Ne.symm h.2.2⟩⟩
  nonneg x y := by split_ifs <;> simp [G.nonneg]
  diag x := by simp

theorem cut_parts (G : WeightedGraph V) (Λ : Layout V) (S : Finset V) :
    G.cut S = (pinPart G Λ).cut S + (samePart G Λ).cut S + (crossPart G Λ).cut S := by
  simp only [cut, ← sum_add_distrib]
  apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
  simp only [pinPart, samePart, crossPart]
  by_cases hx : x ∈ Λ.single <;> by_cases hy : y ∈ Λ.single <;>
    by_cases hg : Λ.grp x = Λ.grp y <;> simp [hx, hy, hg]

theorem mem_pinned_iff {p : V → V} {x : V} : x ∈ pinned p ↔ p x ∈ pinnedLabels p := by
  constructor
  · intro hx; exact mem_image_of_mem p hx
  · intro hx
    obtain ⟨z, hz, hzx⟩ := mem_image.mp hx
    obtain ⟨u, hu, hpu⟩ := (mem_filter.mp hz).2
    simp only [pinned, mem_filter, mem_univ, true_and]
    by_cases hzx' : z = x
    · subst hzx'; exact ⟨u, hu, hpu⟩
    · exact ⟨z, hzx', hzx⟩

/-- On honest exact block rectangles, `pinGraph` is the contraction of `pinPart`. -/
theorem pinGraph_eq {G : WeightedGraph V} {p : V → V} {Λ : Layout V}
    (hsingle : Λ.single = (pinned p)ᶜ) {T : V → V → ℕ}
    (hT : ∀ α ∈ pinnedLabels p, ∀ β, β ≠ α → (T α β : ℝ) = G.cross (fiber p α) (fiber p β)) :
    pinGraph p T = (pinPart G Λ).contract p := by
  ext α β
  change _ = if α = β then 0 else (pinPart G Λ).cross (fiber p α) (fiber p β)
  by_cases hab : α = β
  · simp [pinGraph, hab]
  have hcross : (pinPart G Λ).cross (fiber p α) (fiber p β) =
      if α ∈ pinnedLabels p ∨ β ∈ pinnedLabels p then G.cross (fiber p α) (fiber p β) else 0 := by
    unfold cross
    split_ifs with hab'
    · apply sum_congr rfl; intro x hx; apply sum_congr rfl; intro y hy
      have hxp := (mem_fiber p α x).mp hx
      have hyp := (mem_fiber p β y).mp hy
      have : ¬ (x ∈ Λ.single ∧ y ∈ Λ.single) := by
        rw [hsingle]
        simp only [mem_compl, mem_pinned_iff, hxp, hyp]
        tauto
      simp [pinPart, this]
    · apply sum_eq_zero; intro x hx; apply sum_eq_zero; intro y hy
      have hxp := (mem_fiber p α x).mp hx
      have hyp := (mem_fiber p β y).mp hy
      have : x ∈ Λ.single ∧ y ∈ Λ.single := by
        rw [hsingle]
        simp only [mem_compl, mem_pinned_iff, hxp, hyp]
        tauto
      simp [pinPart, this]
  rw [hcross]
  simp only [pinGraph, hab, ↓reduceIte]
  by_cases ha : α ∈ pinnedLabels p <;> by_cases hb : β ∈ pinnedLabels p
  · simp only [ha, hb, and_self, ↓reduceIte, or_self]
    rw [hT α ha β (Ne.symm hab), hT β hb α hab, G.cross_comm (fiber p β)]
    ring
  · simp [ha, hb, hT α ha β (Ne.symm hab)]
  · simp [ha, hb, hT β hb α hab, G.cross_comm]
  · simp [ha, hb]

/-- On honest group rectangles, `groupGraph` is `samePart`. -/
theorem groupGraph_eq {G : WeightedGraph V} {Λ : Layout V} (hinj : Function.Injective Λ.ord)
    {T : V → V → ℕ} (hT : ∀ x ∈ Λ.single, ∀ y ∈ Λ.single, Λ.grp x = Λ.grp y →
      Λ.ord x < Λ.ord y → (T x y : ℝ) = G.w x y) :
    groupGraph Λ T = samePart G Λ := by
  ext x y
  simp only [groupGraph, samePart]
  split_ifs with h h1 h2
  · exact hT x h.1 y h.2.1 h.2.2 h1
  · rw [hT y h.2.1 x h.1 h.2.2.symm h2, G.symm]
  · have : x = y := hinj (by omega)
    subst this; simp [G.diag]
  · rfl

/-! ## Separation sums -/

/-- `1` when the shore separates `x` and `y`. -/
def sepI (S : Finset V) (x y : V) : ℝ := if (x ∈ S ↔ y ∈ S) then 0 else 1

theorem sepI_nonneg (S : Finset V) (x y : V) : 0 ≤ sepI S x y := by unfold sepI; split_ifs <;> norm_num

theorem sepI_self (S : Finset V) (x : V) : sepI S x x = 0 := by simp [sepI]

theorem sepI_comm (S : Finset V) (x y : V) : sepI S x y = sepI S y x := by
  unfold sepI; by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy]

theorem sepI_triangle (S : Finset V) (v a u : V) :
    sepI S v u ≤ sepI S v a + sepI S a u ∧
      sepI S v a + sepI S a u ≤ sepI S v u + 2 * sepI S v a := by
  unfold sepI
  by_cases hv : v ∈ S <;> by_cases ha : a ∈ S <;> by_cases hu : u ∈ S <;> simp [hv, ha, hu] <;>
    norm_num

theorem sum_sep (S : Finset V) (D : V → V → ℝ) :
    ∑ x ∈ S, ∑ y ∈ Sᶜ, (D x y + D y x) = ∑ x, ∑ y, sepI S x y * D x y := by
  have hin : ∀ x ∈ S, ∑ y, sepI S x y * D x y = ∑ y ∈ Sᶜ, D x y := by
    intro x hx
    rw [← sum_add_sum_compl S]
    have h1 : ∑ y ∈ S, sepI S x y * D x y = 0 :=
      sum_eq_zero fun y hy => by simp [sepI, hx, hy]
    rw [h1, _root_.zero_add]
    exact sum_congr rfl fun y hy => by simp [sepI, hx, mem_compl.mp hy]
  have hout : ∀ x ∈ Sᶜ, ∑ y, sepI S x y * D x y = ∑ y ∈ S, D x y := by
    intro x hx
    rw [← sum_add_sum_compl S]
    have h1 : ∑ y ∈ Sᶜ, sepI S x y * D x y = 0 :=
      sum_eq_zero fun y hy => by simp [sepI, mem_compl.mp hx, mem_compl.mp hy]
    rw [h1, _root_.add_zero]
    exact sum_congr rfl fun y hy => by simp [sepI, mem_compl.mp hx, hy]
  rw [← sum_add_sum_compl S (fun x => ∑ y, sepI S x y * D x y), sum_congr rfl hin,
    sum_congr rfl hout]
  simp only [sum_add_distrib]
  congr 1
  exact Finset.sum_comm

theorem cut_eq_sum_sep (K : WeightedGraph V) (S : Finset V) (D : V → V → ℝ)
    (hD : ∀ x y, x ≠ y → K.w x y = D x y + D y x) :
    K.cut S = ∑ x, ∑ y, sepI S x y * D x y := by
  rw [← sum_sep]
  apply sum_congr rfl; intro x hx; apply sum_congr rfl; intro y hy
  exact hD x y (fun h => by subst h; exact mem_compl.mp hy hx)

/-! ## The routed cut on honest data -/

section Honest

variable {G : WeightedGraph V} {Λ : Layout V} {s : ℕ} {D : RouteData V}

/-- The endpoint vertex of a request (meaningful on honest data). -/
def endV (Λ : Layout V) (D : RouteData V) (v : V) (g r : ℕ) : V :=
  slotVertex Λ g (D.ep v g r) v

/-- The routed neighbours of a request. -/
def reqI (G : WeightedGraph V) (Λ : Layout V) (s : ℕ) (D : RouteData V) (v : V) (g r : ℕ) :
    Finset V := rankInterval G Λ s v g (D.ep v g) r

/-- The honest-data assumptions on rows. -/
def HonestRows (G : WeightedGraph V) (Λ : Layout V) (s : ℕ) (D : RouteData V) : Prop :=
  ∀ v ∈ Λ.single, ∀ g < Λ.grp v, HonestRow G Λ s v g (D.cnt v g) (D.ep v g)

theorem endV_slot (hinj : Function.Injective Λ.ord) (hR : HonestRows G Λ s D) {v : V}
    (hv : v ∈ Λ.single) {g r : ℕ} (hg : g < Λ.grp v) (hr : r ∈ rankSet s (D.cnt v g)) :
    Λ.cell g (D.ep v g r) (D.ep v g r + 1) = {endV Λ D v g r} ∧
      0 < G.w v (endV Λ D v g r) := by
  obtain ⟨a, ha, hadj⟩ := (hR v hv g hg).slot_eq hinj hr
  rw [show endV Λ D v g r = a from slotVertex_eq ha]
  exact ⟨ha, hadj⟩

/-- The load part of the routed cut. -/
theorem sum_sep_loadW (hs : 1 ≤ s) (hinj : Function.Injective Λ.ord) (hR : HonestRows G Λ s D)
    (S : Finset V) :
    ∑ x, ∑ y, sepI S x y * loadW Λ s D x y =
      ∑ v ∈ Λ.single, ∑ g ∈ range (Λ.grp v), ∑ r ∈ rankSet s (D.cnt v g),
        ∑ _u ∈ reqI G Λ s D v g r, sepI S v (endV Λ D v g r) := by
  rw [← sum_add_sum_compl Λ.single]
  have h0 : ∑ x ∈ Λ.singleᶜ, ∑ y, sepI S x y * loadW Λ s D x y = 0 :=
    sum_eq_zero fun x hx => sum_eq_zero fun y _ => by simp [loadW, mem_compl.mp hx]
  rw [h0, _root_.add_zero]
  apply sum_congr rfl; intro v hv
  simp only [loadW, hv, ↓reduceIte, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro g hg
  rw [sum_comm]
  apply sum_congr rfl; intro r hr
  have hg' : g < Λ.grp v := mem_range.mp hg
  obtain ⟨hslot, _⟩ := endV_slot hinj hR hv hg' hr
  rw [sum_const]
  change _ = (rankInterval G Λ s v g (D.ep v g) r).card • _
  rw [(hR v hv g hg').card_rankInterval hs hinj hr, nsmul_eq_mul]
  rw [hslot]
  rw [Finset.sum_eq_single (endV Λ D v g r)]
  · simp only [mem_singleton, ↓reduceIte]
    push_cast [Nat.cast_sub (predRank_lt (mem_rankSet.mp hr).1).le]
    ring
  · intro y _ hy; simp [hy]
  · intro h; exact absurd (mem_univ _) h

theorem cross_singleton_left (K : WeightedGraph V) (y : V) (M : Finset V) :
    K.cross {y} M = ∑ v ∈ M, K.w y v := by simp [cross]

/-- The middle part of the routed cut. -/
theorem sum_sep_midW (hG : Unweighted G) (hs : 1 ≤ s) (hb : 0 < Λ.b)
    (hinj : Function.Injective Λ.ord) (hR : HonestRows G Λ s D)
    (hmid : ∀ x ∈ Λ.single, ∀ y ∈ Λ.single, Λ.grp x = Λ.grp y → Λ.pos y < Λ.pos x →
      (D.mid x y : ℝ) =
        G.cross {y} (midSet Λ s D.cnt D.ep (Λ.grp x) (Λ.pos x) (Λ.pos y)))
    (S : Finset V) :
    ∑ x, ∑ y, sepI S x y * midW Λ D x y =
      ∑ v ∈ Λ.single, ∑ g ∈ range (Λ.grp v), ∑ r ∈ rankSet s (D.cnt v g),
        ∑ u ∈ reqI G Λ s D v g r, sepI S (endV Λ D v g r) u := by
  -- Expand the middle weights as sums over rows.
  have hexp : ∀ x y, sepI S x y * midW Λ D x y = ∑ v ∈ Λ.single,
      (if x ∈ Λ.single ∧ y ∈ Λ.single ∧ Λ.grp x = Λ.grp y ∧
          Λ.pos y < Λ.pos x ∧ v ∈ midSet Λ s D.cnt D.ep (Λ.grp x) (Λ.pos x) (Λ.pos y)
        then sepI S x y * G.w v y else 0) := by
    intro x y
    unfold midW
    split_ifs with hc
    · rw [hmid x hc.1 y hc.2.1 hc.2.2.1 hc.2.2.2, cross_singleton_left, mul_sum]
      have hsub : midSet Λ s D.cnt D.ep (Λ.grp x) (Λ.pos x) (Λ.pos y) ⊆ Λ.single :=
        filter_subset _ _
      rw [← sum_subset hsub (fun v _ hv => by simp [hv])]
      apply sum_congr rfl; intro v hv
      rw [ite_true_of ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hv⟩, G.symm]
    · rw [mul_zero]
      symm
      apply sum_eq_zero; intro v _
      rw [ite_false_of]
      tauto
  simp_rw [hexp]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun y _ => Finset.sum_comm)]
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro v hv
  have hrhs : ∑ g ∈ range (Λ.grp v), ∑ r ∈ rankSet s (D.cnt v g),
      ∑ u ∈ reqI G Λ s D v g r, sepI S (endV Λ D v g r) u =
      ∑ u, ∑ g ∈ range (Λ.grp v), ∑ r ∈ rankSet s (D.cnt v g),
        if u ∈ reqI G Λ s D v g r then sepI S (endV Λ D v g r) u else 0 := by
    rw [sum_comm]; apply sum_congr rfl; intro g _
    rw [sum_comm]; apply sum_congr rfl; intro r _
    rw [sum_ite_mem, univ_inter]
  rw [hrhs]
  apply sum_congr rfl; intro y _
  -- Fixed row `v` and vertex `y`.
  by_cases hw : G.w v y = 0
  · have hl : ∀ x, (if x ∈ Λ.single ∧ y ∈ Λ.single ∧ Λ.grp x = Λ.grp y ∧
          Λ.pos y < Λ.pos x ∧ v ∈ midSet Λ s D.cnt D.ep (Λ.grp x) (Λ.pos x) (Λ.pos y)
        then sepI S x y * G.w v y else 0) = 0 := fun x => by simp [hw]
    rw [sum_congr rfl fun x _ => hl x, sum_const_zero]
    symm
    apply sum_eq_zero; intro g _; apply sum_eq_zero; intro r _
    rw [ite_false_of]
    simp only [reqI, rankInterval, mem_inter, mem_adj, not_and]
    intro _; rw [hw]; exact lt_irrefl 0
  have hw1 : G.w v y = 1 := (hG v y).resolve_left hw
  by_cases hy : y ∈ Λ.single ∧ Λ.grp y < Λ.grp v
  · obtain ⟨hys, hyg⟩ := hy
    set g₀ := Λ.grp y
    have hrow := hR v hv g₀ hyg
    have hyc : y ∈ Λ.cell g₀ 0 Λ.b ∩ adj G v := by
      simp only [mem_inter, Layout.mem_cell, mem_adj]
      exact ⟨⟨hys, rfl, Nat.zero_le _, Λ.pos_lt hb y⟩, by rw [hw1]; exact one_pos⟩
    obtain ⟨r₀, hr₀, hyr₀⟩ := hrow.mem_some_rankInterval hs hb hinj hyc
    set a := endV Λ D v g₀ r₀
    obtain ⟨hslot, _⟩ := endV_slot hinj hR hv hyg hr₀
    have hamem : a ∈ Λ.cell g₀ (D.ep v g₀ r₀) (D.ep v g₀ r₀ + 1) := by
      rw [hslot]; exact mem_singleton_self a
    simp only [Layout.mem_cell] at hamem
    have hyI := hyr₀
    simp only [rankInterval, mem_inter, Layout.mem_cell] at hyI
    -- right side: only `g₀`, `r₀` contribute
    have hR' : ∑ g ∈ range (Λ.grp v), ∑ r ∈ rankSet s (D.cnt v g),
        (if y ∈ reqI G Λ s D v g r then sepI S (endV Λ D v g r) y else 0) = sepI S a y := by
      rw [Finset.sum_eq_single g₀]
      · rw [Finset.sum_eq_single r₀]
        · simp [show y ∈ reqI G Λ s D v g₀ r₀ from hyr₀, a]
        · intro r hr hne
          rw [ite_false_of]
          intro hyr
          exact disjoint_left.mp (hrow.rankInterval_disjoint hs hinj hr hr₀ hne) hyr hyr₀
        · intro h; exact absurd hr₀ h
      · intro g _ hne
        apply sum_eq_zero; intro r _
        rw [ite_false_of]
        intro hyr
        simp only [reqI, rankInterval, mem_inter, Layout.mem_cell] at hyr
        exact hne hyr.1.2.1.symm
      · intro h; exact absurd (mem_range.mpr hyg) h
    rw [hR']
    by_cases hay : a = y
    · rw [hay, sepI_self]
      apply sum_eq_zero; intro x _
      split_ifs with hc
      · exfalso
        obtain ⟨hxs, _, hxg, hlt, hvm⟩ := hc
        obtain ⟨_, r, hr, hep, hlo⟩ := (mem_filter.mp hvm).2
        have hyr : y ∈ reqI G Λ s D v g₀ r := by
          simp only [reqI, rankInterval, mem_inter, Layout.mem_cell, mem_adj]
          rw [hxg] at hep hlo
          refine ⟨⟨hys, rfl, hlo, by omega⟩, by rw [hw1]; exact one_pos⟩
        rw [hxg] at hr
        have hrr : r = r₀ := by
          by_contra hne
          exact disjoint_left.mp (hrow.rankInterval_disjoint hs hinj hr hr₀ hne) hyr hyr₀
        subst hrr
        have : Λ.pos y = D.ep v g₀ r := by
          rw [← hay]; have := hamem.2.2; omega
        rw [hxg] at hep
        omega
      · rfl
    · rw [Finset.sum_eq_single a]
      · have hpos : Λ.pos y < Λ.pos a := by
          have h1 : Λ.pos y ≤ D.ep v g₀ r₀ := by omega
          have h2 : Λ.pos y ≠ Λ.pos a := fun he =>
            hay (Layout.eq_of_grp_pos hinj (hamem.2.1.trans rfl) he.symm)
          omega
        have hvm : v ∈ midSet Λ s D.cnt D.ep (Λ.grp a) (Λ.pos a) (Λ.pos y) := by
          simp only [midSet, mem_filter]
          rw [hamem.2.1]
          refine ⟨hv, hyg, r₀, hr₀, by omega, hyI.1.2.2.1⟩
        rw [ite_true_of ⟨hamem.1, hys, hamem.2.1, hpos, hvm⟩, hw1, mul_one]
      · intro x _ hxa
        split_ifs with hc
        · exfalso
          obtain ⟨hxs, _, hxg, hlt, hvm⟩ := hc
          obtain ⟨_, r, hr, hep, hlo⟩ := (mem_filter.mp hvm).2
          rw [hxg] at hep hlo hr
          have hyr : y ∈ reqI G Λ s D v g₀ r := by
            simp only [reqI, rankInterval, mem_inter, Layout.mem_cell, mem_adj]
            refine ⟨⟨hys, rfl, hlo, by omega⟩, by rw [hw1]; exact one_pos⟩
          have hrr : r = r₀ := by
            by_contra hne
            exact disjoint_left.mp (hrow.rankInterval_disjoint hs hinj hr hr₀ hne) hyr hyr₀
          subst hrr
          have hxc : x ∈ Λ.cell g₀ (D.ep v g₀ r) (D.ep v g₀ r + 1) := by
            simp only [Layout.mem_cell]; exact ⟨hxs, hxg, by omega, by omega⟩
          rw [hslot, mem_singleton] at hxc
          exact hxa hxc
        · rfl
      · intro h; exact absurd (mem_univ a) h
  · -- `y` is not in an earlier group of `v`: both sides vanish.
    have hl : ∀ x, (if x ∈ Λ.single ∧ y ∈ Λ.single ∧ Λ.grp x = Λ.grp y ∧
          Λ.pos y < Λ.pos x ∧ v ∈ midSet Λ s D.cnt D.ep (Λ.grp x) (Λ.pos x) (Λ.pos y)
        then sepI S x y * G.w v y else 0) = 0 := by
      intro x
      rw [ite_false_of]
      rintro ⟨_, hys, hxg, _, hvm⟩
      have := (mem_filter.mp hvm).2.1
      exact hy ⟨hys, by omega⟩
    rw [sum_congr rfl fun x _ => hl x, sum_const_zero]
    symm
    apply sum_eq_zero; intro g hg; apply sum_eq_zero; intro r _
    rw [ite_false_of]
    intro hyr
    simp only [reqI, rankInterval, mem_inter, Layout.mem_cell] at hyr
    exact hy ⟨hyr.1.1, by rw [hyr.1.2.1]; exact mem_range.mp hg⟩

/-- The oriented cross-group weights. -/
def crossD (G : WeightedGraph V) (Λ : Layout V) (x y : V) : ℝ :=
  if x ∈ Λ.single ∧ y ∈ Λ.single ∧ Λ.grp y < Λ.grp x then G.w x y else 0

theorem crossPart_cut (S : Finset V) :
    (crossPart G Λ).cut S = ∑ x, ∑ y, sepI S x y * crossD G Λ x y := by
  apply cut_eq_sum_sep
  intro x y _
  simp only [crossPart, crossD]
  by_cases hx : x ∈ Λ.single <;> by_cases hy : y ∈ Λ.single <;> simp only [hx, hy, true_and,
    false_and, and_false, ↓reduceIte, _root_.add_zero]
  rcases lt_trichotomy (Λ.grp x) (Λ.grp y) with h | h | h
  · simp [h.ne, h, not_lt.mpr h.le, G.symm x y]
  · simp [h]
  · simp [h.ne', h, not_lt.mpr h.le]

/-- The cross-group cut, regrouped by requests. -/
theorem crossPart_cut_eq (hG : Unweighted G) (hs : 1 ≤ s) (hb : 0 < Λ.b)
    (hinj : Function.Injective Λ.ord) (hR : HonestRows G Λ s D) (S : Finset V) :
    (crossPart G Λ).cut S =
      ∑ v ∈ Λ.single, ∑ g ∈ range (Λ.grp v), ∑ r ∈ rankSet s (D.cnt v g),
        ∑ u ∈ reqI G Λ s D v g r, sepI S v u := by
  rw [crossPart_cut, ← sum_add_sum_compl Λ.single]
  have h0 : ∑ x ∈ Λ.singleᶜ, ∑ y, sepI S x y * crossD G Λ x y = 0 :=
    sum_eq_zero fun x hx => sum_eq_zero fun y _ => by simp [crossD, mem_compl.mp hx]
  rw [h0, _root_.add_zero]
  apply sum_congr rfl; intro v hv
  -- regroup the neighbours by group, then by rank interval
  have hgroup : ∀ g ∈ range (Λ.grp v), ∑ r ∈ rankSet s (D.cnt v g),
      ∑ u ∈ reqI G Λ s D v g r, sepI S v u = ∑ u ∈ Λ.cell g 0 Λ.b ∩ adj G v, sepI S v u := by
    intro g hg
    have hrow := hR v hv g (mem_range.mp hg)
    rw [← hrow.biUnion_rankInterval hs hb hinj, sum_biUnion]
    · rfl
    · intro r hr r' hr' hne
      exact hrow.rankInterval_disjoint hs hinj hr hr' hne
  rw [sum_congr rfl hgroup]
  rw [← sum_biUnion]
  · symm
    rw [← sum_subset (subset_univ _)]
    · apply sum_congr rfl; intro y hy
      obtain ⟨g, hg, hyg⟩ := mem_biUnion.mp hy
      simp only [mem_inter, Layout.mem_cell, mem_adj] at hyg
      have hw1 : G.w v y = 1 := (hG v y).resolve_left hyg.2.ne'
      have hcond : v ∈ Λ.single ∧ y ∈ Λ.single ∧ Λ.grp y < Λ.grp v :=
        ⟨hv, hyg.1.1, by rw [hyg.1.2.1]; exact mem_range.mp hg⟩
      simp only [crossD, ite_true_of hcond, hw1, mul_one]
    · intro y _ hy
      unfold crossD
      by_cases hc : v ∈ Λ.single ∧ y ∈ Λ.single ∧ Λ.grp y < Λ.grp v
      · rw [ite_true_of hc]
        rcases hG v y with hz | ho
        · rw [hz, mul_zero]
        · exfalso
          apply hy
          refine mem_biUnion.mpr ⟨Λ.grp y, mem_range.mpr hc.2.2, ?_⟩
          exact mem_inter.mpr ⟨Layout.mem_cell.mpr ⟨hc.2.1, rfl, Nat.zero_le _, Λ.pos_lt hb y⟩,
            mem_adj.mpr (by rw [ho]; exact one_pos)⟩
      · rw [ite_false_of hc, mul_zero]
  · intro g _ g' _ hne
    apply disjoint_left.mpr
    intro y hy hy'
    simp only [mem_inter, Layout.mem_cell] at hy hy'
    exact hne (hy.1.2.1.symm.trans hy'.1.2.1)

/-- The first edges carry at most `s` routed edges each, and are distinct true edges. -/
theorem load_sum_le (hG : Unweighted G) (hs : 1 ≤ s) (_hb : 0 < Λ.b)
    (hinj : Function.Injective Λ.ord) (hR : HonestRows G Λ s D) (S : Finset V) :
    ∑ v ∈ Λ.single, ∑ g ∈ range (Λ.grp v), ∑ r ∈ rankSet s (D.cnt v g),
        ∑ _u ∈ reqI G Λ s D v g r, sepI S v (endV Λ D v g r) ≤ s * (crossPart G Λ).cut S := by
  rw [crossPart_cut, mul_sum]
  rw [← sum_add_sum_compl Λ.single (fun x => (s : ℝ) * ∑ y, sepI S x y * crossD G Λ x y)]
  have h0 : ∑ x ∈ Λ.singleᶜ, (s : ℝ) * ∑ y, sepI S x y * crossD G Λ x y = 0 :=
    sum_eq_zero fun x hx => by
      rw [sum_eq_zero fun y _ => by simp [crossD, mem_compl.mp hx], mul_zero]
  rw [h0, _root_.add_zero]
  apply sum_le_sum; intro v hv
  -- bound each interval by `s`
  have hstep : ∑ g ∈ range (Λ.grp v), ∑ r ∈ rankSet s (D.cnt v g),
      ∑ u ∈ reqI G Λ s D v g r, sepI S v (endV Λ D v g r) ≤
      s * ∑ g ∈ range (Λ.grp v), ∑ r ∈ rankSet s (D.cnt v g), sepI S v (endV Λ D v g r) := by
    rw [mul_sum]
    apply sum_le_sum; intro g hg
    rw [mul_sum]
    apply sum_le_sum; intro r hr
    have hrow := hR v hv g (mem_range.mp hg)
    rw [sum_const, show (reqI G Λ s D v g r).card = r - predRank s r from
      hrow.card_rankInterval hs hinj hr, nsmul_eq_mul]
    have hle := sub_predRank_le hs (mem_rankSet.mp hr).1
    have : ((r - predRank s r : ℕ) : ℝ) ≤ s := by exact_mod_cast hle
    exact mul_le_mul_of_nonneg_right this (sepI_nonneg _ _ _)
  refine hstep.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  -- distinct requests have distinct endpoint vertices
  rw [sum_sigma']
  rw [← sum_image (s := (range (Λ.grp v)).sigma fun g => rankSet s (D.cnt v g))
    (g := fun q => endV Λ D v q.1 q.2) (f := fun y => sepI S v y)]
  · refine (sum_congr rfl ?_).trans_le (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_)
    · intro y hy
      obtain ⟨⟨g, r⟩, hq, rfl⟩ := mem_image.mp hy
      obtain ⟨hg, hr⟩ := mem_sigma.mp hq
      obtain ⟨hslot, hadj⟩ := endV_slot hinj hR hv (mem_range.mp hg) hr
      have hm : endV Λ D v g r ∈ Λ.cell g (D.ep v g r) (D.ep v g r + 1) := by
        rw [hslot]; exact mem_singleton_self _
      simp only [Layout.mem_cell] at hm
      have hw1 : G.w v (endV Λ D v g r) = 1 := (hG v _).resolve_left hadj.ne'
      have hcond : v ∈ Λ.single ∧ endV Λ D v g r ∈ Λ.single ∧
          Λ.grp (endV Λ D v g r) < Λ.grp v := ⟨hv, hm.1, by rw [hm.2.1]; exact mem_range.mp hg⟩
      simp only [crossD, ite_true_of hcond, hw1, mul_one]
    · intro y _ _
      exact mul_nonneg (sepI_nonneg _ _ _)
        (show (0 : ℝ) ≤ crossD G Λ v y by unfold crossD; split_ifs <;> simp [G.nonneg])
  · rintro ⟨g, r⟩ hq ⟨g', r'⟩ hq' he
    obtain ⟨hg, hr⟩ := mem_sigma.mp (mem_coe.mp hq)
    obtain ⟨hg', hr'⟩ := mem_sigma.mp (mem_coe.mp hq')
    simp only at hg hr hg' hr' he
    obtain ⟨hslot, _⟩ := endV_slot hinj hR hv (mem_range.mp hg) hr
    obtain ⟨hslot', _⟩ := endV_slot hinj hR hv (mem_range.mp hg') hr'
    have hm : endV Λ D v g r ∈ Λ.cell g (D.ep v g r) (D.ep v g r + 1) := by
      rw [hslot]; exact mem_singleton_self _
    have hm' : endV Λ D v g' r' ∈ Λ.cell g' (D.ep v g' r') (D.ep v g' r' + 1) := by
      rw [hslot']; exact mem_singleton_self _
    rw [he] at hm
    simp only [Layout.mem_cell] at hm hm'
    have hgg : g = g' := hm.2.1.symm.trans hm'.2.1
    subst hgg
    have hpos : D.ep v g r = D.ep v g r' := by omega
    have hrr := (hR v hv g (mem_range.mp hg)).ep_injOn hinj hr hr' hpos
    rw [hrr]

/-- **The routed cut is between the cross-group cut and `1 + 2s` times it.** -/
theorem routeGraph_cut (hG : Unweighted G) (hs : 1 ≤ s) (hb : 0 < Λ.b)
    (hinj : Function.Injective Λ.ord) (hR : HonestRows G Λ s D)
    (hmid : ∀ x ∈ Λ.single, ∀ y ∈ Λ.single, Λ.grp x = Λ.grp y → Λ.pos y < Λ.pos x →
      (D.mid x y : ℝ) =
        G.cross {y} (midSet Λ s D.cnt D.ep (Λ.grp x) (Λ.pos x) (Λ.pos y)))
    (S : Finset V) :
    (crossPart G Λ).cut S ≤ (routeGraph Λ s D).cut S ∧
      (routeGraph Λ s D).cut S ≤ (1 + 2 * s) * (crossPart G Λ).cut S := by
  have hroute : (routeGraph Λ s D).cut S =
      ∑ x, ∑ y, sepI S x y * (loadW Λ s D x y + midW Λ D x y) := by
    apply cut_eq_sum_sep
    intro x y hxy
    simp only [routeGraph, hxy, ↓reduceIte]; ring
  simp only [mul_add, sum_add_distrib] at hroute
  rw [sum_sep_loadW hs hinj hR, sum_sep_midW hG hs hb hinj hR hmid] at hroute
  have hcross := crossPart_cut_eq hG hs hb hinj hR S (D := D)
  have hload := load_sum_le hG hs hb hinj hR S (D := D)
  rw [← sum_add_distrib] at hroute
  simp only [← sum_add_distrib] at hroute
  constructor
  · rw [hcross, hroute]
    apply sum_le_sum; intro v _; apply sum_le_sum; intro g _; apply sum_le_sum; intro r _
    apply sum_le_sum; intro u _
    exact (sepI_triangle S v (endV Λ D v g r) u).1
  · have hup : (routeGraph Λ s D).cut S ≤ (crossPart G Λ).cut S +
        2 * ∑ v ∈ Λ.single, ∑ g ∈ range (Λ.grp v), ∑ r ∈ rankSet s (D.cnt v g),
          ∑ _u ∈ reqI G Λ s D v g r, sepI S v (endV Λ D v g r) := by
      rw [hcross, hroute]
      simp only [mul_sum, ← sum_add_distrib]
      apply sum_le_sum; intro v _; apply sum_le_sum; intro g _; apply sum_le_sum; intro r _
      apply sum_le_sum; intro u _
      exact (sepI_triangle S v (endV Λ D v g r) u).2
    nlinarith

end Honest

/-- **Quality of the routed graph** (on honest data). -/
theorem routedH_quality {G : WeightedGraph V} (hG : Unweighted G) {p : V → V} {Λ : Layout V}
    {s : ℕ} {D : RouteData V} (hs : 1 ≤ s) (hb : 0 < Λ.b) (hinj : Function.Injective Λ.ord)
    (hsingle : Λ.single = (pinned p)ᶜ)
    (hpin : ∀ α ∈ pinnedLabels p, ∀ β, β ≠ α →
      (D.pinTab α β : ℝ) = G.cross (fiber p α) (fiber p β))
    (hgrp : ∀ x ∈ Λ.single, ∀ y ∈ Λ.single, Λ.grp x = Λ.grp y → Λ.ord x < Λ.ord y →
      (D.grpTab x y : ℝ) = G.w x y)
    (hR : HonestRows G Λ s D)
    (hmid : ∀ x ∈ Λ.single, ∀ y ∈ Λ.single, Λ.grp x = Λ.grp y → Λ.pos y < Λ.pos x →
      (D.mid x y : ℝ) =
        G.cross {y} (midSet Λ s D.cnt D.ep (Λ.grp x) (Λ.pos x) (Λ.pos y))) :
    Quality G p (routedH p Λ s D) ((1 + 2 * s : ℕ) : ℝ) := by
  intro T
  set S := pull p T
  have hH : (routedH p Λ s D).cut T =
      (pinPart G Λ).cut S + (samePart G Λ).cut S + (routeGraph Λ s D).cut S := by
    simp only [routedH, cut_add, cut_contract, pinGraph_eq hsingle hpin, groupGraph_eq hinj hgrp]
    ring
  have hGc := cut_parts G Λ S
  obtain ⟨h1, h2⟩ := routeGraph_cut hG hs hb hinj hR hmid S
  have hp := (pinPart G Λ).cut_nonneg S
  have hsm := (samePart G Λ).cut_nonneg S
  have hsR : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  rw [hH, hGc]
  push_cast
  constructor
  · linarith
  · nlinarith

end

end CutQueryComplexity.UnitAllPairsMinCut
