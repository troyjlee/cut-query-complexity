import CutQueryComplexity.UnitAllPairsMinCut.RankCost
import CutQueryComplexity.UnitAllPairsMinCut.FriendlyPartition
import CutQueryComplexity.GHReduction.Programs
import CutQueryComplexity.TwoRespecting.ProgInterface

/-! # The queries of one routing round

`routeDataProg p Λ s` learns, with rectangles of three cut queries each:
the exact block rectangles `e(fiber α, fiber β)` for a nonsingleton label `α` and an occupied
label `β ≠ α` (`pinPairs`), the single edges inside each group (`grpPairs`), the row counts
`e({v}, group g)` for every singleton row `v` and earlier group `g` (`cntKeys`), the rank
endpoints (`searchProg`), and the middle rectangles `e({y}, midSet …)` (`midPairs`).

`routeData_honest`: on an unweighted graph every learned table is honest in the sense required
by `routedH_quality`. `routeData_cost`: the honest cost is at most
`3 k N + 6 N b + 3 N ⌊N/b⌋ + (rank search)`, with `k` the number of nonsingleton labels.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CutQueryComplexity.UnitAllPairsMinCut

open WeightedGraph Finset AllPairsAudit UnitGlobalMinCut Search StarContraction2022.Recovery
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Key sets -/

def pinPairs (p : V → V) : Finset (V × V) :=
  (pinnedLabels p ×ˢ univ.image p).filter fun ab => ab.1 ≠ ab.2

def grpPairs (Λ : Layout V) : Finset (V × V) :=
  (Λ.single ×ˢ Λ.single).filter fun xy => Λ.grp xy.1 = Λ.grp xy.2 ∧ Λ.ord xy.1 < Λ.ord xy.2

def cntKeys (Λ : Layout V) : Finset (V × ℕ) :=
  Λ.single.biUnion fun v => (range (Λ.grp v)).image (Prod.mk v)

def midPairs (Λ : Layout V) : Finset (V × V) :=
  (Λ.single ×ˢ Λ.single).filter fun xy => Λ.grp xy.1 = Λ.grp xy.2 ∧ Λ.pos xy.2 < Λ.pos xy.1

/-- **The queries of one round.** -/
def routeDataProg (p : V → V) (Λ : Layout V) (s : ℕ) : Comp (Finset V) ℝ (RouteData V) :=
  (Comp.tabulate (fun ab : V × V => rectQ (fiber p ab.1) (fiber p ab.2))
    (pinPairs p).toList).bind fun pinT =>
  (Comp.tabulate (fun xy : V × V => rectQ {xy.1} {xy.2}) (grpPairs Λ).toList).bind fun grpT =>
  (Comp.tabulate (fun vg : V × ℕ => rectQ {vg.1} (Λ.cell vg.2 0 Λ.b))
    (cntKeys Λ).toList).bind fun cntT =>
  (searchProg Λ s fun v g => (cntT (v, g)).getD 0).bind fun ep =>
  (Comp.tabulate (fun xy : V × V => rectQ {xy.2}
      (midSet Λ s (fun v g => (cntT (v, g)).getD 0) ep (Λ.grp xy.1) (Λ.pos xy.1) (Λ.pos xy.2)))
    (midPairs Λ).toList).map fun midT =>
  { pinTab := fun α β => (pinT (α, β)).getD 0
    grpTab := fun x y => (grpT (x, y)).getD 0
    cnt := fun v g => (cntT (v, g)).getD 0
    ep := ep
    mid := fun x y => (midT (x, y)).getD 0 }

/-! ## Honest runs -/

theorem pinned_of_mem_fiber {p : V → V} {α x : V} (hα : α ∈ pinnedLabels p) (hx : p x = α) :
    x ∈ pinned p := mem_pinned_iff.mpr (hx ▸ hα)

/-- **Every learned table is honest.** -/
theorem routeData_honest {G : WeightedGraph V} (hG : Unweighted G) {p : V → V} {Λ : Layout V}
    {s : ℕ} (hb : 0 < Λ.b) :
    let D := (routeDataProg p Λ s).eval G.cut
    (∀ α ∈ pinnedLabels p, ∀ β, β ≠ α →
        (D.pinTab α β : ℝ) = G.cross (fiber p α) (fiber p β)) ∧
      (∀ x ∈ Λ.single, ∀ y ∈ Λ.single, Λ.grp x = Λ.grp y → Λ.ord x < Λ.ord y →
        (D.grpTab x y : ℝ) = G.w x y) ∧
      (∀ v ∈ Λ.single, ∀ g < Λ.grp v, D.cnt v g = pref G Λ v g Λ.b) ∧
      HonestRows G Λ s D ∧
      (∀ x ∈ Λ.single, ∀ y ∈ Λ.single, Λ.grp x = Λ.grp y → Λ.pos y < Λ.pos x →
        (D.mid x y : ℝ) = G.cross {y} (midSet Λ s D.cnt D.ep (Λ.grp x) (Λ.pos x) (Λ.pos y))) := by
  intro D
  have hcnt : ∀ v ∈ Λ.single, ∀ g < Λ.grp v, D.cnt v g = pref G Λ v g Λ.b := by
    intro v hv g hg
    have hkey : (v, g) ∈ (cntKeys Λ).toList := mem_toList.mpr (mem_biUnion.mpr
      ⟨v, hv, mem_image.mpr ⟨g, mem_range.mpr hg, rfl⟩⟩)
    have hdisj : Disjoint ({v} : Finset V) (Λ.cell g 0 Λ.b) := by
      rw [disjoint_singleton_left]
      simp only [Layout.mem_cell, not_and]
      intro _ hgv; omega
    simp only [D, routeDataProg, Comp.eval_bind, Comp.eval_map, Comp.eval_tabulate,
      ite_true_of hkey, Option.getD_some]
    rw [rectQ_eval hG hdisj, crossNat_singleton]
    rfl
  refine ⟨?_, ?_, hcnt, ?_, ?_⟩
  · intro α hα β hβ
    by_cases hocc : β ∈ univ.image p
    · have hkey : (α, β) ∈ (pinPairs p).toList := mem_toList.mpr (mem_filter.mpr
        ⟨mem_product.mpr ⟨hα, hocc⟩, Ne.symm hβ⟩)
      have hdisj : Disjoint (fiber p α) (fiber p β) := by
        apply disjoint_left.mpr
        intro x hx hx'
        exact hβ (((mem_fiber p α x).mp hx).symm.trans ((mem_fiber p β x).mp hx')).symm
      simp only [D, routeDataProg, Comp.eval_bind, Comp.eval_map, Comp.eval_tabulate,
        ite_true_of hkey, Option.getD_some]
      rw [rectQ_eval hG hdisj, ← cross_eq_crossNat hG]
    · have hkey : (α, β) ∉ (pinPairs p).toList := by
        rw [mem_toList]; intro h
        exact hocc (mem_product.mp (mem_filter.mp h).1).2
      have hempty : fiber p β = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact hocc (mem_image.mpr ⟨x, mem_univ x, (mem_fiber p β x).mp hx⟩)
      simp only [D, routeDataProg, Comp.eval_bind, Comp.eval_map, Comp.eval_tabulate,
        ite_false_of hkey, Option.getD_none]
      rw [hempty]; simp [cross]
  · intro x hx y hy hg hlt
    have hkey : (x, y) ∈ (grpPairs Λ).toList :=
      mem_toList.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hg, hlt⟩)
    have hxy : x ≠ y := fun h => by subst h; omega
    have hdisj : Disjoint ({x} : Finset V) {y} := disjoint_singleton.mpr hxy
    simp only [D, routeDataProg, Comp.eval_bind, Comp.eval_map, Comp.eval_tabulate,
      ite_true_of hkey, Option.getD_some]
    rw [rectQ_eval hG hdisj, ← cross_eq_crossNat hG]
    simp [cross]
  · intro v hv g hg
    have := searchProg_honest (s := s) hG hb hcnt v hv g hg
    simpa only [D, routeDataProg, Comp.eval_bind, Comp.eval_map] using this
  · intro x hx y hy hg hlt
    have hkey : (x, y) ∈ (midPairs Λ).toList :=
      mem_toList.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hg, hlt⟩)
    have hdisj : ∀ M : Finset V, (∀ v ∈ M, Λ.grp x < Λ.grp v) → Disjoint ({y} : Finset V) M := by
      intro M hM
      rw [disjoint_singleton_left]
      intro hyM
      have := hM y hyM
      omega
    simp only [D, routeDataProg, Comp.eval_bind, Comp.eval_map, Comp.eval_tabulate,
      ite_true_of hkey, Option.getD_some]
    rw [rectQ_eval hG (hdisj _ fun v hv => (mem_filter.mp hv).2.1), ← cross_eq_crossNat hG]

/-! ## Costs -/

theorem card_group_le {Λ : Layout V} (hinj : Function.Injective Λ.ord) (hb : 0 < Λ.b) (g : ℕ) :
    (Λ.single.filter fun y => Λ.grp y = g).card ≤ Λ.b := by
  have := card_le_card_of_injOn (s := Λ.single.filter fun y => Λ.grp y = g) (t := range Λ.b)
    Λ.pos (fun y _ => mem_range.mpr (Λ.pos_lt hb y)) (by
      intro y hy y' hy' he
      rw [Finset.mem_coe, Finset.mem_filter] at hy hy'
      exact Layout.eq_of_grp_pos hinj (hy.2.trans hy'.2.symm) he)
  simpa using this

theorem card_pairs_le {Λ : Layout V} (hinj : Function.Injective Λ.ord) (hb : 0 < Λ.b)
    (P : V → V → Prop) [DecidableRel P] :
    ((Λ.single ×ˢ Λ.single).filter fun xy => Λ.grp xy.1 = Λ.grp xy.2 ∧ P xy.1 xy.2).card ≤
      Fintype.card V * Λ.b := by
  have hsub : ((Λ.single ×ˢ Λ.single).filter fun xy => Λ.grp xy.1 = Λ.grp xy.2 ∧ P xy.1 xy.2) ⊆
      Λ.single.biUnion fun x => (Λ.single.filter fun y => Λ.grp y = Λ.grp x).image (Prod.mk x) := by
    intro xy hxy
    simp only [mem_filter, mem_product] at hxy
    exact mem_biUnion.mpr ⟨xy.1, hxy.1.1, mem_image.mpr ⟨xy.2,
      mem_filter.mpr ⟨hxy.1.2, hxy.2.1.symm⟩, rfl⟩⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ x ∈ Λ.single, ((Λ.single.filter fun y => Λ.grp y = Λ.grp x).image (Prod.mk x)).card :=
        card_biUnion_le
    _ ≤ ∑ x ∈ Λ.single, Λ.b := sum_le_sum fun x _ => card_image_le.trans (card_group_le hinj hb _)
    _ = Λ.single.card * Λ.b := by rw [sum_const, smul_eq_mul]
    _ ≤ Fintype.card V * Λ.b := Nat.mul_le_mul_right _ (card_le_univ _)

theorem card_cntKeys_le {Λ : Layout V} (hord : ∀ v, Λ.ord v < Fintype.card V) :
    (cntKeys Λ).card ≤ Fintype.card V * (Fintype.card V / Λ.b) := by
  calc (cntKeys Λ).card ≤ ∑ v ∈ Λ.single, ((range (Λ.grp v)).image (Prod.mk v)).card :=
        card_biUnion_le
    _ ≤ ∑ v ∈ Λ.single, Fintype.card V / Λ.b := sum_le_sum fun v _ => by
        rw [card_image_of_injective _ (Prod.mk_right_injective v), card_range]
        exact Nat.div_le_div_right (hord v).le
    _ = Λ.single.card * (Fintype.card V / Λ.b) := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le_univ _)

theorem card_pinPairs_le (p : V → V) :
    (pinPairs p).card ≤ (pinnedLabels p).card * Fintype.card V := by
  calc (pinPairs p).card ≤ (pinnedLabels p ×ˢ univ.image p).card := card_filter_le _ _
    _ = (pinnedLabels p).card * (univ.image p).card := card_product _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_univ _)

theorem searchWork_congr {Λ : Layout V} {s : ℕ} {cnt cnt' : V → ℕ → ℕ}
    (h : ∀ v ∈ Λ.single, ∀ g < Λ.grp v, cnt v g = cnt' v g) :
    searchWork Λ s cnt = searchWork Λ s cnt' := by
  unfold searchWork
  apply sum_congr rfl; intro v hv
  have hr : rowReqs Λ s cnt v = rowReqs Λ s cnt' v := by
    ext q
    simp only [mem_rowReqs]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← h v hv q.1 h1]; exact h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h v hv q.1 h1]; exact h2⟩
  rw [hr, sum_congr rfl fun g hg => h v hv g (mem_range.mp hg)]

/-- The honest cost of one round's queries. -/
theorem routeData_cost {G : WeightedGraph V} (hG : Unweighted G) {p : V → V} {Λ : Layout V}
    {s : ℕ} (hs : 1 ≤ s) (hb : 0 < Λ.b) (hinj : Function.Injective Λ.ord)
    (hord : ∀ v, Λ.ord v < Fintype.card V) (hN : 1 ≤ Fintype.card V)
    (hD : searchDepthB Λ ≤ Nat.clog 2 (2 * Fintype.card V)) :
    (routeDataProg p Λ s).cost G.cut ≤
      3 * ((pinnedLabels p).card * Fintype.card V) + 6 * (Fintype.card V * Λ.b) +
        3 * (Fintype.card V * (Fintype.card V / Λ.b)) +
        (searchDepthB Λ * (3 * Fintype.card V * quartRoot (Fintype.card V) * (bandMax V + 1)) +
          393216 * searchWork Λ s fun v g => pref G Λ v g Λ.b) := by
  have hcnt := (routeData_honest hG (p := p) (s := s) hb).2.2.1
  set cntT := (Comp.tabulate (fun vg : V × ℕ => rectQ {vg.1} (Λ.cell vg.2 0 Λ.b))
    (cntKeys Λ).toList).eval G.cut
  have hcntfun : (fun v g => (cntT (v, g)).getD 0) = fun v g =>
      ((routeDataProg p Λ s).eval G.cut).cnt v g := by
    funext v g
    simp only [cntT, routeDataProg, Comp.eval_bind, Comp.eval_map]
  have hcnt' : ∀ v ∈ Λ.single, ∀ g < Λ.grp v, (cntT (v, g)).getD 0 = pref G Λ v g Λ.b := by
    intro v hv g hg
    rw [← hcnt v hv g hg]
    exact congrFun (congrFun hcntfun v) g
  have hsearch := searchProg_cost (s := s) (cnt := fun v g => (cntT (v, g)).getD 0) hG hs hb
    hcnt' hN hD
  have hwork : searchWork Λ s (fun v g => (cntT (v, g)).getD 0) =
      searchWork Λ s fun v g => pref G Λ v g Λ.b := searchWork_congr hcnt'
  rw [hwork] at hsearch
  simp only [routeDataProg, Comp.cost_bind, Comp.cost_map, Comp.cost_tabulate, rectQ_cost,
    sum_map_toList, sum_const, smul_eq_mul]
  have h1 := card_pinPairs_le p
  have h2 := card_pairs_le hinj hb (fun x y => Λ.ord x < Λ.ord y)
  have h3 := card_cntKeys_le hord
  have h4 := card_pairs_le hinj hb (fun x y => Λ.pos y < Λ.pos x)
  change (pinPairs p).card * 3 + ((grpPairs Λ).card * 3 + ((cntKeys Λ).card * 3 +
    ((searchProg Λ s fun v g => (cntT (v, g)).getD 0).cost G.cut + (midPairs Λ).card * 3))) ≤ _
  unfold grpPairs midPairs at *
  nlinarith

end

end CutQueryComplexity.UnitAllPairsMinCut
