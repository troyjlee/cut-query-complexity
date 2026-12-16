import CutQueryComplexity.UnitAllPairsMinCut.TerminalTree
import CutQueryComplexity.GHReduction.CutUncrossing

/-! # A Gomory–Hu tree from an exact table of shores and values ([LS] last page)

Milestone M5 of `docs/RANDOMIZED_GOMORY_HU_PLAN.md`, step 6. The single-pair calls of the group
lemma return minimum shores of the input itself, never of a contracted graph, so the offline
terminal tree of `UnitAllPairsMinCut.exists_terminalTree` (which needs minimum cuts of contracted
explicit graphs) does not apply. Instead the Gomory–Hu recursion is run on the table.

`TableExact H i tab val`: for all distinct terminals `x, y`, the shore `tab x y` is a minimum
`i x`–`i y` shore of `H` with value `val x y`.

`exists_tableTree`: for every table there is one Steiner cut tree, with terminals `i`, that is a
Steiner cut tree of **every** graph for which the table is exact. The proof is the recursion of
`exists_terminalTree`: split along `S = tab x y`; the child that keeps `S` (collapsing `Sᶜ` to the
vertex of `i y`) gets the child table `childShore S (i y) (tab u v)`, which uncrosses each shore
with `S` (`uncross`): `X ∩ S` if `i y ∉ X`, otherwise the complement of `Xᶜ ∩ S` in the contracted
graph. Submodularity and the minimality of `S` keep the value, so the child table is exact on the
contracted graph (`childShore_exact`); the other child is symmetric. If an entry does not separate
its endpoints the table is exact for no graph, and any tree serves (the library's
`exists_terminalTree` on the zero graph supplies one). The tree is built from the
table alone, so it serves every graph at once.

`tableTree tab` chooses such a tree on `V` with all vertices as terminals; on every graph for
which the answer table `tab` is good (`AllPairs.allPairsGood`) it is a Gomory–Hu tree
(`tableTree_spec`). No queries are made. This is [LS]'s bag splitting with rounding of earlier
branches, organized as the Gomory–Hu recursion.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CutQueryComplexity.AllPairsSaving

open WeightedGraph Finset GHReduction AllPairs AllPairsAudit UnitAllPairsMinCut
open scoped Classical
noncomputable section

/-- The table is exact on the injected terminals: each entry is a minimum shore with its value. -/
def TableExact {W U : Type} [Fintype W] [DecidableEq W] (H : WeightedGraph W) (i : U → W)
    (tab : U → U → Finset W) (val : U → U → ℝ) : Prop :=
  ∀ x y, x ≠ y → IsSTMinCut H (i x) (i y) (tab x y) ∧ H.cut (tab x y) = val x y

section Uncross

variable {W : Type} [Fintype W] [DecidableEq W]

/-- **Uncrossing with a minimum cut.** If `S` is a minimum `a`–`b` shore, `X` a minimum `u`–`v`
shore with `u, v ∈ S` and `b ∉ X`, then `X ∩ S` is a minimum `u`–`v` shore of the same value. -/
theorem uncross (H : WeightedGraph W) {a b u v : W} {S X : Finset W}
    (hS : IsSTMinCut H a b S) (hX : IsSTMinCut H u v X) (hu : u ∈ S) (hb : b ∉ X) :
    IsSTMinCut H u v (X ∩ S) ∧ H.cut (X ∩ S) = H.cut X := by
  have hsub := H.cut_submodular X S
  have hunion := hS.2.2 (X ∪ S) (mem_union_right _ hS.1)
    (by simp [hb, hS.2.1])
  have hle : H.cut (X ∩ S) ≤ H.cut X := by linarith
  have hu' : u ∈ X ∩ S := mem_inter.mpr ⟨hX.1, hu⟩
  have hv' : v ∉ X ∩ S := fun h => hX.2.1 (mem_inter.mp h).1
  have hge := hX.2.2 _ hu' hv'
  exact ⟨⟨hu', hv', fun T huT hvT => hle.trans (hX.2.2 T huT hvT)⟩, le_antisymm hle hge⟩

/-- The child shore of `X` after splitting along `S` and collapsing `Sᶜ`, whose representative
`r` lies outside `S`. -/
def childShore (S : Finset W) (r : W) (X : Finset W) : Finset (ShoreVertex S) :=
  if r ∉ X then shorePush S (X ∩ S) else (shorePush S (Xᶜ ∩ S))ᶜ

/-- **The child shore is exact on the contracted graph.** -/
theorem childShore_exact (H : WeightedGraph W) {a r u v : W} {S X : Finset W}
    (hS : IsSTMinCut H a r S) (hX : IsSTMinCut H u v X) (hu : u ∈ S) (hv : v ∈ S) :
    IsSTMinCut (H.contract (shoreMap S)) (shoreMap S u) (shoreMap S v) (childShore S r X) ∧
      (H.contract (shoreMap S)).cut (childShore S r X) = H.cut X := by
  by_cases hr : r ∈ X
  · have hXc := stMinCut_compl H hX
    have hr' : r ∉ Xᶜ := by simpa using hr
    obtain ⟨hm, hc⟩ := uncross H hS hXc hv hr'
    have hpush := minCut_shorePush H hm inter_subset_right
    have hval : (H.contract (shoreMap S)).cut (shorePush S (Xᶜ ∩ S)) = H.cut X := by
      rw [cut_contract, pull_shorePush inter_subset_right, hc, cut_compl]
    simp only [childShore, hr, not_true_eq_false, ite_false]
    exact ⟨stMinCut_compl _ hpush, by rw [cut_compl, hval]⟩
  · obtain ⟨hm, hc⟩ := uncross H hS hX hu hr
    simp only [childShore, hr, not_false_eq_true, ite_true]
    refine ⟨minCut_shorePush H hm inter_subset_right, ?_⟩
    rw [cut_contract, pull_shorePush inter_subset_right, hc]

end Uncross

/-- **The table tree.** For every table there is a Steiner cut tree with terminals `i` that is a
Steiner cut tree of every graph for which the table is exact. -/
theorem exists_tableTree : ∀ (k : ℕ) {W U : Type} [Fintype W] [DecidableEq W] [Fintype U]
    [DecidableEq U] (i : U → W), Function.Injective i → Fintype.card U = k → 0 < k →
    ∀ (tab : U → U → Finset W) (val : U → U → ℝ),
      ∃ T : SteinerCutTree W U, T.terminal = i ∧
        ∀ H : WeightedGraph W, TableExact H i tab val → IsSteinerCutTree H T := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro W U _ _ _ _ i hi hk hk0 tab val
  by_cases h1 : k = 1
  · -- One terminal: the library's one-node tree, relabelled; it serves every graph.
    have hU : Fintype.card U = 1 := hk.trans h1
    obtain ⟨u₀⟩ : Nonempty U := Fintype.card_pos_iff.mp (by omega)
    have hsub : Subsingleton U := Fintype.card_le_one_iff_subsingleton.mp hU.le
    let e : Fin 1 ≃ U := Fintype.equivOfCardEq (by simp [hU])
    refine ⟨relabelSteinerTree (singletonSteinerOutput (i u₀)).value e, ?_, fun H _ =>
      relabelSteinerTree_correct H _ e (singletonSteinerOutput_correct H (i u₀))⟩
    funext u
    simp only [relabelSteinerTree, singletonSteinerOutput, Function.comp_apply]
    rw [Subsingleton.elim u u₀]
  obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card U by omega)
  set S := tab x y with hSdef
  -- Left child: contract `Sᶜ` (represented by `i y`), terminals in `S`.
  let iL : {u : U // i u ∈ S} → ShoreVertex S := fun u => shoreMap S (i u.1)
  have hiL : Function.Injective iL := by
    intro u v h
    exact Subtype.ext (hi (shoreMap_injOn u.2 v.2 h))
  -- Right child: contract `S` (represented by `i x`), terminals outside `S`.
  let iR : {u : U // ¬ i u ∈ S} → ShoreVertex Sᶜ := fun u => shoreMap Sᶜ (i u.1)
  have hiR : Function.Injective iR := by
    intro u v h
    exact Subtype.ext (hi (shoreMap_injOn (mem_compl.mpr u.2) (mem_compl.mpr v.2) h))
  by_cases hsplit : i x ∈ S ∧ i y ∉ S
  swap
  · -- The table entry does not separate: the table is exact for no graph.
    obtain ⟨T, hT, -⟩ := exists_terminalTree k (0 : WeightedGraph W) i hi hk hk0
    exact ⟨T, hT, fun H hH => absurd ⟨(hH x y hxy).1.1, (hH x y hxy).1.2.1⟩ hsplit⟩
  obtain ⟨hxS, hyS⟩ := hsplit
  have hkL : Fintype.card {u : U // i u ∈ S} < k := by
    rw [← hk]; exact Fintype.card_subtype_lt (p := fun u => i u ∈ S) (x := y) hyS
  have hkL0 : 0 < Fintype.card {u : U // i u ∈ S} :=
    Fintype.card_pos_iff.mpr ⟨⟨x, hxS⟩⟩
  have hkR : Fintype.card {u : U // ¬ i u ∈ S} < k := by
    rw [← hk]
    exact Fintype.card_subtype_lt (p := fun u => ¬ i u ∈ S) (x := x) (not_not.mpr hxS)
  have hkR0 : 0 < Fintype.card {u : U // ¬ i u ∈ S} :=
    Fintype.card_pos_iff.mpr ⟨⟨y, hyS⟩⟩
  obtain ⟨TL, hTLt, hTL⟩ := ih _ hkL iL hiL rfl hkL0
    (fun u v => childShore S (i y) (tab u.1 v.1)) (fun u v => val u.1 v.1)
  obtain ⟨TR, hTRt, hTR⟩ := ih _ hkR iR hiR rfl hkR0
    (fun u v => childShore Sᶜ (i x) (tab u.1 v.1)) (fun u v => val u.1 v.1)
  have hrL : ∀ w, shoreMap S (shoreRep S (i y) w) = w := shoreMap_shoreRep hyS
  let L := TL.lift (shoreMap S) (shoreRep S (i y)) hrL
  have hxSc : i x ∉ Sᶜ := by simpa using hxS
  have hrR : ∀ w, shoreMap Sᶜ (shoreRep Sᶜ (i x) w) = w := shoreMap_shoreRep hxSc
  let R := TR.lift (shoreMap Sᶜ) (shoreRep Sᶜ (i x)) hrR
  have hLterm : ∀ u, L.terminal u = i u.1 := by
    intro u
    change shoreRep S (i y) (TL.terminal u) = i u.1
    rw [hTLt]
    exact shoreRep_shoreMap (i y) u.2
  have hRterm : ∀ u, R.terminal u = i u.1 := by
    intro u
    change shoreRep Sᶜ (i x) (TR.terminal u) = i u.1
    rw [hTRt]
    exact shoreRep_shoreMap (i x) (mem_compl.mpr u.2)
  have hLin : ∀ u, L.terminal u ∈ S := fun u => by rw [hLterm]; exact u.2
  have hRout : ∀ u, R.terminal u ∉ S := fun u => by rw [hRterm]; exact u.2
  have hLout : ∀ z, z ∉ S → L.attach z = L.attach (R.terminal ⟨y, hyS⟩) := by
    intro z hz
    change TL.attach (shoreMap S z) = TL.attach (shoreMap S (R.terminal ⟨y, hyS⟩))
    rw [hRterm, shoreMap_of_not_mem hz, shoreMap_of_not_mem hyS]
  have hRin : ∀ z ∈ S, R.attach z = R.attach (L.terminal ⟨x, hxS⟩) := by
    intro z hz
    change TR.attach (shoreMap Sᶜ z) = TR.attach (shoreMap Sᶜ (L.terminal ⟨x, hxS⟩))
    rw [hLterm, shoreMap_of_not_mem (by simpa using hz), shoreMap_of_not_mem hxSc]
  let J := joinSteinerTrees S L R (L.attach (R.terminal ⟨y, hyS⟩))
    (R.attach (L.terminal ⟨x, hxS⟩)) (val x y) hLin hRout
  let e : {u : U // i u ∈ S} ⊕ {u : U // ¬ i u ∈ S} ≃ U := Equiv.sumCompl _
  refine ⟨relabelSteinerTree J e, ?_, fun H hH => ?_⟩
  · funext u
    change (joinedTerminal L R) (e.symm u) = i u
    by_cases hu : i u ∈ S
    · rw [show e.symm u = Sum.inl ⟨u, hu⟩ from
        Equiv.sumCompl_symm_apply_of_pos (p := fun u => i u ∈ S) hu]
      simp [joinedTerminal, hLterm]
    · rw [show e.symm u = Sum.inr ⟨u, hu⟩ from
        Equiv.sumCompl_symm_apply_of_neg (p := fun u => i u ∈ S) hu]
      simp [joinedTerminal, hRterm]
  · obtain ⟨hS, hSval⟩ := hH x y hxy
    -- The child tables are exact on the contracted graphs.
    have hexL : TableExact (H.contract (shoreMap S)) iL
        (fun u v => childShore S (i y) (tab u.1 v.1)) (fun u v => val u.1 v.1) := by
      intro u v huv
      have huv' : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
      obtain ⟨hX, hXv⟩ := hH u.1 v.1 huv'
      obtain ⟨hm, hc⟩ := childShore_exact H hS hX u.2 v.2
      exact ⟨hm, hc.trans hXv⟩
    have hScS : IsSTMinCut H (i y) (i x) Sᶜ := stMinCut_compl H hS
    have hexR : TableExact (H.contract (shoreMap Sᶜ)) iR
        (fun u v => childShore Sᶜ (i x) (tab u.1 v.1)) (fun u v => val u.1 v.1) := by
      intro u v huv
      have huv' : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
      obtain ⟨hX, hXv⟩ := hH u.1 v.1 huv'
      obtain ⟨hm, hc⟩ := childShore_exact H hScS hX (mem_compl.mpr u.2) (mem_compl.mpr v.2)
      exact ⟨hm, hc.trans hXv⟩
    have hL : IsSteinerCutTree H L :=
      SteinerCutTree.lift_correct H TL _ _ hrL
        (shore_rootProtected H hScS) (hTL _ hexL)
    have hSS : IsSTMinCut H (i x) (i y) Sᶜᶜ := by rw [compl_compl]; exact hS
    have hR : IsSteinerCutTree H R :=
      SteinerCutTree.lift_correct H TR _ _ hrR (shore_rootProtected H hSS) (hTR _ hexR)
    have hjoin : IsSTMinCut H (L.terminal ⟨x, hxS⟩) (R.terminal ⟨y, hyS⟩) S := by
      rw [hLterm, hRterm]; exact hS
    exact relabelSteinerTree_correct H _ e
      (joinSteinerTrees_correct H S L R hL hR ⟨x, hxS⟩ ⟨y, hyS⟩ hjoin hLin hRout
        hLout hRin (val x y) hSval.symm)

/-- **The offline tree of an answer table**, by classical choice over trees serving every graph
for which the table is exact: a zero-query decoder. -/
def tableTree {V : Type} [Fintype V] [DecidableEq V] (tab : Answers V) : Option (CutTree V) :=
  if h : ∃ T : SteinerCutTree V V, T.terminal = id ∧ ∀ H : WeightedGraph V,
      TableExact H id (fun x y => (tab x y).shore) (fun x y => (tab x y).value) →
        IsSteinerCutTree H T then
    some (Classical.choose h).tree else none

/-- **The table tree is a Gomory–Hu tree** of every graph for which the table is good. -/
theorem tableTree_spec {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : WeightedGraph V) (tab : Answers V) (hgood : allPairsGood G tab) :
    ∃ T, tableTree tab = some T ∧ IsGomoryHuTree G T := by
  have h : ∃ T : SteinerCutTree V V, T.terminal = id ∧ ∀ H : WeightedGraph V,
      TableExact H id (fun x y => (tab x y).shore) (fun x y => (tab x y).value) →
        IsSteinerCutTree H T :=
    exists_tableTree _ id Function.injective_id rfl Fintype.card_pos _ _
  refine ⟨(Classical.choose h).tree, by simp only [tableTree, dite_eq_left h], ?_⟩
  obtain ⟨hterm, hall⟩ := Classical.choose_spec h
  set T := Classical.choose h
  have hT := hall G (fun x y hxy => ⟨(hgood x y hxy).1, (hgood x y hxy).2.symm⟩)
  have hattach : ∀ v, T.attach v = v := fun v => by
    have := T.attach_terminal v
    rwa [hterm] at this
  have hpull : ∀ X : Finset V, pull T.attach X = X := fun X => by
    ext v; simp [mem_pull, hattach]
  intro u hu
  obtain ⟨hm, hw⟩ := hT u hu
  rw [hpull, hterm] at hm
  rw [hpull] at hw
  exact ⟨hm, hw⟩

end

end CutQueryComplexity.AllPairsSaving
