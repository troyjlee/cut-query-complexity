import CutQueryComplexity.GHReduction.SteinerAssemblyFold
import CutQueryComplexity.GHReduction.ShoreContraction
import CutQueryComplexity.AllPairs.Representation
import CutQueryComplexity.AllPairs.Padding
import CutQueryComplexity.AllPairsAudit.Endpoint

/-! # An offline terminal tree (plan milestone 1)

For an explicit weighted graph `H` on `W` and an injection `i : U → W` of a nonempty finite
terminal type, `exists_terminalTree` gives a `SteinerCutTree W U` with `T.terminal = i` and
`IsSteinerCutTree H T`. The proof is the Gomory–Hu recursion by strong induction on `|U|`,
generalizing `W`, `H` and `i`: choose two terminals `x, y` and an `i x`–`i y` minimum shore `S`
(`AllPairs.offlineST`); the left child contracts `Sᶜ` (`shoreMap S`, collapsed vertex represented
by `i y`), the right child contracts `S` (`shoreMap Sᶜ`, represented by `i x`); both terminal
counts drop. The collapsed fibres are root protected (`RootProtected.of_minCut`), so both
recursive trees lift (`SteinerCutTree.lift_correct`); their attachments are constant on the
collapsed side, which is what `joinSteinerTrees_correct` needs. The join is relabelled back to `U`
with `Equiv.sumCompl`.

`terminalTree H i` selects such a tree by classical choice on the explicit graph: a zero-query
decoder. `terminalTree_transfer` (the plan's checked transfer proof) turns a terminal tree of the
explicit block star of the padded graph into a Gomory–Hu tree of the original graph.
-/

set_option autoImplicit false

namespace CutQueryComplexity.UnitAllPairsMinCut

open WeightedGraph Finset GHReduction AllPairs AllPairsAudit
open scoped Classical
noncomputable section

/-- One terminal: relabel the library's one-node tree. -/
theorem exists_terminalTree_one {W U : Type} [Fintype W] [DecidableEq W] [Fintype U]
    [DecidableEq U] (H : WeightedGraph W) (i : U → W) (hU : Fintype.card U = 1) :
    ∃ T : SteinerCutTree W U, T.terminal = i ∧ IsSteinerCutTree H T := by
  obtain ⟨u₀⟩ : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  have hsub : Subsingleton U := Fintype.card_le_one_iff_subsingleton.mp hU.le
  let e : Fin 1 ≃ U := Fintype.equivOfCardEq (by simp [hU])
  refine ⟨relabelSteinerTree (singletonSteinerOutput (i u₀)).value e, ?_,
    relabelSteinerTree_correct H _ e (singletonSteinerOutput_correct H (i u₀))⟩
  funext u
  simp only [relabelSteinerTree, singletonSteinerOutput, Function.comp_apply]
  rw [Subsingleton.elim u u₀]

/-- The representative of a contracted shore vertex: retained vertices are themselves, the
collapsed vertex is `r`. -/
def shoreRep {W : Type} [Fintype W] [DecidableEq W] (S : Finset W) (r : W) :
    ShoreVertex S → W
  | some v => v.1
  | none => r

theorem shoreMap_shoreRep {W : Type} [Fintype W] [DecidableEq W] {S : Finset W} {r : W}
    (hr : r ∉ S) (w : ShoreVertex S) : shoreMap S (shoreRep S r w) = w := by
  cases w with
  | none => simp [shoreRep, shoreMap, hr]
  | some v => simp [shoreRep, shoreMap, v.2]

theorem fiber_shoreMap_none {W : Type} [Fintype W] [DecidableEq W] (S : Finset W) :
    fiber (shoreMap S) none = Sᶜ := by
  ext v
  by_cases hv : v ∈ S <;> simp [mem_fiber, shoreMap, hv]

theorem fiber_shoreMap_some {W : Type} [Fintype W] [DecidableEq W] (S : Finset W)
    (v : {v : W // v ∈ S}) : fiber (shoreMap S) (some v) = {v.1} := by
  ext x
  by_cases hx : x ∈ S
  · simp only [mem_fiber, shoreMap, hx, ↓reduceDIte, Option.some.injEq, mem_singleton]
    constructor
    · intro h; rw [← h]
    · intro h; subst h; rfl
  · simp only [mem_fiber, shoreMap, hx, ↓reduceDIte, reduceCtorEq, false_iff, mem_singleton]
    intro h; subst h; exact hx v.2

/-- Every fibre of a shore contraction is root protected at its representative, when the
collapsed side is a minimum shore around the collapsed representative. -/
theorem shore_rootProtected {W : Type} [Fintype W] [DecidableEq W] (H : WeightedGraph W)
    {S : Finset W} {r c : W} (hS : IsSTMinCut H r c Sᶜ) (w : ShoreVertex S) :
    Certificate.GomoryHu.RootProtected H (fiber (shoreMap S) w) (shoreRep S r w) := by
  cases w with
  | none =>
    rw [fiber_shoreMap_none]
    exact Certificate.GomoryHu.RootProtected.of_minCut hS
  | some v =>
    rw [fiber_shoreMap_some]
    exact Certificate.GomoryHu.rootProtected_singleton H v.1

theorem shoreMap_of_not_mem {W : Type} [Fintype W] [DecidableEq W] {S : Finset W} {v : W}
    (hv : v ∉ S) : shoreMap S v = none := by simp [shoreMap, hv]

theorem shoreRep_shoreMap {W : Type} [Fintype W] [DecidableEq W] {S : Finset W} (r : W)
    {v : W} (hv : v ∈ S) : shoreRep S r (shoreMap S v) = v := by simp [shoreMap, hv, shoreRep]

theorem shoreMap_injOn {W : Type} [Fintype W] [DecidableEq W] {S : Finset W} {u v : W}
    (hu : u ∈ S) (hv : v ∈ S) (h : shoreMap S u = shoreMap S v) : u = v := by
  have := congrArg (shoreRep S u) h
  rwa [shoreRep_shoreMap u hu, shoreRep_shoreMap u hv] at this

/-- **Offline terminal tree.** Every explicit weighted graph has a Steiner cut tree on any
nonempty injected terminal set. -/
theorem exists_terminalTree : ∀ (k : ℕ) {W U : Type} [Fintype W] [DecidableEq W] [Fintype U]
    [DecidableEq U] (H : WeightedGraph W) (i : U → W), Function.Injective i →
    Fintype.card U = k → 0 < k →
    ∃ T : SteinerCutTree W U, T.terminal = i ∧ IsSteinerCutTree H T := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro W U _ _ _ _ H i hi hk hk0
  by_cases h1 : k = 1
  · exact exists_terminalTree_one H i (hk.trans h1)
  obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card U by omega)
  have hixy : i x ≠ i y := hi.ne hxy
  set S := offlineST H (i x) (i y) with hSdef
  have hS : IsSTMinCut H (i x) (i y) S := offlineST_correct H hixy
  have hxS : i x ∈ S := hS.1
  have hyS : i y ∉ S := hS.2.1
  -- Left child: contract `Sᶜ`, terminals in `S`.
  let iL : {u : U // i u ∈ S} → ShoreVertex S := fun u => shoreMap S (i u.1)
  have hiL : Function.Injective iL := by
    intro u v h
    exact Subtype.ext (hi (shoreMap_injOn u.2 v.2 h))
  have hkL : Fintype.card {u : U // i u ∈ S} < k := by
    rw [← hk]; exact Fintype.card_subtype_lt (p := fun u => i u ∈ S) (x := y) hyS
  have hkL0 : 0 < Fintype.card {u : U // i u ∈ S} :=
    Fintype.card_pos_iff.mpr ⟨⟨x, hxS⟩⟩
  obtain ⟨TL, hTLt, hTL⟩ := ih _ hkL (H.contract (shoreMap S)) iL hiL rfl hkL0
  have hrL : ∀ w, shoreMap S (shoreRep S (i y) w) = w := shoreMap_shoreRep hyS
  let L := TL.lift (shoreMap S) (shoreRep S (i y)) hrL
  have hL : IsSteinerCutTree H L :=
    SteinerCutTree.lift_correct H TL _ _ hrL
      (shore_rootProtected H (stMinCut_compl H hS)) hTL
  have hLterm : ∀ u, L.terminal u = i u.1 := by
    intro u
    change shoreRep S (i y) (TL.terminal u) = i u.1
    rw [hTLt]
    exact shoreRep_shoreMap (i y) u.2
  -- Right child: contract `S`, terminals outside `S`.
  let iR : {u : U // ¬ i u ∈ S} → ShoreVertex Sᶜ := fun u => shoreMap Sᶜ (i u.1)
  have hiR : Function.Injective iR := by
    intro u v h
    exact Subtype.ext (hi (shoreMap_injOn (mem_compl.mpr u.2) (mem_compl.mpr v.2) h))
  have hkR : Fintype.card {u : U // ¬ i u ∈ S} < k := by
    rw [← hk]
    exact Fintype.card_subtype_lt (p := fun u => ¬ i u ∈ S) (x := x) (not_not.mpr hxS)
  have hkR0 : 0 < Fintype.card {u : U // ¬ i u ∈ S} :=
    Fintype.card_pos_iff.mpr ⟨⟨y, hyS⟩⟩
  obtain ⟨TR, hTRt, hTR⟩ := ih _ hkR (H.contract (shoreMap Sᶜ)) iR hiR rfl hkR0
  have hxSc : i x ∉ Sᶜ := by simpa using hxS
  have hrR : ∀ w, shoreMap Sᶜ (shoreRep Sᶜ (i x) w) = w := shoreMap_shoreRep hxSc
  let R := TR.lift (shoreMap Sᶜ) (shoreRep Sᶜ (i x)) hrR
  have hSS : IsSTMinCut H (i x) (i y) Sᶜᶜ := by rw [compl_compl]; exact hS
  have hR : IsSteinerCutTree H R :=
    SteinerCutTree.lift_correct H TR _ _ hrR (shore_rootProtected H hSS) hTR
  have hRterm : ∀ u, R.terminal u = i u.1 := by
    intro u
    change shoreRep Sᶜ (i x) (TR.terminal u) = i u.1
    rw [hTRt]
    exact shoreRep_shoreMap (i x) (mem_compl.mpr u.2)
  -- Join and relabel.
  have hLin : ∀ u, L.terminal u ∈ S := fun u => by rw [hLterm]; exact u.2
  have hRout : ∀ u, R.terminal u ∉ S := fun u => by rw [hRterm]; exact u.2
  have hjoin : IsSTMinCut H (L.terminal ⟨x, hxS⟩) (R.terminal ⟨y, hyS⟩) S := by
    rw [hLterm, hRterm]; exact hS
  have hLout : ∀ z, z ∉ S → L.attach z = L.attach (R.terminal ⟨y, hyS⟩) := by
    intro z hz
    change TL.attach (shoreMap S z) = TL.attach (shoreMap S (R.terminal ⟨y, hyS⟩))
    rw [hRterm, shoreMap_of_not_mem hz, shoreMap_of_not_mem hyS]
  have hRin : ∀ z ∈ S, R.attach z = R.attach (L.terminal ⟨x, hxS⟩) := by
    intro z hz
    change TR.attach (shoreMap Sᶜ z) = TR.attach (shoreMap Sᶜ (L.terminal ⟨x, hxS⟩))
    rw [hLterm, shoreMap_of_not_mem (by simpa using hz), shoreMap_of_not_mem hxSc]
  have hJ := joinSteinerTrees_correct H S L R hL hR ⟨x, hxS⟩ ⟨y, hyS⟩ hjoin hLin hRout
    hLout hRin (H.cut S) rfl
  let e : {u : U // i u ∈ S} ⊕ {u : U // ¬ i u ∈ S} ≃ U := Equiv.sumCompl _
  refine ⟨relabelSteinerTree _ e, ?_, relabelSteinerTree_correct H _ e hJ⟩
  funext u
  change (joinedTerminal L R) (e.symm u) = i u
  by_cases hu : i u ∈ S
  · rw [show e.symm u = Sum.inl ⟨u, hu⟩ from Equiv.sumCompl_symm_apply_of_pos (p := fun u => i u ∈ S) hu]
    simp [joinedTerminal, hLterm]
  · rw [show e.symm u = Sum.inr ⟨u, hu⟩ from Equiv.sumCompl_symm_apply_of_neg (p := fun u => i u ∈ S) hu]
    simp [joinedTerminal, hRterm]

/-- The offline decoder: a terminal tree of the explicit graph, by classical choice. -/
def terminalTree {W U : Type} [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
    (H : WeightedGraph W) (i : U → W) : Option (SteinerCutTree W U) :=
  if h : ∃ T : SteinerCutTree W U, T.terminal = i ∧ IsSteinerCutTree H T then
    some (Classical.choose h) else none

theorem terminalTree_spec {W U : Type} [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
    [Nonempty U] (H : WeightedGraph W) {i : U → W} (hi : Function.Injective i) :
    ∃ T, terminalTree H i = some T ∧ T.terminal = i ∧ IsSteinerCutTree H T := by
  have h : ∃ T : SteinerCutTree W U, T.terminal = i ∧ IsSteinerCutTree H T :=
    exists_terminalTree _ H i hi rfl Fintype.card_pos
  exact ⟨_, by simp only [terminalTree, dite_eq_left h], Classical.choose_spec h⟩

/-- **Transfer** (the plan's checked proof): a terminal tree of the explicit block star of the
padded graph, with the original vertices as terminals, is a Gomory–Hu tree of the original
graph. Ties and zero-weight edges are allowed. -/
theorem terminalTree_transfer {V : Type} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (hG : Unweighted G)
    (p : Padded V → Padded V) (hp : PreservesFriendly (paddedGraph G) p)
    (T : SteinerCutTree (Padded V ⊕ Padded V) V)
    (hi : ∀ u, T.terminal u = Sum.inl (Sum.inl u))
    (hT : IsSteinerCutTree (star (paddedGraph G) p) T) :
    IsGomoryHuTree G T.tree := by
  intro u hu
  let v := T.tree.topology.parent u
  have huv : u ≠ v := by
    intro h
    have hd := T.tree.topology.depth_parent u hu
    change u = T.tree.topology.parent u at h
    rw [← h] at hd
    omega
  obtain ⟨hm, hw⟩ := hT u hu
  rw [hi u, hi (T.tree.topology.parent u)] at hm
  have hpad : (Sum.inl u : Padded V) ≠ Sum.inl v := fun h => huv (Sum.inl.inj h)
  obtain ⟨h1, e1⟩ := star_minimum_extract (padded_unweighted hG) (padded_min_degree G)
    p hp hpad hm
  obtain ⟨h2, e2⟩ := padded_minimum_extract G h1
  have htrace (S : Finset V) :
      originalShore (originalShore (pull T.attach S)) = S := by
    ext x
    simp only [mem_originalShore, mem_pull, ← hi, T.attach_terminal]
  rw [htrace] at h2 e2
  exact ⟨h2, hw.trans (e1.trans e2)⟩

end

end CutQueryComplexity.UnitAllPairsMinCut
