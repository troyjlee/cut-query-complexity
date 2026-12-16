import CutQueryComplexity.AllPairsSaving.Assembly
import CutQueryComplexity.Search.Comp

/-! # At most `h − 1` single-pair calls for grouped terminals ([LS] Lemma 5)

Milestone M5 of `docs/RANDOMIZED_GOMORY_HU_PLAN.md`, step 5. An upper table `up` gives, for every
ordered pair, a separating shore of cost at most its value (`UpperOK`); the pair is *exact* if the
shore is a minimum shore with that value (`Exact`). The terminals are the union of a family of
groups. The group invariant (`GroupInv`) says that for every terminal pair that is not exact, every
minimum shore respects every group.

`groupSolve solve up fuel groups` is the recursion of [LS] Lemma 5, as a `Comp` that calls the
single-pair solver `solve a b` (a computation returning a shore) and asks the value of the returned
shore with one more query (`callValue`):

* if no two groups remain (`pickCross` finds no pair in different groups), every terminal pair is
  exact and the upper table is returned;
* otherwise take a pair `a ∈ g_a`, `b ∈ g_b` of different groups with the largest upper value, and
  find a shore `S` with its value `q`;
* if `up(a, b) ≤ q`, the pair is exact: merge `g_a` and `g_b`. A pair that is not exact has value
  below its upper value, hence below `q = λ(a, b)`, so none of its minimum shores separates `a, b`;
* otherwise `S` is a minimum shore of a pair that is not exact, so it respects every group: recurse
  on the groups inside `S` and those outside, and answer the pairs across `S` by
  `min(λ(x, a), q, λ(b, y))` with the witness `X ∩ S`, `S` or `(Y ∩ Sᶜ)ᶜ` (`crossAnswer`).

`groupSolve_cost`: on every oracle, at most `(h − 1)(Q + 1)` queries for `h` groups when every call
costs at most `Q` (a merge lowers the group count by one; a split divides it between the sides).
`groupSolve_correct`: if the solver returns a minimum shore on every pair, the upper table is
valid and the invariant holds, the output is an exact answer for every terminal pair.
`ofTree` embeds a `DTree` as a `Comp` with the same output and cost.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CutQueryComplexity.AllPairsSaving

open WeightedGraph Finset AllPairs Search GHReduction
open scoped Classical
noncomputable section

/-! ## Trees as computations -/

section OfTree

variable {I A O : Type}

/-- A budgeted tree as an unbudgeted computation. -/
def ofTree : {q : ℕ} → DTree I A O q → Comp I A O
  | 0, o => Comp.pure o
  | _ + 1, Sum.inl o => Comp.pure o
  | _ + 1, Sum.inr (i, next) => Comp.query i fun a => ofTree (next a)

theorem ofTree_run (o : I → A) : ∀ {q : ℕ} (T : DTree I A O q),
    Comp.run o (ofTree T) = DTree.run o T
  | 0, _ => rfl
  | _ + 1, Sum.inl _ => rfl
  | _ + 1, Sum.inr (i, next) => by
      simp only [ofTree, Comp.run, DTree.run, ofTree_run o (next (o i))]

theorem ofTree_eval (o : I → A) {q : ℕ} (T : DTree I A O q) :
    (ofTree T).eval o = T.eval o := by
  simp only [Comp.eval, DTree.eval, ofTree_run]

theorem ofTree_cost (o : I → A) {q : ℕ} (T : DTree I A O q) : (ofTree T).cost o ≤ q := by
  have h : (ofTree T).cost o = T.cost o := by simp only [Comp.cost, DTree.cost, ofTree_run]
  rw [h]
  exact DTree.cost_le T o

end OfTree

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Upper tables -/

/-- The entry for `x, y` separates them with cost at most its value. -/
def UpperOK (G : WeightedGraph V) (up : Answers V) : Prop :=
  ∀ x y, x ≠ y → x ∈ (up x y).shore ∧ y ∉ (up x y).shore ∧ G.cut (up x y).shore ≤ (up x y).value

/-- The entry for `x, y` is a minimum shore with its value. -/
def Exact (G : WeightedGraph V) (up : Answers V) (x y : V) : Prop :=
  IsSTMinCut G x y (up x y).shore ∧ (up x y).value = G.cut (up x y).shore

/-- The terminals: the union of the groups. -/
def terminals (groups : Finset (Finset V)) : Finset V := groups.biUnion id

theorem mem_terminals {groups : Finset (Finset V)} {x : V} :
    x ∈ terminals groups ↔ ∃ g ∈ groups, x ∈ g := by
  simp [terminals]

/-- A shore respects a group if the group lies on one side. -/
def RespectsGroup (C g : Finset V) : Prop := g ⊆ C ∨ Disjoint g C

/-- **The group invariant**: every minimum shore of an inexact terminal pair respects every
group. -/
def GroupInv (G : WeightedGraph V) (up : Answers V) (groups : Finset (Finset V)) : Prop :=
  ∀ x ∈ terminals groups, ∀ y ∈ terminals groups, x ≠ y → ¬ Exact G up x y →
    ∀ C, IsSTMinCut G x y C → ∀ g ∈ groups, RespectsGroup C g

/-- An upper entry whose value is at most the cost of some **minimum** separating shore is exact. -/
theorem exact_of_value_le {G : WeightedGraph V} {up : Answers V} (hup : UpperOK G up)
    {x y : V} (hxy : x ≠ y) {C : Finset V} (hC : IsSTMinCut G x y C)
    (hle : (up x y).value ≤ G.cut C) : Exact G up x y := by
  obtain ⟨hx, hy, hc⟩ := hup x y hxy
  have hmin : IsSTMinCut G x y (up x y).shore :=
    ⟨hx, hy, fun T hxT hyT => (hc.trans hle).trans (hC.2.2 T hxT hyT)⟩
  exact ⟨hmin, le_antisymm (hle.trans (hC.2.2 _ hx hy)) hc⟩

/-- An exact entry has value at most every separating cost. -/
theorem Exact.value_le {G : WeightedGraph V} {up : Answers V} {x y : V} (h : Exact G up x y)
    {T : Finset V} (hxT : x ∈ T) (hyT : y ∉ T) : (up x y).value ≤ G.cut T := by
  rw [h.2]; exact h.1.2.2 T hxT hyT

/-- Inside one group every terminal pair is exact. -/
theorem exact_of_same_group {G : WeightedGraph V} {up : Answers V}
    {groups : Finset (Finset V)} (hinv : GroupInv G up groups) {x y : V}
    (hx : x ∈ terminals groups) (hy : y ∈ terminals groups) (hxy : x ≠ y) {g : Finset V}
    (hg : g ∈ groups) (hxg : x ∈ g) (hyg : y ∈ g) : Exact G up x y := by
  by_contra hne
  obtain ⟨C, hC⟩ := AllPairsAudit.exists_st_minimum G hxy
  rcases hinv x hx y hy hxy hne C hC g hg with h | h
  · exact hC.2.1 (h hyg)
  · exact disjoint_left.mp h hxg hC.1

/-! ## The recursion -/

/-- Distinct vertices in two different groups, with their groups. -/
def crossQuads (groups : Finset (Finset V)) : Finset (Finset V × Finset V × V × V) :=
  (groups ×ˢ (groups ×ˢ (univ ×ˢ univ))).filter fun c =>
    c.1 ≠ c.2.1 ∧ c.2.2.1 ∈ c.1 ∧ c.2.2.2 ∈ c.2.1 ∧ c.2.2.1 ≠ c.2.2.2

theorem mem_crossQuads {groups : Finset (Finset V)} {ga gb : Finset V} {a b : V} :
    (ga, gb, a, b) ∈ crossQuads groups ↔
      ga ∈ groups ∧ gb ∈ groups ∧ ga ≠ gb ∧ a ∈ ga ∧ b ∈ gb ∧ a ≠ b := by
  simp [crossQuads, and_assoc]

/-- A cross pair of largest upper value, if any. -/
def pickCross (up : Answers V) (groups : Finset (Finset V)) :
    Option (Finset V × Finset V × V × V) :=
  if h : (crossQuads groups).Nonempty then
    some (Classical.choose (exists_max_image (crossQuads groups)
      (fun c => (up c.2.2.1 c.2.2.2).value) h))
  else none

theorem pickCross_none {up : Answers V} {groups : Finset (Finset V)}
    (h : pickCross up groups = none) : crossQuads groups = ∅ := by
  unfold pickCross at h
  split_ifs at h with hne
  exact not_nonempty_iff_eq_empty.mp hne

theorem pickCross_some {up : Answers V} {groups : Finset (Finset V)}
    {c : Finset V × Finset V × V × V} (h : pickCross up groups = some c) :
    c ∈ crossQuads groups ∧
      ∀ c' ∈ crossQuads groups, (up c'.2.2.1 c'.2.2.2).value ≤ (up c.2.2.1 c.2.2.2).value := by
  unfold pickCross at h
  split_ifs at h with hne
  obtain rfl := Option.some.inj h
  exact Classical.choose_spec (exists_max_image (crossQuads groups)
    (fun c => (up c.2.2.1 c.2.2.2).value) hne)

/-- One call: the solver's shore and its value, one more query. -/
def callValue (solve : V → V → Comp (Finset V) ℝ (Option (Finset V))) (a b : V) :
    Comp (Finset V) ℝ (Option (Finset V × ℝ)) :=
  (solve a b).bind fun o => match o with
    | none => Comp.pure none
    | some S => (Comp.ask S).map fun q => some (S, q)

/-- The better of `λ(x, a)` (witness `X ∩ S`) and `q` (witness `S`), for `x ∈ S`. -/
def leftAnswer (a : V) (S : Finset V) (q : ℝ) (L : Answers V) (x : V) : STAnswer V :=
  if x ≠ a ∧ (L x a).value < q then ⟨(L x a).shore ∩ S, (L x a).value⟩ else ⟨S, q⟩

/-- The answer across `S` for `x ∈ S`, `y ∉ S`: the least of `λ(x, a)`, `q` and `λ(b, y)` with its
witness (`(Y ∩ Sᶜ)ᶜ` for `λ(b, y)`). -/
def crossAnswer (a b : V) (S : Finset V) (q : ℝ) (L R : Answers V) (x y : V) : STAnswer V :=
  if y ≠ b ∧ (R y b).value < (leftAnswer a S q L x).value then
    ⟨((R y b).shore ∩ Sᶜ)ᶜ, (R y b).value⟩
  else leftAnswer a S q L x

/-- The answers after a split along `S`. -/
def splitAnswers (a b : V) (S : Finset V) (q : ℝ) (L R : Answers V) : Answers V := fun x y =>
  if x ∈ S then (if y ∈ S then L x y else crossAnswer a b S q L R x y)
  else if y ∈ S then
    ⟨(crossAnswer a b S q L R y x).shoreᶜ, (crossAnswer a b S q L R y x).value⟩
  else R x y

/-- The groups after merging `g_a` and `g_b`. -/
def mergeGroups (groups : Finset (Finset V)) (ga gb : Finset V) : Finset (Finset V) :=
  insert (ga ∪ gb) ((groups.erase ga).erase gb)

/-- The nonempty groups inside `S`. -/
def sideGroups (groups : Finset (Finset V)) (S : Finset V) : Finset (Finset V) :=
  groups.filter fun g => g.Nonempty ∧ g ⊆ S

/-- **[LS] Lemma 5** as a computation with public fuel. -/
def groupSolve (solve : V → V → Comp (Finset V) ℝ (Option (Finset V))) (up : Answers V) :
    ℕ → Finset (Finset V) → Comp (Finset V) ℝ (Option (Answers V))
  | 0, _ => Comp.pure none
  | fuel + 1, groups =>
    match pickCross up groups with
    | none => Comp.pure (some up)
    | some (ga, gb, a, b) =>
      (callValue solve a b).bind fun o => match o with
        | none => Comp.pure none
        | some (S, q) =>
          if (up a b).value ≤ q then groupSolve solve up fuel (mergeGroups groups ga gb)
          else if a ∈ S ∧ b ∉ S then
            (groupSolve solve up fuel (sideGroups groups S)).bind fun oL =>
              (groupSolve solve up fuel (sideGroups groups Sᶜ)).map fun oR =>
                oL.bind fun L => oR.map fun R => splitAnswers a b S q L R
          else Comp.pure none

/-! ## Cost -/

theorem callValue_cost (solve : V → V → Comp (Finset V) ℝ (Option (Finset V))) {Q : ℕ}
    (hQ : ∀ a b o, (solve a b).cost o ≤ Q) (a b : V) (o : Finset V → ℝ) :
    (callValue solve a b).cost o ≤ Q + 1 := by
  unfold callValue
  rw [Comp.cost_bind]
  have h := hQ a b o
  rcases (solve a b).eval o with _ | S
  · simp only [Comp.cost_pure]; omega
  · simp only [Comp.cost_map, Comp.cost_ask]; omega

theorem card_mergeGroups_lt {groups : Finset (Finset V)} {ga gb : Finset V}
    (ha : ga ∈ groups) (hb : gb ∈ groups) (hab : ga ≠ gb) :
    (mergeGroups groups ga gb).card + 1 ≤ groups.card ∧ 2 ≤ groups.card := by
  have h1 := card_insert_le (ga ∪ gb) ((groups.erase ga).erase gb)
  have hb' : gb ∈ groups.erase ga := mem_erase.mpr ⟨hab.symm, hb⟩
  rw [card_erase_of_mem hb', card_erase_of_mem ha] at h1
  have h2 : 2 ≤ groups.card := by
    have : ({ga, gb} : Finset (Finset V)) ⊆ groups := by
      intro g hg; rcases mem_insert.mp hg with rfl | h
      · exact ha
      · rw [mem_singleton.mp h]; exact hb
    have := card_le_card this
    rwa [card_pair hab] at this
  unfold mergeGroups
  exact ⟨by omega, h2⟩

theorem two_le_card_of_cross {groups : Finset (Finset V)} {ga gb : Finset V}
    (ha : ga ∈ groups) (hb : gb ∈ groups) (hab : ga ≠ gb) : 2 ≤ groups.card :=
  (card_mergeGroups_lt ha hb hab).2

theorem card_sideGroups_add (groups : Finset (Finset V)) (S : Finset V) :
    (sideGroups groups S).card + (sideGroups groups Sᶜ).card ≤ groups.card := by
  unfold sideGroups
  rw [← card_union_of_disjoint]
  · exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  · rw [disjoint_filter]
    intro g _ h1 h2
    obtain ⟨x, hx⟩ := h1.1
    exact (mem_compl.mp (h2.2 hx)) (h1.2 hx)

theorem card_sideGroups_lt {groups : Finset (Finset V)} {S g : Finset V} (hg : g ∈ groups)
    {b : V} (hbg : b ∈ g) (hbS : b ∉ S) : (sideGroups groups S).card < groups.card := by
  apply card_lt_card
  refine ⟨filter_subset _ _, fun h => ?_⟩
  exact hbS ((mem_filter.mp (h hg)).2.2 hbg)

/-- **Cost**: at most `(h − 1)(Q + 1)` queries for `h` groups, on every oracle. -/
theorem groupSolve_cost (solve : V → V → Comp (Finset V) ℝ (Option (Finset V))) {Q : ℕ}
    (hQ : ∀ a b o, (solve a b).cost o ≤ Q) (up : Answers V) (o : Finset V → ℝ) :
    ∀ (fuel : ℕ) (groups : Finset (Finset V)),
      (groupSolve solve up fuel groups).cost o ≤ (groups.card - 1) * (Q + 1) := by
  intro fuel
  induction fuel with
  | zero => intro groups; simp [groupSolve]
  | succ fuel ih =>
    intro groups
    unfold groupSolve
    rcases hp : pickCross up groups with _ | ⟨ga, gb, a, b⟩
    · simp
    · obtain ⟨hc, -⟩ := pickCross_some hp
      obtain ⟨hga, hgb, hab, ha, hb, -⟩ := mem_crossQuads.mp hc
      obtain ⟨hm, h2⟩ := card_mergeGroups_lt hga hgb hab
      simp only [Comp.cost_bind]
      have hcall := callValue_cost solve hQ a b o
      have hQ1 : Q + 1 ≤ (groups.card - 1) * (Q + 1) :=
        Nat.le_mul_of_pos_left _ (by omega)
      rcases (callValue solve a b).eval o with _ | ⟨S, q⟩
      · simp only [Comp.cost_pure]
        omega
      · simp only
        split_ifs with hle hS
        · have hrec := ih (mergeGroups groups ga gb)
          have h3 : (mergeGroups groups ga gb).card - 1 + 1 ≤ groups.card - 1 := by omega
          have h4 := Nat.mul_le_mul_right (Q + 1) h3
          rw [Nat.add_mul, one_mul] at h4
          omega
        · rw [Comp.cost_bind, Comp.cost_map]
          have hL := ih (sideGroups groups S)
          have hR := ih (sideGroups groups Sᶜ)
          have hsum := card_sideGroups_add groups S
          have hLlt := card_sideGroups_lt hgb hb hS.2
          have hRlt := card_sideGroups_lt (S := Sᶜ) hga ha (by simp [hS.1])
          have h3 : ((sideGroups groups S).card - 1) + ((sideGroups groups Sᶜ).card - 1) + 1 ≤
              groups.card - 1 := by omega
          have h4 := Nat.mul_le_mul_right (Q + 1) h3
          rw [Nat.add_mul, Nat.add_mul, one_mul] at h4
          omega
        · simp only [Comp.cost_pure]
          omega

/-! ## Correctness -/

section Correct

variable {G : WeightedGraph V} {up : Answers V}

/-- A shore of `L x a` (with `x ≠ a`) of value below `G.cut S` misses `b`. -/
theorem not_mem_of_lt {a b x : V} {S : Finset V} {L : Answers V} (hS : IsSTMinCut G a b S)
    (hLe : Exact G L x a) (hlt : (L x a).value < G.cut S) : b ∉ (L x a).shore := by
  intro hbX
  have hge : G.cut S ≤ G.cut (L x a).shoreᶜ :=
    hS.2.2 _ (by simpa using hLe.1.2.1) (by simpa using hbX)
  rw [cut_compl, ← hLe.2] at hge
  linarith

theorem leftAnswer_spec {a b x : V} {S : Finset V} {q : ℝ} {L : Answers V}
    (hS : IsSTMinCut G a b S) (hq : q = G.cut S) (hx : x ∈ S)
    (hL : x ≠ a → Exact G L x a) :
    (leftAnswer a S q L x).value ≤ q ∧
      (x ≠ a → (leftAnswer a S q L x).value ≤ (L x a).value) ∧
      x ∈ (leftAnswer a S q L x).shore ∧ (leftAnswer a S q L x).shore ⊆ S ∧
      G.cut (leftAnswer a S q L x).shore = (leftAnswer a S q L x).value := by
  by_cases h1 : x ≠ a ∧ (L x a).value < q
  · simp only [leftAnswer, ite_eq_left h1]
    have hLe := hL h1.1
    have hbX := not_mem_of_lt hS hLe (hq ▸ h1.2)
    obtain ⟨hm, hc⟩ := uncross G hS hLe.1 hx hbX
    exact ⟨h1.2.le, fun _ => le_rfl, hm.1, inter_subset_right, by rw [hc, ← hLe.2]⟩
  · simp only [leftAnswer, ite_eq_right h1]
    refine ⟨le_rfl, fun hxa => ?_, hx, Subset.rfl, hq.symm⟩
    by_contra hlt
    exact h1 ⟨hxa, lt_of_not_ge hlt⟩

/-- **The answer across a split** is a minimum shore with its value. -/
theorem crossAnswer_exact {a b x y : V} {S : Finset V} {q : ℝ} {L R : Answers V}
    (hS : IsSTMinCut G a b S) (hq : q = G.cut S) (hx : x ∈ S) (hy : y ∉ S)
    (hL : x ≠ a → Exact G L x a) (hR : y ≠ b → Exact G R y b) :
    IsSTMinCut G x y (crossAnswer a b S q L R x y).shore ∧
      (crossAnswer a b S q L R x y).value = G.cut (crossAnswer a b S q L R x y).shore := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := leftAnswer_spec hS hq hx hL
  set c1 := leftAnswer a S q L x
  -- The value is at most each term, and the witness separates with that cost.
  have key : (crossAnswer a b S q L R x y).value ≤ q ∧
      (x ≠ a → (crossAnswer a b S q L R x y).value ≤ (L x a).value) ∧
      (y ≠ b → (crossAnswer a b S q L R x y).value ≤ (R y b).value) ∧
      x ∈ (crossAnswer a b S q L R x y).shore ∧ y ∉ (crossAnswer a b S q L R x y).shore ∧
      G.cut (crossAnswer a b S q L R x y).shore = (crossAnswer a b S q L R x y).value := by
    by_cases h2 : y ≠ b ∧ (R y b).value < c1.value
    · simp only [crossAnswer, ← show c1 = leftAnswer a S q L x from rfl, ite_eq_left h2]
      have hRe := hR h2.1
      have haY : a ∉ (R y b).shore := by
        intro haY
        have h := hS.2.2 _ haY hRe.1.2.1
        rw [← hRe.2] at h
        linarith [h2.2]
      obtain ⟨hm, hc⟩ := uncross G (stMinCut_compl G hS) hRe.1 (mem_compl.mpr hy) haY
      refine ⟨by linarith [h2.2], fun hxa => by linarith [h2.2, l2 hxa], fun _ => le_rfl,
        ?_, ?_, ?_⟩
      · simp [hx]
      · simpa using hm.1
      · rw [cut_compl, hc, ← hRe.2]
    · simp only [crossAnswer, ← show c1 = leftAnswer a S q L x from rfl, ite_eq_right h2]
      refine ⟨l1, l2, fun hyb => ?_, l3, fun h => hy (l4 h), l5⟩
      by_contra hlt
      exact h2 ⟨hyb, lt_of_not_ge hlt⟩
  obtain ⟨v1, v2, v3, hxw, hyw, hcw⟩ := key
  -- Every `x`–`y` shore costs at least one of the available terms.
  have hlow : ∀ T : Finset V, x ∈ T → y ∉ T →
      (crossAnswer a b S q L R x y).value ≤ G.cut T := by
    intro T hxT hyT
    by_cases haT : a ∈ T
    · by_cases hbT : b ∈ T
      · have hyb : y ≠ b := fun h => hyT (h ▸ hbT)
        have h := (hR hyb).value_le (T := Tᶜ) (by simpa using hyT) (by simpa using hbT)
        rw [cut_compl] at h
        linarith [v3 hyb]
      · have := hS.2.2 T haT hbT
        linarith
    · have hxa : x ≠ a := fun h => haT (h ▸ hxT)
      have h := (hL hxa).value_le hxT haT
      linarith [v2 hxa]
  exact ⟨⟨hxw, hyw, fun T hxT hyT => by rw [hcw]; exact hlow T hxT hyT⟩, hcw.symm⟩

theorem callValue_eval {solve : V → V → Comp (Finset V) ℝ (Option (Finset V))} {o : Finset V → ℝ}
    {a b : V} {S : Finset V} (h : (solve a b).eval o = some S) :
    (callValue solve a b).eval o = some (S, o S) := by
  simp [callValue, h]

theorem terminals_mergeGroups {groups : Finset (Finset V)} {ga gb : Finset V}
    (ha : ga ∈ groups) (hb : gb ∈ groups) :
    terminals (mergeGroups groups ga gb) = terminals groups := by
  ext x
  simp only [mem_terminals, mergeGroups, mem_insert, mem_erase]
  constructor
  · rintro ⟨g, hg | ⟨-, -, hg⟩, hx⟩
    · subst hg
      rcases mem_union.mp hx with hx | hx
      · exact ⟨ga, ha, hx⟩
      · exact ⟨gb, hb, hx⟩
    · exact ⟨g, hg, hx⟩
  · rintro ⟨g, hg, hx⟩
    by_cases h1 : g = ga
    · subst h1; exact ⟨g ∪ gb, Or.inl rfl, mem_union_left _ hx⟩
    by_cases h2 : g = gb
    · subst h2; exact ⟨ga ∪ g, Or.inl rfl, mem_union_right _ hx⟩
    exact ⟨g, Or.inr ⟨h2, h1, hg⟩, hx⟩

/-- A terminal of a shore respecting every group lies in a side group. -/
theorem mem_terminals_side {groups : Finset (Finset V)} {S : Finset V}
    (hresp : ∀ g ∈ groups, RespectsGroup S g) {x : V} (hx : x ∈ terminals groups)
    (hxS : x ∈ S) : x ∈ terminals (sideGroups groups S) := by
  obtain ⟨g, hg, hxg⟩ := mem_terminals.mp hx
  have hgS : g ⊆ S := by
    rcases hresp g hg with h | h
    · exact h
    · exact absurd hxS (disjoint_left.mp h hxg)
  exact mem_terminals.mpr ⟨g, mem_filter.mpr ⟨hg, ⟨x, hxg⟩, hgS⟩, hxg⟩

theorem terminals_side_subset (groups : Finset (Finset V)) (S : Finset V) :
    terminals (sideGroups groups S) ⊆ terminals groups := by
  intro x hx
  obtain ⟨g, hg, hxg⟩ := mem_terminals.mp hx
  exact mem_terminals.mpr ⟨g, (mem_filter.mp hg).1, hxg⟩

theorem terminals_side_subset_shore (groups : Finset (Finset V)) (S : Finset V) :
    terminals (sideGroups groups S) ⊆ S := by
  intro x hx
  obtain ⟨g, hg, hxg⟩ := mem_terminals.mp hx
  exact (mem_filter.mp hg).2.2 hxg

theorem GroupInv.side {groups : Finset (Finset V)} (hinv : GroupInv G up groups)
    (S : Finset V) : GroupInv G up (sideGroups groups S) := by
  intro x hx y hy hxy hne C hC g hg
  exact hinv x (terminals_side_subset _ _ hx) y (terminals_side_subset _ _ hy) hxy hne C hC g
    (mem_filter.mp hg).1

/-- Not exact means the upper value exceeds every minimum cut. -/
theorem lt_of_not_exact (hup : UpperOK G up) {x y : V} (hxy : x ≠ y) (hne : ¬ Exact G up x y)
    {C : Finset V} (hC : IsSTMinCut G x y C) : G.cut C < (up x y).value := by
  by_contra hle
  exact hne (exact_of_value_le hup hxy hC (le_of_not_gt hle))

/-- **The merge keeps the invariant**: the pair `a, b` of largest upper value is exact, so no
minimum cut of an inexact pair separates `a` from `b`. -/
theorem GroupInv.merge (hup : UpperOK G up) {groups : Finset (Finset V)}
    (hinv : GroupInv G up groups) {ga gb : Finset V} {a b : V}
    (hc : (ga, gb, a, b) ∈ crossQuads groups)
    (hmax : ∀ c' ∈ crossQuads groups, (up c'.2.2.1 c'.2.2.2).value ≤ (up a b).value)
    (hab : Exact G up a b) : GroupInv G up (mergeGroups groups ga gb) := by
  obtain ⟨hga, hgb, -, ha, hb, -⟩ := mem_crossQuads.mp hc
  rw [GroupInv, terminals_mergeGroups hga hgb]
  intro x hx y hy hxy hne C hC g hg
  have hold := hinv x hx y hy hxy hne C hC
  rcases mem_insert.mp hg with rfl | hg'
  · -- `x, y` lie in different groups, so their upper value is at most that of `a, b`.
    obtain ⟨gx, hgx, hxg⟩ := mem_terminals.mp hx
    obtain ⟨gy, hgy, hyg⟩ := mem_terminals.mp hy
    have hgxy : gx ≠ gy := by
      rintro rfl
      exact hne (exact_of_same_group hinv hx hy hxy hgx hxg hyg)
    have hle := hmax (gx, gy, x, y) (mem_crossQuads.mpr ⟨hgx, hgy, hgxy, hxg, hyg, hxy⟩)
    have hlt := lt_of_not_exact hup hxy hne hC
    -- So `C` does not separate `a` from `b`.
    have hsep : (a ∈ C ↔ b ∈ C) := by
      constructor
      · intro haC
        by_contra hbC
        have := hab.value_le haC hbC
        linarith
      · intro hbC
        by_contra haC
        have h := hab.value_le (T := Cᶜ) (by simpa using haC) (by simpa using hbC)
        rw [cut_compl] at h
        linarith
    rcases hold ga hga with h1 | h1 <;> rcases hold gb hgb with h2 | h2
    · exact Or.inl (union_subset h1 h2)
    · exact absurd (hsep.mp (h1 ha)) (disjoint_left.mp h2 hb)
    · exact absurd (hsep.mpr (h2 hb)) (disjoint_left.mp h1 ha)
    · exact Or.inr (disjoint_union_left.mpr ⟨h1, h2⟩)
  · exact hold g (mem_of_mem_erase (mem_of_mem_erase hg'))

/-- **Correctness of [LS] Lemma 5.** If the solver returns a minimum shore for every pair of
distinct vertices, the upper table is valid, the invariant holds and the fuel exceeds the number
of groups, the output is exact on every pair of distinct terminals. -/
theorem groupSolve_correct (solve : V → V → Comp (Finset V) ℝ (Option (Finset V)))
    (hsolve : ∀ a b, a ≠ b → ∃ S, (solve a b).eval G.cut = some S ∧ IsSTMinCut G a b S)
    (hup : UpperOK G up) :
    ∀ (fuel : ℕ) (groups : Finset (Finset V)), groups.card < fuel → GroupInv G up groups →
      ∃ ans, (groupSolve solve up fuel groups).eval G.cut = some ans ∧
        ∀ x ∈ terminals groups, ∀ y ∈ terminals groups, x ≠ y → Exact G ans x y := by
  intro fuel
  induction fuel with
  | zero => intro groups h; omega
  | succ fuel ih =>
    intro groups hfuel hinv
    unfold groupSolve
    rcases hp : pickCross up groups with _ | ⟨ga, gb, a, b⟩
    · -- No cross pair: every terminal pair shares a group.
      refine ⟨up, rfl, fun x hx y hy hxy => ?_⟩
      have hempty := pickCross_none hp
      obtain ⟨gx, hgx, hxg⟩ := mem_terminals.mp hx
      obtain ⟨gy, hgy, hyg⟩ := mem_terminals.mp hy
      by_cases hg : gx = gy
      · subst hg; exact exact_of_same_group hinv hx hy hxy hgx hxg hyg
      · have := mem_crossQuads.mpr ⟨hgx, hgy, hg, hxg, hyg, hxy⟩
        rw [hempty] at this
        exact absurd this (notMem_empty _)
    · obtain ⟨hc, hmax⟩ := pickCross_some hp
      obtain ⟨hga, hgb, hgab, ha, hb, hab⟩ := mem_crossQuads.mp hc
      obtain ⟨hm, -⟩ := card_mergeGroups_lt hga hgb hgab
      have ha' : a ∈ terminals groups := mem_terminals.mpr ⟨ga, hga, ha⟩
      have hb' : b ∈ terminals groups := mem_terminals.mpr ⟨gb, hgb, hb⟩
      obtain ⟨S, hSeval, hS⟩ := hsolve a b hab
      simp only [Comp.eval_bind, callValue_eval hSeval]
      by_cases hle : (up a b).value ≤ G.cut S
      · -- Merge.
        rw [ite_eq_left hle]
        have hexact := exact_of_value_le hup hab hS hle
        have hinv' := hinv.merge hup hc hmax hexact
        obtain ⟨ans, hans, hex⟩ := ih _ (by omega) hinv'
        refine ⟨ans, hans, ?_⟩
        rw [terminals_mergeGroups hga hgb] at hex
        exact hex
      · -- Split along `S`, which respects every group.
        rw [ite_eq_right hle, ite_eq_left ⟨hS.1, hS.2.1⟩]
        have hne : ¬ Exact G up a b := fun h => hle (h.value_le hS.1 hS.2.1)
        have hresp := hinv a ha' b hb' hab hne S hS
        have hrespc : ∀ g ∈ groups, RespectsGroup Sᶜ g := by
          intro g hg
          rcases hresp g hg with h | h
          · exact Or.inr (disjoint_left.mpr fun x hx hxc => mem_compl.mp hxc (h hx))
          · exact Or.inl fun x hx => mem_compl.mpr (disjoint_left.mp h hx)
        have hLlt := card_sideGroups_lt hgb hb hS.2.1
        have hRlt := card_sideGroups_lt (S := Sᶜ) hga ha (by simp [hS.1])
        obtain ⟨L, hLeval, hL⟩ := ih _ (by omega) (hinv.side S)
        obtain ⟨R, hReval, hR⟩ := ih _ (by omega) (hinv.side Sᶜ)
        simp only [Comp.eval_bind, Comp.eval_map, hLeval, hReval, Option.bind_some,
          Option.map_some]
        refine ⟨_, rfl, fun x hx y hy hxy => ?_⟩
        have side : ∀ z ∈ terminals groups, z ∈ S → z ∈ terminals (sideGroups groups S) :=
          fun z hz hzS => mem_terminals_side hresp hz hzS
        have sidec : ∀ z ∈ terminals groups, z ∉ S → z ∈ terminals (sideGroups groups Sᶜ) :=
          fun z hz hzS => mem_terminals_side hrespc hz (mem_compl.mpr hzS)
        have haS := side a ha' hS.1
        have hbS := sidec b hb' hS.2.1
        have hcross : ∀ u ∈ terminals groups, ∀ v ∈ terminals groups, u ∈ S → v ∉ S →
            IsSTMinCut G u v (crossAnswer a b S (G.cut S) L R u v).shore ∧
              (crossAnswer a b S (G.cut S) L R u v).value =
                G.cut (crossAnswer a b S (G.cut S) L R u v).shore :=
          fun u hu v hv huS hvS => crossAnswer_exact hS rfl huS hvS
            (fun hua => hL u (side u hu huS) a haS hua)
            (fun hvb => hR v (sidec v hv hvS) b hbS hvb)
        unfold Exact splitAnswers
        by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S <;> simp only [hxS, hyS, ite_true, ite_false]
        · exact hL x (side x hx hxS) y (side y hy hyS) hxy
        · exact hcross x hx y hy hxS hyS
        · obtain ⟨hmin, hval⟩ := hcross y hy x hx hyS hxS
          exact ⟨stMinCut_compl G hmin, by rw [cut_compl]; exact hval⟩
        · exact hR x (sidec x hx hxS) y (sidec y hy hyS) hxy

end Correct

end

end CutQueryComplexity.AllPairsSaving
