import CutQueryComplexity.UnitAllPairsMinCut.IntervalRouting
import CutQueryComplexity.UnitAllPairsMinCut.Rect
import CutQueryComplexity.StarContraction2022.Recovery.Decode

/-! # Batched rank searches (plan milestone 4)

Every request `(v, g, r)` (row `v`, earlier group `g`, requested rank `r`) runs a binary search
over the positions of group `g`, with state `(lo, f(lo), f(lo + len))`, `f` the prefix counts of
the row. At one depth all states of a row give *entries* `(g, lo, f(lo), f(lo+len))`; for honest
states, distinct entries are disjoint aligned intervals, so the left-child counts of any set of
entries are one rectangle from `{v}` to the union of the left children: a subset sum. The entries
of a row are split into dyadic mass bands (`⌊log₂ mass⌋ = ℓ`); in each band the vector of
left-child counts (each below `2^(ℓ+1)`) is decoded from a fixed test family (`bandFamily`):
coordinate by coordinate when the band has `m` entries with `m⁴ < N` (`singletonFamily`), else
the library's `denseFamily` (both separate the box, `decode_correct`). `searchProg` returns the endpoints; `searchProg_honest`: on an
unweighted graph with honest row counts every row is `HonestRow`.

Programs read only answers and public data: requests, states, entries, bands and test families
are functions of the decoded row counts and earlier answers.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CutQueryComplexity.UnitAllPairsMinCut

open WeightedGraph Finset AllPairsAudit UnitGlobalMinCut Search StarContraction2022.Recovery
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Requests, states and entries -/

/-- The requests of row `v`: earlier groups and requested ranks. -/
def rowReqs (Λ : Layout V) (s : ℕ) (cnt : V → ℕ → ℕ) (v : V) : Finset (ℕ × ℕ) :=
  (range (Λ.grp v)).biUnion fun g => (rankSet s (cnt v g)).image (Prod.mk g)

theorem mem_rowReqs {Λ : Layout V} {s : ℕ} {cnt : V → ℕ → ℕ} {v : V} {q : ℕ × ℕ} :
    q ∈ rowReqs Λ s cnt v ↔ q.1 < Λ.grp v ∧ q.2 ∈ rankSet s (cnt v q.1) := by
  simp only [rowReqs, mem_biUnion, mem_range, mem_image]
  constructor
  · rintro ⟨g, hg, r, hr, rfl⟩; exact ⟨hg, hr⟩
  · intro h; exact ⟨q.1, h.1, q.2, h.2, rfl⟩

/-- A search state `(lo, f lo, f (lo + len))`. -/
abbrev SState := ℕ × ℕ × ℕ

/-- An entry `(g, lo, f lo, f (lo + len))`. -/
abbrev Entry := ℕ × ℕ × ℕ × ℕ

/-- The entries of row `v` at a state. -/
def entries (Λ : Layout V) (s : ℕ) (cnt : V → ℕ → ℕ) (st : V → ℕ → ℕ → SState) (v : V) :
    Finset Entry :=
  (rowReqs Λ s cnt v).image fun q => (q.1, st v q.1 q.2)

def mass (e : Entry) : ℕ := e.2.2.2 - e.2.2.1

/-- The entries of row `v` in mass band `ℓ`. -/
def band (Λ : Layout V) (s : ℕ) (cnt : V → ℕ → ℕ) (st : V → ℕ → ℕ → SState) (v : V)
    (ℓ : ℕ) : Finset Entry :=
  (entries Λ s cnt st v).filter fun e => Nat.log 2 (mass e) = ℓ

/-- The left child of an entry. -/
def leftSet (Λ : Layout V) (half : ℕ) (e : Entry) : Finset V := Λ.cell e.1 e.2.1 (e.2.1 + half)

/-- `⌊√⌊√N⌋⌋ + 1`, with `N < (quartRoot N)⁴`; used only in the cost analysis. -/
def quartRoot (N : ℕ) : ℕ := Nat.sqrt (Nat.sqrt N) + 1

/-- The test family of a band of `m` entries: coordinates when `m⁴ < N`, else the library's dense
family with cap `2^(ℓ+1)`. -/
def bandFamily (V R : Type) [Fintype V] [Fintype R] [DecidableEq R] (ℓ : ℕ) : TestFamily R :=
  if Fintype.card R ^ 4 < Fintype.card V then singletonFamily R
  else denseFamily R (2 ^ (ℓ + 1))

theorem bandFamily_separates (V R : Type) [Fintype V] [Fintype R] [DecidableEq R] (ℓ : ℕ) :
    Separates (bandFamily V R ℓ) (box R (2 ^ (ℓ + 1))) := by
  unfold bandFamily
  split_ifs
  · exact singletonFamily_separates _
  · exact minimumFamily_separates _

/-- **One band of one row**: decode all left-child counts of the band from its fixed test
family; a failed decode gives zeros. -/
def bandProg (Λ : Layout V) (s : ℕ) (cnt : V → ℕ → ℕ) (st : V → ℕ → ℕ → SState) (v : V)
    (half ℓ : ℕ) : Comp (Finset V) ℝ (Entry → ℕ) :=
  (Comp.tabulate
      (fun S : Finset {e // e ∈ band Λ s cnt st v ℓ} =>
        rectQ {v} (S.biUnion fun e => leftSet Λ half e.1))
      (bandFamily V {e // e ∈ band Λ s cnt st v ℓ} ℓ).toList).map fun ans =>
    fun e => if h : e ∈ band Λ s cnt st v ℓ then
      ((decode (box {e // e ∈ band Λ s cnt st v ℓ} (2 ^ (ℓ + 1)))
        (bandFamily V {e // e ∈ band Λ s cnt st v ℓ} ℓ)
        (fun S => (ans S.1).getD 0)).getD (fun _ => 0)) ⟨e, h⟩
    else 0

/-- The band index bound `⌊log₂ N⌋`. -/
def bandMax (V : Type) [Fintype V] : ℕ := Nat.log 2 (Fintype.card V)

/-- **One row at one depth**: all bands. -/
def rowProg (Λ : Layout V) (s : ℕ) (cnt : V → ℕ → ℕ) (st : V → ℕ → ℕ → SState) (v : V)
    (half : ℕ) : Comp (Finset V) ℝ (Entry → ℕ) :=
  (Comp.tabulate (fun ℓ => bandProg Λ s cnt st v half ℓ) (range (bandMax V + 1)).toList).map
    fun t e => ∑ ℓ ∈ range (bandMax V + 1), ((t ℓ).getD fun _ => 0) e

/-- **One depth**: all rows. -/
def depthProg (Λ : Layout V) (s : ℕ) (cnt : V → ℕ → ℕ) (st : V → ℕ → ℕ → SState)
    (half : ℕ) : Comp (Finset V) ℝ (V → Entry → ℕ) :=
  (Comp.tabulate (fun v => rowProg Λ s cnt st v half) Λ.single.toList).map
    fun t v => (t v).getD fun _ => 0

/-- Move every search state into the child containing its rank. -/
def stepState (half : ℕ) (c : V → Entry → ℕ) (st : V → ℕ → ℕ → SState) :
    V → ℕ → ℕ → SState := fun v g r =>
  let cl := c v (g, st v g r)
  if r ≤ (st v g r).2.1 + cl then ((st v g r).1, (st v g r).2.1, (st v g r).2.1 + cl)
  else ((st v g r).1 + half, (st v g r).2.1 + cl, (st v g r).2.2)

/-- The depth loop, from length `2^k`. -/
def searchLoop (Λ : Layout V) (s : ℕ) (cnt : V → ℕ → ℕ) :
    ℕ → (V → ℕ → ℕ → SState) → Comp (Finset V) ℝ (V → ℕ → ℕ → SState)
  | 0, st => Comp.pure st
  | k + 1, st => (depthProg Λ s cnt st (2 ^ k)).bind fun c =>
      searchLoop Λ s cnt k (stepState (2 ^ k) c st)

/-- The number of depths, `⌈log₂ b⌉`. -/
def searchDepthB (Λ : Layout V) : ℕ := Nat.clog 2 Λ.b

/-- **The batched rank search**: endpoints of every request. -/
def searchProg (Λ : Layout V) (s : ℕ) (cnt : V → ℕ → ℕ) :
    Comp (Finset V) ℝ (V → ℕ → ℕ → ℕ) :=
  (searchLoop Λ s cnt (searchDepthB Λ) fun v g _ => (0, 0, cnt v g)).map
    fun st v g r => (st v g r).1

/-! ## Honest runs -/

section Honest

variable {G : WeightedGraph V} {Λ : Layout V} {s : ℕ} {cnt : V → ℕ → ℕ}

/-- The search invariant at length `2^k`. -/
def SInv (G : WeightedGraph V) (Λ : Layout V) (s : ℕ) (cnt : V → ℕ → ℕ) (k : ℕ)
    (st : V → ℕ → ℕ → SState) : Prop :=
  ∀ v ∈ Λ.single, ∀ g < Λ.grp v, ∀ r ∈ rankSet s (cnt v g),
    2 ^ k ∣ (st v g r).1 ∧ (st v g r).2.1 = pref G Λ v g (st v g r).1 ∧
      (st v g r).2.2 = pref G Λ v g ((st v g r).1 + 2 ^ k) ∧ (st v g r).2.1 < r ∧
        r ≤ (st v g r).2.2

theorem sInv_init (hb : 0 < Λ.b)
    (hcnt : ∀ v ∈ Λ.single, ∀ g < Λ.grp v, cnt v g = pref G Λ v g Λ.b) :
    SInv G Λ s cnt (searchDepthB Λ) fun v g _ => (0, 0, cnt v g) := by
  intro v hv g hg r hr
  have hpow : Λ.b ≤ 2 ^ searchDepthB Λ := Nat.le_pow_clog (by norm_num) _
  have hr' := mem_rankSet.mp hr
  refine ⟨dvd_zero _, (pref_zero G Λ v g).symm, ?_, by simp; omega, hr'.2.1⟩
  show cnt v g = pref G Λ v g (0 + 2 ^ searchDepthB Λ)
  rw [Nat.zero_add, hcnt v hv g hg]
  unfold pref
  rw [Λ.cell_of_le hb hpow]

/-- Honest left-child counts of every entry of every row. -/
def TrueLeft (G : WeightedGraph V) (Λ : Layout V) (s : ℕ) (cnt : V → ℕ → ℕ) (half : ℕ)
    (st : V → ℕ → ℕ → SState) (c : V → Entry → ℕ) : Prop :=
  ∀ v ∈ Λ.single, ∀ q ∈ rowReqs Λ s cnt v,
    c v (q.1, st v q.1 q.2) = (leftSet Λ half (q.1, st v q.1 q.2) ∩ adj G v).card

theorem sInv_step {k : ℕ} {st : V → ℕ → ℕ → SState} {c : V → Entry → ℕ}
    (hI : SInv G Λ s cnt (k + 1) st) (hc : TrueLeft G Λ s cnt (2 ^ k) st c) :
    SInv G Λ s cnt k (stepState (2 ^ k) c st) := by
  intro v hv g hg r hr
  obtain ⟨hdvd, hflo, hfhi, hlt, hle⟩ := hI v hv g hg r hr
  have hcl := hc v hv (g, r) (mem_rowReqs.mpr ⟨hg, hr⟩)
  simp only [stepState]
  simp only at hcl
  generalize st v g r = σ at hdvd hflo hfhi hlt hle hcl ⊢
  obtain ⟨lo, flo, fhi⟩ := σ
  simp only at hdvd hflo hfhi hlt hle hcl ⊢
  have hsplit := pref_diff G Λ v g (show lo ≤ lo + 2 ^ k by omega)
  have hcl' : c v (g, lo, flo, fhi) = pref G Λ v g (lo + 2 ^ k) - pref G Λ v g lo := by
    rw [hcl]
    have h1 : (leftSet Λ (2 ^ k) (g, lo, flo, fhi) ∩ adj G v).card =
        (Λ.cell g lo (lo + 2 ^ k) ∩ adj G v).card := rfl
    rw [h1]; omega
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
  have hmono := pref_mono G Λ v g (show lo + 2 ^ k ≤ lo + 2 ^ (k + 1) by omega)
  have hmono' := pref_mono G Λ v g (show lo ≤ lo + 2 ^ k by omega)
  have hdvd' : 2 ^ k ∣ lo := (pow_dvd_pow 2 (Nat.le_succ k)).trans hdvd
  split_ifs with hcase
  · refine ⟨hdvd', hflo, ?_, hlt, hcase⟩
    dsimp only
    rw [hcl', hflo]
    omega
  · refine ⟨dvd_add hdvd' dvd_rfl, ?_, ?_, ?_, hle⟩
    · dsimp only; rw [hcl', hflo]; omega
    · dsimp only; rw [hfhi, hpow, _root_.add_assoc]
    · dsimp only; rw [hcl', hflo]; omega

/-- Distinct entries of an honest state are disjoint aligned intervals. -/
theorem entries_disjoint {k : ℕ} {st : V → ℕ → ℕ → SState} (hI : SInv G Λ s cnt k st)
    {v : V} (hv : v ∈ Λ.single) {e e' : Entry} (he : e ∈ entries Λ s cnt st v)
    (he' : e' ∈ entries Λ s cnt st v) (hne : e ≠ e') :
    Disjoint (Λ.cell e.1 e.2.1 (e.2.1 + 2 ^ k)) (Λ.cell e'.1 e'.2.1 (e'.2.1 + 2 ^ k)) := by
  obtain ⟨⟨g, r⟩, hq, rfl⟩ := mem_image.mp he
  obtain ⟨⟨g', r'⟩, hq', rfl⟩ := mem_image.mp he'
  obtain ⟨hg, hr⟩ := mem_rowReqs.mp hq
  obtain ⟨hg', hr'⟩ := mem_rowReqs.mp hq'
  simp only at hg hr hg' hr' ⊢
  obtain ⟨hd, hf, hh, -, -⟩ := hI v hv g hg r hr
  obtain ⟨hd', hf', hh', -, -⟩ := hI v hv g' hg' r' hr'
  apply disjoint_left.mpr
  intro x hx hx'
  simp only [Layout.mem_cell] at hx hx'
  have hgg : g = g' := hx.2.1.symm.trans hx'.2.1
  subst hgg
  apply hne
  have hlo : (st v g r).1 = (st v g r').1 := by
    obtain ⟨a, ha⟩ := hd
    obtain ⟨a', ha'⟩ := hd'
    have h1 : 2 ^ k * a ≤ Λ.pos x := by rw [← ha]; exact hx.2.2.1
    have h2 : Λ.pos x < 2 ^ k * a + 2 ^ k := by rw [← ha]; exact hx.2.2.2
    have h3 : 2 ^ k * a' ≤ Λ.pos x := by rw [← ha']; exact hx'.2.2.1
    have h4 : Λ.pos x < 2 ^ k * a' + 2 ^ k := by rw [← ha']; exact hx'.2.2.2
    have hpos : 0 < 2 ^ k := by positivity
    have : a = a' := by
      by_contra hne'
      rcases Nat.lt_or_gt_of_ne hne' with hl | hl
      · have : 2 ^ k * (a + 1) ≤ 2 ^ k * a' := Nat.mul_le_mul_left _ hl
        nlinarith
      · have : 2 ^ k * (a' + 1) ≤ 2 ^ k * a := Nat.mul_le_mul_left _ hl
        nlinarith
    rw [ha, ha', this]
  have hst : st v g r = st v g r' := by
    rw [Prod.ext_iff, Prod.ext_iff]
    exact ⟨hlo, by rw [hf, hf', hlo], by rw [hh, hh', hlo]⟩
  rw [hst]

theorem leftSet_subset (half : ℕ) {k : ℕ} (hk : half ≤ 2 ^ k) (e : Entry) :
    leftSet Λ half e ⊆ Λ.cell e.1 e.2.1 (e.2.1 + 2 ^ k) :=
  Λ.cell_mono le_rfl (by omega)

theorem not_mem_leftSet {st : V → ℕ → ℕ → SState} {v : V} {e : Entry}
    (he : e ∈ entries Λ s cnt st v) (half : ℕ) : v ∉ leftSet Λ half e := by
  obtain ⟨q, hq, rfl⟩ := mem_image.mp he
  intro h
  simp only [leftSet, Layout.mem_cell] at h
  have := (mem_rowReqs.mp hq).1
  omega

theorem mass_eq {k : ℕ} {st : V → ℕ → ℕ → SState} (hI : SInv G Λ s cnt k st) {v : V}
    (hv : v ∈ Λ.single) {e : Entry} (he : e ∈ entries Λ s cnt st v) :
    mass e = (Λ.cell e.1 e.2.1 (e.2.1 + 2 ^ k) ∩ adj G v).card ∧ 1 ≤ mass e := by
  obtain ⟨⟨g, r⟩, hq, rfl⟩ := mem_image.mp he
  obtain ⟨hg, hr⟩ := mem_rowReqs.mp hq
  obtain ⟨_, hf, hh, hlt, hle⟩ := hI v hv g hg r hr
  have hd := pref_diff G Λ v g (show (st v g r).1 ≤ (st v g r).1 + 2 ^ k by omega)
  unfold mass
  simp only at hf hh ⊢
  omega

theorem mass_le_card {k : ℕ} {st : V → ℕ → ℕ → SState} (hI : SInv G Λ s cnt k st) {v : V}
    (hv : v ∈ Λ.single) {e : Entry} (he : e ∈ entries Λ s cnt st v) :
    mass e ≤ Fintype.card V := by
  rw [(mass_eq hI hv he).1]
  exact card_le_univ _

/-- **One band decodes honestly.** -/
theorem bandProg_eval (hG : Unweighted G) {k : ℕ} {st : V → ℕ → ℕ → SState}
    (hI : SInv G Λ s cnt (k + 1) st) {v : V} (hv : v ∈ Λ.single) {ℓ : ℕ}
    {e : Entry} (he : e ∈ band Λ s cnt st v ℓ) :
    (bandProg Λ s cnt st v (2 ^ k) ℓ).eval G.cut e = (leftSet Λ (2 ^ k) e ∩ adj G v).card := by
  set E := band Λ s cnt st v ℓ
  set F := bandFamily V {e // e ∈ E} ℓ
  let x : {e // e ∈ E} → ℕ := fun e => (leftSet Λ (2 ^ k) e.1 ∩ adj G v).card
  have hEsub : ∀ e ∈ E, e ∈ entries Λ s cnt st v := fun e he => (mem_filter.mp he).1
  have hhalf : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
  have hanswer : ∀ S ∈ F.toList,
      (rectQ {v} (S.biUnion fun e => leftSet Λ (2 ^ k) e.1)).eval G.cut = measure S x := by
    intro S _
    rw [rectQ_eval hG, crossNat_singleton, biUnion_inter, card_biUnion]
    · rfl
    · intro a _ b _ hab
      have hd := entries_disjoint hI hv (hEsub a.1 a.2) (hEsub b.1 b.2)
        (fun h => hab (Subtype.ext h))
      exact disjoint_of_subset_left (inter_subset_left.trans (leftSet_subset _ hhalf _))
        (disjoint_of_subset_right (inter_subset_left.trans (leftSet_subset _ hhalf _)) hd)
    · apply disjoint_left.mpr
      intro u hu hu'
      rw [mem_singleton] at hu
      subst hu
      obtain ⟨a, _, ha⟩ := mem_biUnion.mp hu'
      exact not_mem_leftSet (hEsub a.1 a.2) _ ha
  have hbox : ∀ e, x e ≤ 2 ^ (ℓ + 1) := by
    intro e
    have hm := mass_eq hI hv (hEsub e.1 e.2)
    have hl : Nat.log 2 (mass e.1) = ℓ := (mem_filter.mp e.2).2
    have hlt : mass e.1 < 2 ^ (ℓ + 1) := by
      rw [← hl]; exact Nat.lt_pow_succ_log_self (by norm_num) _
    have hle : x e ≤ mass e.1 := by
      rw [hm.1]
      exact card_le_card (inter_subset_inter_right (leftSet_subset _ hhalf _))
    omega
  have hsig : (fun S : F => (((Comp.tabulate
      (fun S : Finset {e // e ∈ E} => rectQ {v} (S.biUnion fun e => leftSet Λ (2 ^ k) e.1))
      F.toList).eval G.cut) S.1).getD 0) = signature F x := by
    funext S
    rw [Comp.eval_tabulate, ite_true_of (mem_toList.mpr S.2), Option.getD_some,
      hanswer S.1 (mem_toList.mpr S.2)]
    rfl
  have hdec : decode (box {e // e ∈ E} (2 ^ (ℓ + 1))) F (signature F x) = some x :=
    decode_correct (bandFamily_separates V _ ℓ) (mem_box.mpr hbox)
  simp only [bandProg, Comp.eval_map]
  rw [dite_true_of he, hsig, hdec, Option.getD_some]

/-- **One depth decodes every left-child count honestly.** -/
theorem depthProg_trueLeft (hG : Unweighted G) {k : ℕ} {st : V → ℕ → ℕ → SState}
    (hI : SInv G Λ s cnt (k + 1) st) :
    TrueLeft G Λ s cnt (2 ^ k) st ((depthProg Λ s cnt st (2 ^ k)).eval G.cut) := by
  intro v hv q hq
  set e : Entry := (q.1, st v q.1 q.2)
  have he : e ∈ entries Λ s cnt st v := mem_image_of_mem _ hq
  have hband : e ∈ band Λ s cnt st v (Nat.log 2 (mass e)) := mem_filter.mpr ⟨he, rfl⟩
  have hlmax : Nat.log 2 (mass e) < bandMax V + 1 :=
    Nat.lt_succ_of_le (Nat.log_mono_right (mass_le_card hI hv he))
  simp only [depthProg, Comp.eval_map, Comp.eval_tabulate, ite_true_of (mem_toList.mpr hv),
    Option.getD_some, rowProg]
  rw [Finset.sum_eq_single (Nat.log 2 (mass e))]
  · rw [ite_true_of (mem_toList.mpr (mem_range.mpr hlmax)), Option.getD_some]
    exact bandProg_eval hG hI hv hband
  · intro ℓ hℓ hne
    rw [ite_true_of (mem_toList.mpr hℓ), Option.getD_some]
    have hnot : e ∉ band Λ s cnt st v ℓ := by
      intro h
      exact hne (mem_filter.mp h).2.symm
    simp only [bandProg, Comp.eval_map]
    rw [dite_false_of hnot]
  · intro h
    exact absurd (mem_range.mpr hlmax) h

theorem searchLoop_inv (hG : Unweighted G) :
    ∀ (k : ℕ) (st : V → ℕ → ℕ → SState), SInv G Λ s cnt k st →
      SInv G Λ s cnt 0 ((searchLoop Λ s cnt k st).eval G.cut)
  | 0, st, h => h
  | k + 1, st, h => by
      simp only [searchLoop, Comp.eval_bind]
      exact searchLoop_inv hG k _ (sInv_step h (depthProg_trueLeft hG h))

/-- **The batched rank search is honest.** -/
theorem searchProg_honest (hG : Unweighted G) (hb : 0 < Λ.b)
    (hcnt : ∀ v ∈ Λ.single, ∀ g < Λ.grp v, cnt v g = pref G Λ v g Λ.b) :
    ∀ v ∈ Λ.single, ∀ g < Λ.grp v,
      HonestRow G Λ s v g (cnt v g) ((searchProg Λ s cnt).eval G.cut v g) := by
  intro v hv g hg
  have hI := searchLoop_inv hG (Λ := Λ) (s := s) (cnt := cnt) _ _ (sInv_init hb hcnt)
  refine ⟨hcnt v hv g hg, fun r hr => ?_⟩
  obtain ⟨-, hf, hh, hlt, hle⟩ := hI v hv g hg r hr
  simp only [searchProg, Comp.eval_map, pow_zero] at hf hh ⊢
  rw [← hf, ← hh]
  exact ⟨hlt, hle⟩

end Honest

end

end CutQueryComplexity.UnitAllPairsMinCut
