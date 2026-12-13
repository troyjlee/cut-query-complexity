import CutQueryComplexity.UnitGlobalMinCut.Partition
import CutQueryComplexity.Graph.Integral

/-! # Groups, positions and rank sets (plan milestone 3, data layout)

A round orders the vertices by a fixed public injection `ord : V → ℕ`. Vertex `x` lies in group
`grp x = ⌊ord x / b⌋` at position `pos x = ord x mod b`. Routing uses only the *singleton*
vertices (`single`). `cell g lo hi` is the set of singleton vertices of group `g` with position
in `[lo, hi)`; a group therefore has at most `b` singleton vertices, at distinct positions.

For a row `v` and a group `g`, the prefix count `pref G Λ v g i = |N(v) ∩ cell g 0 i|`.
`rankSet s d = {r ∈ [1, d] : s ∣ r ∨ r = d}` is the set of requested ranks
(`s, 2s, …, ⌊d/s⌋ s, d`), and the predecessor of a requested rank is `predRank s r = s ⌊(r-1)/s⌋`
(`0` for the first one). An endpoint function `ep` is *honest* for the row (`HonestRow`) when
`d = |N(v) ∩ group g|` and every requested rank `r` has `pref (ep r) < r ≤ pref (ep r + 1)`: the
vertex at position `ep r` is the `r`-th neighbour. `HonestRow` gives strictly increasing
endpoints, an adjacent vertex in each endpoint slot, and the rank intervals
`interval r = N(v) ∩ cell g lo (ep r + 1)` (`lo` just after the previous endpoint), which
partition `N(v) ∩ group g` and have `|interval r| = r - predRank s r ≤ s`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CutQueryComplexity.UnitAllPairsMinCut

open WeightedGraph Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

theorem ite_true_of {c : Prop} [Decidable c] {α : Sort*} {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem ite_false_of {c : Prop} [Decidable c] {α : Sort*} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

theorem dite_true_of {c : Prop} [Decidable c] {α : Sort*} {a : c → α} {b : ¬ c → α} (h : c) :
    dite c a b = a h := by simp [h]

theorem dite_false_of {c : Prop} [Decidable c] {α : Sort*} {a : c → α} {b : ¬ c → α} (h : ¬ c) :
    dite c a b = b h := by simp [h]

/-- The public layout of a round. -/
structure Layout (V : Type) where
  ord : V → ℕ
  single : Finset V
  b : ℕ

namespace Layout

variable (Λ : Layout V)

def grp (v : V) : ℕ := Λ.ord v / Λ.b
def pos (v : V) : ℕ := Λ.ord v % Λ.b

/-- Singleton vertices of group `g` at positions in `[lo, hi)`. -/
def cell (g lo hi : ℕ) : Finset V :=
  Λ.single.filter fun x => Λ.grp x = g ∧ lo ≤ Λ.pos x ∧ Λ.pos x < hi

variable {Λ}

omit [Fintype V] [DecidableEq V] in
@[simp] theorem mem_cell {g lo hi : ℕ} {x : V} :
    x ∈ Λ.cell g lo hi ↔ x ∈ Λ.single ∧ Λ.grp x = g ∧ lo ≤ Λ.pos x ∧ Λ.pos x < hi := by
  simp [cell]

omit [Fintype V] [DecidableEq V] in
theorem pos_lt (hb : 0 < Λ.b) (x : V) : Λ.pos x < Λ.b := Nat.mod_lt _ hb

omit [Fintype V] [DecidableEq V] in
theorem ord_eq (x : V) : Λ.ord x = Λ.b * Λ.grp x + Λ.pos x := (Nat.div_add_mod _ _).symm

omit [Fintype V] [DecidableEq V] in
theorem eq_of_grp_pos (hinj : Function.Injective Λ.ord) {x y : V} (hg : Λ.grp x = Λ.grp y)
    (hp : Λ.pos x = Λ.pos y) : x = y := hinj (by rw [ord_eq x, ord_eq y, hg, hp])

theorem cell_of_le (hb : 0 < Λ.b) {g lo hi : ℕ} (h : Λ.b ≤ hi) :
    Λ.cell g lo hi = Λ.cell g lo Λ.b := by
  ext x
  have := pos_lt hb x
  simp only [mem_cell]
  constructor
  · rintro ⟨h1, h2, h3, _⟩; exact ⟨h1, h2, h3, this⟩
  · rintro ⟨h1, h2, h3, _⟩; exact ⟨h1, h2, h3, by omega⟩

theorem card_slot_le (hinj : Function.Injective Λ.ord) (g i : ℕ) :
    (Λ.cell g i (i + 1)).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  simp only [mem_cell] at hx hy
  exact eq_of_grp_pos hinj (hx.2.1.trans hy.2.1.symm) (by omega)

theorem cell_split {g lo mid hi : ℕ} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    Λ.cell g lo hi = Λ.cell g lo mid ∪ Λ.cell g mid hi := by
  ext x
  simp only [mem_cell, mem_union]
  constructor
  · rintro ⟨a, b, c, d⟩
    by_cases hx : Λ.pos x < mid
    · exact Or.inl ⟨a, b, c, hx⟩
    · exact Or.inr ⟨a, b, by omega, d⟩
  · rintro (⟨a, b, c, d⟩ | ⟨a, b, c, d⟩)
    · exact ⟨a, b, c, by omega⟩
    · exact ⟨a, b, by omega, d⟩

theorem cell_disjoint {g lo mid hi : ℕ} :
    Disjoint (Λ.cell g lo mid) (Λ.cell g mid hi) := by
  apply disjoint_left.mpr
  intro x hx hy
  simp only [mem_cell] at hx hy
  omega

theorem cell_mono {g lo hi lo' hi' : ℕ} (h1 : lo' ≤ lo) (h2 : hi ≤ hi') :
    Λ.cell g lo hi ⊆ Λ.cell g lo' hi' := by
  intro x hx
  simp only [mem_cell] at hx ⊢
  exact ⟨hx.1, hx.2.1, by omega, by omega⟩

end Layout

/-- The neighbours of `v`. -/
def adj (G : WeightedGraph V) (v : V) : Finset V := univ.filter fun x => 0 < G.w v x

omit [DecidableEq V] in
@[simp] theorem mem_adj {G : WeightedGraph V} {v x : V} : x ∈ adj G v ↔ 0 < G.w v x := by
  simp [adj]

/-- Prefix counts `|N(v) ∩ cell g 0 i|`. -/
def pref (G : WeightedGraph V) (Λ : Layout V) (v : V) (g i : ℕ) : ℕ :=
  (Λ.cell g 0 i ∩ adj G v).card

theorem pref_mono (G : WeightedGraph V) (Λ : Layout V) (v : V) (g : ℕ) {i j : ℕ} (h : i ≤ j) :
    pref G Λ v g i ≤ pref G Λ v g j :=
  card_le_card (inter_subset_inter_right (Λ.cell_mono le_rfl h))

theorem pref_diff (G : WeightedGraph V) (Λ : Layout V) (v : V) (g : ℕ) {i j : ℕ} (h : i ≤ j) :
    pref G Λ v g j = pref G Λ v g i + (Λ.cell g i j ∩ adj G v).card := by
  unfold pref
  rw [Λ.cell_split (Nat.zero_le i) h, union_inter_distrib_right,
    card_union_of_disjoint (disjoint_of_subset_left inter_subset_left
      (disjoint_of_subset_right inter_subset_left Λ.cell_disjoint))]

theorem pref_succ_le (G : WeightedGraph V) (Λ : Layout V) (hinj : Function.Injective Λ.ord)
    (v : V) (g i : ℕ) : pref G Λ v g (i + 1) ≤ pref G Λ v g i + 1 := by
  rw [pref_diff G Λ v g (show i ≤ i + 1 by omega)]
  have := (card_le_card (inter_subset_left (s₁ := Λ.cell g i (i + 1)) (s₂ := adj G v))).trans
    (Λ.card_slot_le hinj g i)
  omega

theorem pref_zero (G : WeightedGraph V) (Λ : Layout V) (v : V) (g : ℕ) : pref G Λ v g 0 = 0 := by
  unfold pref
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro x hx
  simp only [mem_inter, Layout.mem_cell] at hx
  omega

/-! ## Requested ranks -/

/-- The requested ranks `s, 2s, …, ⌊d/s⌋ s, d`. -/
def rankSet (s d : ℕ) : Finset ℕ := (Icc 1 d).filter fun r => s ∣ r ∨ r = d

/-- The previous requested rank, `0` for the first. -/
def predRank (s r : ℕ) : ℕ := s * ((r - 1) / s)

theorem mem_rankSet {s d r : ℕ} : r ∈ rankSet s d ↔ 1 ≤ r ∧ r ≤ d ∧ (s ∣ r ∨ r = d) := by
  simp [rankSet, and_assoc]

theorem predRank_lt {s r : ℕ} (hr : 1 ≤ r) : predRank s r < r := by
  unfold predRank
  have := Nat.mul_div_le (r - 1) s
  omega

theorem sub_predRank_le {s r : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r) : r - predRank s r ≤ s := by
  unfold predRank
  have h := Nat.lt_mul_div_succ (r - 1) (show 0 < s by omega)
  have : s * ((r - 1) / s + 1) = s * ((r - 1) / s) + s := by ring
  omega

theorem predRank_mem {s d r : ℕ} (_hs : 1 ≤ s) (hr : r ∈ rankSet s d) :
    predRank s r = 0 ∨ predRank s r ∈ rankSet s d := by
  rw [mem_rankSet] at hr ⊢
  by_cases h0 : predRank s r = 0
  · exact Or.inl h0
  · right
    have hlt := predRank_lt (s := s) hr.1
    exact ⟨by omega, by omega, Or.inl (Dvd.intro _ rfl)⟩

/-- No requested rank lies strictly between a requested rank and its predecessor. -/
theorem le_predRank {s d r r' : ℕ} (_hs : 1 ≤ s) (hr : r ∈ rankSet s d) (hr' : r' ∈ rankSet s d)
    (h : r < r') : r ≤ predRank s r' := by
  rw [mem_rankSet] at hr hr'
  rcases hr.2.2 with ⟨k, rfl⟩ | rfl
  · unfold predRank
    have : k ≤ (r' - 1) / s := by
      apply (Nat.le_div_iff_mul_le (by omega)).mpr
      rw [mul_comm]; omega
    exact Nat.mul_le_mul_left s this
  · omega

theorem top_mem_rankSet {s d : ℕ} (hd : 1 ≤ d) : d ∈ rankSet s d :=
  mem_rankSet.mpr ⟨hd, le_rfl, Or.inr rfl⟩

theorem card_rankSet_le (s d : ℕ) (hs : 1 ≤ s) : (rankSet s d).card ≤ d / s + 1 := by
  have hsub : rankSet s d ⊆ insert d ((Icc 1 (d / s)).image (fun k => s * k)) := by
    intro r hr
    rw [mem_rankSet] at hr
    rcases hr.2.2 with ⟨k, rfl⟩ | rfl
    · apply mem_insert_of_mem
      refine mem_image.mpr ⟨k, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos k with h | h
        · subst h; simp at hr
        · exact h
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hr.2.1)
    · exact mem_insert_self _ _
  calc (rankSet s d).card ≤ (insert d ((Icc 1 (d / s)).image (fun k => s * k))).card :=
        card_le_card hsub
    _ ≤ ((Icc 1 (d / s)).image (fun k => s * k)).card + 1 := card_insert_le _ _
    _ ≤ (Icc 1 (d / s)).card + 1 := Nat.add_le_add_right card_image_le _
    _ = d / s + 1 := by simp

/-! ## Honest endpoints -/

/-- The row count and the endpoints of row `v` in group `g` are honest. -/
def HonestRow (G : WeightedGraph V) (Λ : Layout V) (s : ℕ) (v : V) (g d : ℕ)
    (ep : ℕ → ℕ) : Prop :=
  d = pref G Λ v g Λ.b ∧
    ∀ r ∈ rankSet s d, pref G Λ v g (ep r) < r ∧ r ≤ pref G Λ v g (ep r + 1)

section Honest

variable {G : WeightedGraph V} {Λ : Layout V} {s : ℕ} {v : V} {g d : ℕ} {ep : ℕ → ℕ}

theorem HonestRow.pref_ep (hinj : Function.Injective Λ.ord) (h : HonestRow G Λ s v g d ep)
    {r : ℕ} (hr : r ∈ rankSet s d) :
    pref G Λ v g (ep r + 1) = r ∧ pref G Λ v g (ep r) + 1 = r := by
  have h1 := h.2 r hr
  have h2 := pref_succ_le G Λ hinj v g (ep r)
  omega

theorem HonestRow.ep_lt (hb : 0 < Λ.b) (h : HonestRow G Λ s v g d ep) {r : ℕ}
    (hr : r ∈ rankSet s d) : ep r < Λ.b := by
  by_contra hc
  push Not at hc
  have h1 := (h.2 r hr).1
  have h2 : pref G Λ v g (ep r) = pref G Λ v g Λ.b := by
    unfold pref; rw [Λ.cell_of_le hb hc]
  have h3 := (mem_rankSet.mp hr).2.1
  rw [h.1] at h3
  omega

theorem HonestRow.ep_strictMono (hinj : Function.Injective Λ.ord) (h : HonestRow G Λ s v g d ep)
    {r r' : ℕ} (hr : r ∈ rankSet s d) (hr' : r' ∈ rankSet s d) (hlt : r < r') : ep r < ep r' := by
  by_contra hc
  push Not at hc
  have h1 := (h.pref_ep hinj hr).1
  have h2 := (h.pref_ep hinj hr').1
  have h3 := pref_mono G Λ v g (show ep r' + 1 ≤ ep r + 1 by omega)
  omega

theorem HonestRow.ep_injOn (hinj : Function.Injective Λ.ord) (h : HonestRow G Λ s v g d ep)
    {r r' : ℕ} (hr : r ∈ rankSet s d) (hr' : r' ∈ rankSet s d) (he : ep r = ep r') : r = r' := by
  rcases lt_trichotomy r r' with hlt | heq | hgt
  · exact absurd he (h.ep_strictMono hinj hr hr' hlt).ne
  · exact heq
  · exact absurd he (h.ep_strictMono hinj hr' hr hgt).ne'

/-- The slot of an endpoint holds exactly one vertex, a neighbour of `v`. -/
theorem HonestRow.slot_eq (hinj : Function.Injective Λ.ord) (h : HonestRow G Λ s v g d ep)
    {r : ℕ} (hr : r ∈ rankSet s d) :
    ∃ a, Λ.cell g (ep r) (ep r + 1) = {a} ∧ 0 < G.w v a := by
  have hp := h.pref_ep hinj hr
  have hd := pref_diff G Λ v g (show ep r ≤ ep r + 1 by omega)
  have hc1 : (Λ.cell g (ep r) (ep r + 1) ∩ adj G v).card = 1 := by omega
  obtain ⟨a, ha⟩ := card_eq_one.mp hc1
  have haS : a ∈ Λ.cell g (ep r) (ep r + 1) ∩ adj G v := by rw [ha]; exact mem_singleton_self a
  refine ⟨a, ?_, mem_adj.mp (mem_inter.mp haS).2⟩
  apply eq_singleton_iff_unique_mem.mpr
  refine ⟨(mem_inter.mp haS).1, fun x hx => ?_⟩
  exact card_le_one.mp (Λ.card_slot_le hinj g (ep r)) x hx a (mem_inter.mp haS).1

/-- The start of the rank interval of `r`: just after the previous endpoint. -/
def intervalLo (s : ℕ) (ep : ℕ → ℕ) (r : ℕ) : ℕ :=
  if predRank s r = 0 then 0 else ep (predRank s r) + 1

/-- The neighbours routed through the endpoint of `r`. -/
def rankInterval (G : WeightedGraph V) (Λ : Layout V) (s : ℕ) (v : V) (g : ℕ) (ep : ℕ → ℕ)
    (r : ℕ) : Finset V :=
  Λ.cell g (intervalLo s ep r) (ep r + 1) ∩ adj G v

theorem HonestRow.pref_intervalLo (hs : 1 ≤ s) (hinj : Function.Injective Λ.ord)
    (h : HonestRow G Λ s v g d ep) {r : ℕ} (hr : r ∈ rankSet s d) :
    pref G Λ v g (intervalLo s ep r) = predRank s r := by
  unfold intervalLo
  split_ifs with h0
  · rw [h0, pref_zero]
  · rcases predRank_mem hs hr with h' | h'
    · exact absurd h' h0
    · exact (h.pref_ep hinj h').1

theorem HonestRow.intervalLo_le (hs : 1 ≤ s) (hinj : Function.Injective Λ.ord)
    (h : HonestRow G Λ s v g d ep) {r : ℕ} (hr : r ∈ rankSet s d) :
    intervalLo s ep r ≤ ep r + 1 := by
  unfold intervalLo
  split_ifs with h0
  · omega
  · rcases predRank_mem hs hr with h' | h'
    · exact absurd h' h0
    · have := h.ep_strictMono hinj h' hr (predRank_lt (mem_rankSet.mp hr).1)
      omega

theorem HonestRow.card_rankInterval (hs : 1 ≤ s) (hinj : Function.Injective Λ.ord)
    (h : HonestRow G Λ s v g d ep) {r : ℕ} (hr : r ∈ rankSet s d) :
    (rankInterval G Λ s v g ep r).card = r - predRank s r := by
  have hd := pref_diff G Λ v g (h.intervalLo_le hs hinj hr)
  rw [(h.pref_ep hinj hr).1, h.pref_intervalLo hs hinj hr] at hd
  unfold rankInterval
  omega

theorem HonestRow.rankInterval_disjoint (hs : 1 ≤ s) (hinj : Function.Injective Λ.ord)
    (h : HonestRow G Λ s v g d ep) {r r' : ℕ} (hr : r ∈ rankSet s d) (hr' : r' ∈ rankSet s d)
    (hne : r ≠ r') : Disjoint (rankInterval G Λ s v g ep r) (rankInterval G Λ s v g ep r') := by
  wlog hlt : r < r' generalizing r r'
  · exact (this hr' hr (Ne.symm hne) (by omega)).symm
  apply disjoint_left.mpr
  intro x hx hx'
  simp only [rankInterval, mem_inter, Layout.mem_cell] at hx hx'
  have hle := le_predRank hs hr hr' hlt
  have hp0 : predRank s r' ≠ 0 := by have := (mem_rankSet.mp hr).1; omega
  have hlo : intervalLo s ep r' = ep (predRank s r') + 1 := by simp [intervalLo, hp0]
  rcases predRank_mem hs hr' with h' | h'
  · exact hp0 h'
  have hmono : ep r ≤ ep (predRank s r') := by
    rcases Nat.lt_or_eq_of_le hle with hl | he
    · exact (h.ep_strictMono hinj hr h' hl).le
    · rw [he]
  omega

/-- Every neighbour of `v` in group `g` lies in some rank interval. -/
theorem HonestRow.mem_some_rankInterval (hs : 1 ≤ s) (hb : 0 < Λ.b)
    (hinj : Function.Injective Λ.ord) (h : HonestRow G Λ s v g d ep) {u : V}
    (hu : u ∈ Λ.cell g 0 Λ.b ∩ adj G v) :
    ∃ r ∈ rankSet s d, u ∈ rankInterval G Λ s v g ep r := by
  have huc := mem_inter.mp hu
  simp only [Layout.mem_cell] at huc
  have hd1 : 1 ≤ d := by
    rw [h.1]; unfold pref; exact card_pos.mpr ⟨u, hu⟩
  -- the position of `u` is at most the last endpoint
  have hlast : Λ.pos u ≤ ep d := by
    by_contra hc
    push Not at hc
    have h1 := (h.pref_ep hinj (top_mem_rankSet hd1)).1
    have h2 := pref_diff G Λ v g (show ep d + 1 ≤ Λ.pos u + 1 by omega)
    have h3 : u ∈ Λ.cell g (ep d + 1) (Λ.pos u + 1) ∩ adj G v := by
      simp only [mem_inter, Layout.mem_cell]
      exact ⟨⟨huc.1.1, huc.1.2.1, by omega, by omega⟩, huc.2⟩
    have h4 := card_pos.mpr ⟨u, h3⟩
    have h5 := pref_mono G Λ v g (show Λ.pos u + 1 ≤ Λ.b by have := Λ.pos_lt hb u; omega)
    rw [← h.1] at h5
    omega
  let C := (rankSet s d).filter fun r => Λ.pos u ≤ ep r
  have hC : C.Nonempty := ⟨d, mem_filter.mpr ⟨top_mem_rankSet hd1, hlast⟩⟩
  let r := C.min' hC
  have hrC : r ∈ C := C.min'_mem hC
  have hr := (mem_filter.mp hrC).1
  refine ⟨r, hr, ?_⟩
  simp only [rankInterval, mem_inter, Layout.mem_cell]
  refine ⟨⟨huc.1.1, huc.1.2.1, ?_, by have := (mem_filter.mp hrC).2; omega⟩, huc.2⟩
  unfold intervalLo
  split_ifs with h0
  · omega
  · rcases predRank_mem hs hr with h' | h'
    · exact absurd h' h0
    · by_contra hc
      push Not at hc
      have hmem : predRank s r ∈ C := mem_filter.mpr ⟨h', by omega⟩
      have := C.min'_le _ hmem
      have := predRank_lt (s := s) (mem_rankSet.mp hr).1
      omega

theorem HonestRow.rankInterval_subset {r : ℕ} :
    rankInterval G Λ s v g ep r ⊆ Λ.cell g 0 Λ.b ∩ adj G v ∨ ¬ ep r + 1 ≤ Λ.b := by
  by_cases hle : ep r + 1 ≤ Λ.b
  · left
    exact inter_subset_inter_right (Λ.cell_mono (Nat.zero_le _) hle)
  · exact Or.inr hle

/-- The rank intervals partition the neighbours of `v` in group `g`. -/
theorem HonestRow.biUnion_rankInterval (hs : 1 ≤ s) (hb : 0 < Λ.b)
    (hinj : Function.Injective Λ.ord) (h : HonestRow G Λ s v g d ep) :
    (rankSet s d).biUnion (rankInterval G Λ s v g ep) = Λ.cell g 0 Λ.b ∩ adj G v := by
  ext u
  constructor
  · intro hu
    obtain ⟨r, hr, hur⟩ := mem_biUnion.mp hu
    have hlt := h.ep_lt hb hr
    exact inter_subset_inter_right (Λ.cell_mono (Nat.zero_le _) (by omega)) hur
  · intro hu
    obtain ⟨r, hr, hur⟩ := h.mem_some_rankInterval hs hb hinj hu
    exact mem_biUnion.mpr ⟨r, hr, hur⟩

end Honest

end

end CutQueryComplexity.UnitAllPairsMinCut
