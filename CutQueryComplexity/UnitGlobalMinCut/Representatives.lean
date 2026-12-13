import CutQueryComplexity.UnitGlobalMinCut.Partition
import CutQueryComplexity.Discovery.Centers
import CutQueryComplexity.Search.Combinators
import CutQueryComplexity.TwoRespecting.ProgInterface

/-! # Selecting representatives with cut queries (plan milestone 3)

Rows are the vertices of singleton blocks; each row `v` has a public quota `2^(e v)` computed from
its degree. A selection loop keeps a set `C` of selected original vertices and, for every row,
the selected neighbours assigned to it. A row is *active* while it has fewer assignments than its
quota.

One step (`selStep`): on the unselected vertices, the score of `u` is
`σ(u) = Σ_{v active} G_vu / 2^(e v)`. The total score of a candidate set `X` is a combination of
one overlapping adjacency rectangle per dyadic quota class (`groupTotal`, six queries per class,
`Discovery.overlapMass_spec` with the cached degrees); `Discovery.avgSearch` finds an unselected
vertex of at least average score. Then `AllPairs.recoverRows` lists its active neighbours, and the
vertex is assigned to every one of them. The program reads only answers and public data.

Proof (`select_spec`, for a simple graph): with the potential
`Φ = Σ_{v active} (2^(e v) − j_v) / 2^(e v)`, every active row has counted all its selected
neighbours, so the unselected scores sum to at least `s Φ` when `s 2^(e v) ≤ d(v)`; the step lowers
`Φ` by exactly the chosen score, hence by the factor `1 − s/n`. Since `Φ ≤ n` initially and
`Φ ≥ 2^{-m}` while a row is active, `2 L (⌊n/s⌋ + 1)` steps (`selFuel`) finish every row.
Each step costs `6 (m + 1)²` queries for the search and `3 (m + 1)` per listed neighbour plus one
empty search, with `m = ⌈log₂ n⌉`.
-/

set_option autoImplicit false

namespace CutQueryComplexity.UnitGlobalMinCut

open WeightedGraph Finset AllPairsAudit AllPairs Search Search.Comp Discovery GHReduction
  BoundedFlowMinCut
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Rectangle sums -/

omit [Fintype V] [DecidableEq V] in
theorem subtract_zero (G : WeightedGraph V) : G.subtract 0 = G := by
  ext u v
  simp [subtract, G.nonneg u v]

/-- The ordered adjacency count `Σ_{u ∈ A} Σ_{v ∈ X} G_uv` of two possibly overlapping sets,
from the degree table and six cut queries. -/
def rect (deg : V → ℝ) (A X : Finset V) : Comp (Finset V) ℝ ℝ := overlapMass deg 0 A X

theorem rect_spec (G : WeightedGraph V) {deg : V → ℝ} (hdeg : ∀ v, deg v = G.degree v)
    (A X : Finset V) :
    (rect deg A X).eval G.cut = G.cross A X ∧ (rect deg A X).cost G.cut = 6 := by
  have h := overlapMass_spec G 0 (fun u v => by simp [G.nonneg u v]) (r := deg)
    (fun v => by rw [subtract_zero, hdeg]) A X
  rwa [subtract_zero] at h

/-- The sum of a list of real-valued computations. -/
def sumList {β : Type} (f : β → Comp (Finset V) ℝ ℝ) (L : List β) : Comp (Finset V) ℝ ℝ :=
  (mapList f L).map List.sum

omit [Fintype V] [DecidableEq V] in
@[simp] theorem sumList_eval {β : Type} (o : Finset V → ℝ) (f : β → Comp (Finset V) ℝ ℝ)
    (L : List β) : (sumList f L).eval o = (L.map fun b => (f b).eval o).sum := by
  simp [sumList]

omit [Fintype V] [DecidableEq V] in
@[simp] theorem sumList_cost {β : Type} (o : Finset V → ℝ) (f : β → Comp (Finset V) ℝ ℝ)
    (L : List β) : (sumList f L).cost o = (L.map fun b => (f b).cost o).sum := by
  simp [sumList]

/-! ## Actual cost of row recovery -/

/-- Each search in `recoverRows` either removes one positive entry or one row, so the actual cost
on a graph is at most the row work times the cost of one search. -/
theorem recoverRows_cost (G : WeightedGraph V) (k : ℕ) (hn : Fintype.card V ≤ 2 ^ k)
    (fuel : ℕ) (xs : List (V × Finset V)) (hfuel : rowWork G xs ≤ fuel) :
    (recoverRows k fuel xs).cost G.cut ≤ rowWork G xs * ((k + 1) * 3) := by
  induction fuel generalizing xs with
  | zero =>
      cases xs with
      | nil => simp [recoverRows, DTree.cost]
      | cons a xs =>
          rcases a with ⟨u, T⟩
          simp only [rowWork] at hfuel
          omega
  | succ fuel ih =>
      cases xs with
      | nil => simp [recoverRows, DTree.cost]
      | cons a xs =>
          rcases a with ⟨u, T⟩
          have hsearch := findNeighbor_correct G k u T hn
          have hfc : (findNeighbor k u T).cost G.cut ≤ (k + 1) * 3 := DTree.cost_le _ _
          simp only [recoverRows, DTree.cost, DTree.run_cast, DTree.run_bind]
          cases hanswer : (findNeighbor k u T).eval G.cut with
          | none =>
              simp only [hanswer, PositiveResult] at hsearch
              have hz : rowSupport G u T = ∅ := by
                apply Finset.eq_empty_iff_forall_notMem.mpr
                intro v hv
                obtain ⟨hvT, hpos⟩ := mem_filter.mp hv
                have hzero := hsearch v (mem_univ v)
                simp only [restrictWeight, hvT, ↓reduceIte] at hzero
                linarith
              have hsmall : rowWork G xs ≤ fuel := by
                simp only [rowWork, hz, card_empty] at hfuel
                omega
              have h := ih xs hsmall
              simp only [DTree.cost] at h hfc
              simp only [rowWork, hz, card_empty]
              nlinarith
          | some v =>
              simp only [hanswer, PositiveResult] at hsearch
              have hv := (restrictWeight_pos (G.w u) T v).mp hsearch.2
              have hs : v ∈ rowSupport G u T := mem_filter.mpr hv
              have hw := rowWork_erase G u v T xs hs
              have hsmall : rowWork G ((u, T.erase v) :: xs) ≤ fuel := by omega
              have h := ih _ hsmall
              simp only [DTree.cost, DTree.run_map] at h hfc ⊢
              rw [hw]
              nlinarith

/-! ## Quotas -/

/-- The quota exponent: `2 ^ quotaExp b d` is the largest power of two at most `max 1 ⌊d/b⌋`. -/
def quotaExp (b d : ℕ) : ℕ := Nat.log 2 (max 1 (d / b))

theorem pow_quotaExp_le (b d : ℕ) : 2 ^ quotaExp b d ≤ max 1 (d / b) :=
  Nat.pow_log_le_self 2 (by positivity)

theorem lt_pow_quotaExp (b d : ℕ) : max 1 (d / b) < 2 ^ (quotaExp b d + 1) :=
  Nat.lt_pow_succ_log_self (by norm_num) _

theorem quotaExp_le {b d m : ℕ} (h : max 1 (d / b) < 2 ^ (m + 1)) : quotaExp b d ≤ m :=
  Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by positivity) h)

/-- `s 2^e ≤ d` when `s ≤ b` and `s ≤ d`. -/
theorem quota_lower {s b d : ℕ} (hsb : s ≤ b) (hsd : s ≤ d) : s * 2 ^ quotaExp b d ≤ d := by
  have h := pow_quotaExp_le b d
  rcases Nat.eq_zero_or_pos (d / b) with h0 | hpos
  · rw [h0] at h
    simp only [zero_le, max_eq_left] at h
    calc s * 2 ^ quotaExp b d ≤ s * 1 := Nat.mul_le_mul_left _ h
      _ ≤ d := by omega
  · rw [max_eq_right hpos] at h
    calc s * 2 ^ quotaExp b d ≤ b * (d / b) := Nat.mul_le_mul hsb h
      _ ≤ d := Nat.mul_div_le d b

/-- `d < 2 b 2^e` when `b ≥ 1`. -/
theorem quota_upper {b d : ℕ} (hb : 1 ≤ b) : d < 2 * b * 2 ^ quotaExp b d := by
  have h := lt_pow_quotaExp b d
  have h1 : d / b + 1 ≤ 2 ^ (quotaExp b d + 1) :=
    Nat.succ_le_of_lt (lt_of_le_of_lt (le_max_right 1 (d / b)) h)
  have h2 : d < b * (d / b + 1) := by
    have := Nat.lt_mul_div_succ d (show 0 < b by omega)
    linarith [Nat.mul_comm b (d / b + 1)]
  calc d < b * (d / b + 1) := h2
    _ ≤ b * 2 ^ (quotaExp b d + 1) := Nat.mul_le_mul_left _ h1
    _ = 2 * b * 2 ^ quotaExp b d := by rw [pow_succ]; ring

theorem pow_quotaExp_le_add (b d : ℕ) : 2 ^ quotaExp b d ≤ 1 + d / b :=
  (pow_quotaExp_le b d).trans (max_le (Nat.le_add_right 1 _) (Nat.le_add_left _ 1))

/-! ## The selection loop -/

/-- The selected vertices and the neighbours assigned to every vertex. -/
structure SelState (V : Type) where
  C : Finset V
  asg : V → Finset V

/-- Rows with fewer assignments than their quota. -/
def activeRows (rows : Finset V) (e : V → ℕ) (st : SelState V) : Finset V :=
  rows.filter fun v => (st.asg v).card < 2 ^ e v

/-- Select `u` and assign it to every vertex of `N`. -/
def assign (st : SelState V) (u : V) (N : Finset V) : SelState V :=
  ⟨insert u st.C, fun v => if v ∈ N then insert u (st.asg v) else st.asg v⟩

/-- The total score of `X`: one rectangle per quota class `j ≤ m`, weighted by `2^{-j}`. -/
def groupTotal (deg : V → ℝ) (A : Finset V) (e : V → ℕ) (m : ℕ) (X : Finset V) :
    Comp (Finset V) ℝ ℝ :=
  sumList (fun j => (rect deg (A.filter fun v => e v = j) X).map (· / 2 ^ j))
    (range (m + 1)).toList

/-- **One selection step.** -/
def selStep (deg : V → ℝ) (rows : Finset V) (e : V → ℕ) (m : ℕ) (st : SelState V) :
    Prog (Finset V) ℝ (SelState V) :=
  if h : (activeRows rows e st).Nonempty ∧ (st.C)ᶜ.toList ≠ [] then
    (groupTotal deg (activeRows rows e st) e m (st.C)ᶜ).toProg.bind fun tot =>
      (avgSearch (groupTotal deg (activeRows rows e st) e m) ((st.C)ᶜ.toList.head h.2)
        (st.C)ᶜ.toList tot).toProg.bind fun u =>
        (liftDTree (recoverRows (searchDepth V) (Fintype.card V + 1)
          [(u, activeRows rows e st)])).map fun E =>
          assign st u ((activeRows rows e st).filter fun v => (u, v) ∈ E)
  else Prog.pure st

/-- **The selection loop**, with public fuel. -/
def selLoop (deg : V → ℝ) (rows : Finset V) (e : V → ℕ) (m : ℕ) :
    ℕ → SelState V → Prog (Finset V) ℝ (SelState V)
  | 0, st => Prog.pure st
  | f + 1, st => (selStep deg rows e m st).bind fun st' => selLoop deg rows e m f st'

/-- The empty initial state. -/
def selInit : SelState V := ⟨∅, fun _ => ∅⟩

/-! ## The invariant and the potential -/

/-- The invariant of honest runs: assignments are selected neighbours, within the quota, and an
active row has been assigned every selected neighbour. -/
structure SelInv (G : WeightedGraph V) (rows : Finset V) (e : V → ℕ) (st : SelState V) :
    Prop where
  sub : ∀ v ∈ rows, st.asg v ⊆ st.C ∩ nbrs G v
  le : ∀ v ∈ rows, (st.asg v).card ≤ 2 ^ e v
  full : ∀ v ∈ rows, (st.asg v).card < 2 ^ e v → st.asg v = st.C ∩ nbrs G v

theorem selInv_init (G : WeightedGraph V) (rows : Finset V) (e : V → ℕ) :
    SelInv G rows e selInit :=
  ⟨fun _ _ => by simp [selInit], fun _ _ => by simp [selInit], fun _ _ _ => by simp [selInit]⟩

/-- The potential `Φ = Σ_{v active} (2^(e v) − j_v) / 2^(e v)`. -/
def selPhi (rows : Finset V) (e : V → ℕ) (st : SelState V) : ℝ :=
  ∑ v ∈ activeRows rows e st, ((2 : ℝ) ^ e v - (st.asg v).card) / 2 ^ e v

/-- The score `σ(u) = Σ_{v ∈ A} G_vu / 2^(e v)`. -/
def selScore (G : WeightedGraph V) (A : Finset V) (e : V → ℕ) (u : V) : ℝ :=
  ∑ v ∈ A, G.w v u / 2 ^ e v

/-- The active neighbours of `u`. -/
def activeNbrs (G : WeightedGraph V) (rows : Finset V) (e : V → ℕ) (st : SelState V) (u : V) :
    Finset V :=
  (activeRows rows e st).filter fun v => 0 < G.w u v

variable {G : WeightedGraph V} {rows : Finset V} {e : V → ℕ} {st : SelState V}

omit [Fintype V] [DecidableEq V] in
theorem mem_activeRows {v : V} :
    v ∈ activeRows rows e st ↔ v ∈ rows ∧ (st.asg v).card < 2 ^ e v := mem_filter

theorem assign_inv (hI : SelInv G rows e st) {u : V} (hu : u ∉ st.C) :
    SelInv G rows e (assign st u (activeNbrs G rows e st u)) := by
  have hins : ∀ v ∈ rows, st.asg v ⊆ insert u st.C ∩ nbrs G v := fun v hv x hx => by
    have := hI.sub v hv hx
    exact mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp this).1, (mem_inter.mp this).2⟩
  constructor
  · intro v hv
    simp only [assign]
    split_ifs with h
    · obtain ⟨-, hpos⟩ := mem_filter.mp h
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_inter.mpr ⟨mem_insert_self _ _, (mem_nbrs G v x).mpr (by rwa [G.symm])⟩
      · exact hins v hv hx
    · exact hins v hv
  · intro v hv
    simp only [assign]
    split_ifs with h
    · have hvA := (mem_activeRows.mp (mem_filter.mp h).1).2
      exact (card_insert_le _ _).trans (by omega)
    · exact hI.le v hv
  · intro v hv hlt
    simp only [assign] at hlt ⊢
    by_cases h : v ∈ activeNbrs G rows e st u
    · simp only [h, ↓reduceIte] at hlt ⊢
      obtain ⟨hvA, hpos⟩ := mem_filter.mp h
      rw [hI.full v hv (mem_activeRows.mp hvA).2]
      have hun : u ∈ nbrs G v := (mem_nbrs G v u).mpr (by rwa [G.symm])
      ext x
      simp only [mem_insert, mem_inter]
      constructor
      · rintro (rfl | ⟨hx, hn⟩)
        · exact ⟨Or.inl rfl, hun⟩
        · exact ⟨Or.inr hx, hn⟩
      · rintro ⟨rfl | hx, hn⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hn⟩
    · simp only [h, ↓reduceIte] at hlt ⊢
      have hfull := hI.full v hv hlt
      have hvA : v ∈ activeRows rows e st := mem_activeRows.mpr ⟨hv, hlt⟩
      have hun : u ∉ nbrs G v := by
        intro hn
        apply h
        refine mem_filter.mpr ⟨hvA, ?_⟩
        rw [G.symm]
        exact (mem_nbrs G v u).mp hn
      rw [hfull]
      ext x
      simp only [mem_insert, mem_inter]
      constructor
      · rintro ⟨hx, hn⟩
        exact ⟨Or.inr hx, hn⟩
      · rintro ⟨rfl | hx, hn⟩
        · exact (hun hn).elim
        · exact ⟨hx, hn⟩

theorem not_mem_asg (hI : SelInv G rows e st) {u v : V} (hu : u ∉ st.C) (hv : v ∈ rows) :
    u ∉ st.asg v := fun h => hu (mem_inter.mp (hI.sub v hv h)).1

/-- **The step lowers the potential by exactly the score.** -/
theorem phi_assign (hG : Unweighted G) (hI : SelInv G rows e st) {u : V} (hu : u ∉ st.C) :
    selPhi rows e (assign st u (activeNbrs G rows e st u)) =
      selPhi rows e st - selScore G (activeRows rows e st) e u := by
  have hI' := assign_inv hI hu
  set st' := assign st u (activeNbrs G rows e st u)
  set A := activeRows rows e st
  have hsub : activeRows rows e st' ⊆ A := by
    intro v hv
    obtain ⟨hvr, hlt⟩ := mem_activeRows.mp hv
    refine mem_activeRows.mpr ⟨hvr, lt_of_le_of_lt ?_ hlt⟩
    simp only [st', assign]
    split_ifs
    · exact card_le_card (subset_insert _ _)
    · exact le_rfl
  have hext : selPhi rows e st' =
      ∑ v ∈ A, ((2 : ℝ) ^ e v - (st'.asg v).card) / 2 ^ e v := by
    apply sum_subset hsub
    intro v hvA hv'
    have hvr := (mem_activeRows.mp hvA).1
    have hle := hI'.le v hvr
    have hnlt : ¬ (st'.asg v).card < 2 ^ e v := fun h => hv' (mem_activeRows.mpr ⟨hvr, h⟩)
    have heq : (st'.asg v).card = 2 ^ e v := by omega
    rw [heq]
    push_cast
    simp
  rw [hext, selPhi, selScore, ← sum_sub_distrib]
  apply sum_congr rfl
  intro v hvA
  have hvr := (mem_activeRows.mp hvA).1
  have hnot := not_mem_asg hI hu hvr
  have hpow : (0 : ℝ) < 2 ^ e v := by positivity
  rw [div_sub_div_same]
  congr 1
  by_cases hpos : 0 < G.w u v
  · have hmem : v ∈ activeNbrs G rows e st u := mem_filter.mpr ⟨hvA, hpos⟩
    simp only [st', assign, hmem, ↓reduceIte]
    rw [card_insert_of_notMem hnot]
    have h1 : G.w v u = 1 := by
      rw [G.symm]; rcases hG u v with h | h
      · rw [h] at hpos; exact (lt_irrefl _ hpos).elim
      · exact h
    rw [h1]; push_cast; ring
  · have hmem : v ∉ activeNbrs G rows e st u := fun h => hpos (mem_filter.mp h).2
    simp only [st', assign, hmem, ↓reduceIte]
    have h0 : G.w v u = 0 := by
      rw [G.symm]; rcases hG u v with h | h
      · exact h
      · rw [h] at hpos; exact (hpos one_pos).elim
    rw [h0]; ring

omit [Fintype V] [DecidableEq V] in
theorem selPhi_nonneg : 0 ≤ selPhi rows e st :=
  sum_nonneg fun v hv => by
    have := (mem_activeRows.mp hv).2
    have h : ((st.asg v).card : ℝ) ≤ 2 ^ e v := by exact_mod_cast this.le
    apply div_nonneg (by linarith) (by positivity)

/-- **Total score.** Every active row has counted all its selected neighbours, so the unselected
scores add up to at least `s Φ`. -/
theorem score_total (hG : Unweighted G) (hI : SelInv G rows e st) {s : ℕ} (hs : 1 ≤ s)
    (hquota : ∀ v ∈ rows, s * 2 ^ e v ≤ natDegree G v) :
    (s : ℝ) * selPhi rows e st ≤ ∑ x ∈ (st.C)ᶜ, selScore G (activeRows rows e st) e x := by
  unfold selScore selPhi
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro v hvA
  obtain ⟨hvr, hlt⟩ := mem_activeRows.mp hvA
  rw [← sum_div]
  have hpow : (0 : ℝ) < 2 ^ e v := by positivity
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right ?_ hpow.le
  have hsplit := sum_add_sum_compl st.C (fun x => G.w v x)
  have hC : (∑ x ∈ st.C, G.w v x) = (st.asg v).card := by
    rw [unit_sum_eq_card hG, hI.full v hvr hlt, inter_comm]
  have hdeg : (∑ x, G.w v x) = natDegree G v := degree_eq_natDegree hG v
  have hq : ((s * 2 ^ e v : ℕ) : ℝ) ≤ natDegree G v := by exact_mod_cast hquota v hvr
  push_cast at hq
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hj : (0 : ℝ) ≤ (st.asg v).card := Nat.cast_nonneg _
  nlinarith

/-- An active row has an unselected neighbour. -/
theorem compl_nonempty (hI : SelInv G rows e st) {s : ℕ} (hs : 1 ≤ s)
    (hquota : ∀ v ∈ rows, s * 2 ^ e v ≤ natDegree G v) (hA : (activeRows rows e st).Nonempty) :
    (st.C)ᶜ.Nonempty := by
  obtain ⟨v, hvA⟩ := hA
  obtain ⟨hvr, hlt⟩ := mem_activeRows.mp hvA
  have hfull := hI.full v hvr hlt
  have hcard : (st.C ∩ nbrs G v).card < (nbrs G v).card := by
    rw [← hfull]
    calc (st.asg v).card < 2 ^ e v := hlt
      _ ≤ s * 2 ^ e v := Nat.le_mul_of_pos_left _ hs
      _ ≤ natDegree G v := hquota v hvr
  by_contra hne
  rw [not_nonempty_iff_eq_empty, compl_eq_empty_iff] at hne
  rw [hne, univ_inter] at hcard
  exact lt_irrefl _ hcard

omit [Fintype V] [DecidableEq V] in
theorem selPhi_le_card : selPhi rows e st ≤ rows.card := by
  calc selPhi rows e st ≤ ∑ _v ∈ activeRows rows e st, (1 : ℝ) := by
        apply sum_le_sum
        intro v hv
        have hpow : (0 : ℝ) < 2 ^ e v := by positivity
        rw [div_le_one hpow]
        have : (0 : ℝ) ≤ (st.asg v).card := Nat.cast_nonneg _
        linarith
    _ = (activeRows rows e st).card := by simp
    _ ≤ rows.card := by exact_mod_cast card_filter_le _ _

omit [Fintype V] [DecidableEq V] in
theorem selPhi_ge {m : ℕ} (he : ∀ v ∈ rows, e v ≤ m)
    (hA : (activeRows rows e st).Nonempty) : 1 / (2 : ℝ) ^ m ≤ selPhi rows e st := by
  obtain ⟨v, hvA⟩ := hA
  obtain ⟨hvr, hlt⟩ := mem_activeRows.mp hvA
  have hpow : (0 : ℝ) < 2 ^ e v := by positivity
  have hterm : 1 / (2 : ℝ) ^ m ≤ ((2 : ℝ) ^ e v - (st.asg v).card) / 2 ^ e v := by
    have h1 : ((st.asg v).card : ℝ) + 1 ≤ 2 ^ e v := by exact_mod_cast hlt
    have h2 : (2 : ℝ) ^ e v ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (he v hvr)
    rw [div_le_div_iff₀ (by positivity) hpow]
    nlinarith
  refine hterm.trans (single_le_sum (f := fun v => ((2 : ℝ) ^ e v - (st.asg v).card) / 2 ^ e v)
    (fun x hx => ?_) hvA)
  have := (mem_activeRows.mp hx).2
  have h : ((st.asg x).card : ℝ) ≤ 2 ^ e x := by exact_mod_cast this.le
  exact div_nonneg (by linarith) (by positivity)

/-! ## One step on an honest oracle -/

/-- The search cost of one step: the total and the average search, `6 (m + 1)²` with
`m = ⌈log₂ n⌉`. -/
def selCost (V : Type) [Fintype V] : ℕ := 6 * (searchDepth V + 1) ^ 2

/-- The cost of one neighbour search, `3 (m + 1)`. -/
def recCost (V : Type) [Fintype V] : ℕ := 3 * (searchDepth V + 1)

/-- The group total evaluates the total score of `X` in `6 (m + 1)` queries. -/
theorem groupTotal_spec (G : WeightedGraph V) {deg : V → ℝ} (hdeg : ∀ v, deg v = G.degree v)
    {A : Finset V} {e : V → ℕ} {m : ℕ} (he : ∀ v ∈ A, e v ≤ m) (X : Finset V) :
    (groupTotal deg A e m X).eval G.cut = ∑ u ∈ X, selScore G A e u ∧
      (groupTotal deg A e m X).cost G.cut = 6 * (m + 1) := by
  constructor
  · simp only [groupTotal, sumList_eval, eval_map, (rect_spec G hdeg _ X).1]
    rw [sum_map_toList]
    unfold selScore
    rw [sum_comm, ← sum_fiberwise_of_maps_to (s := A) (t := range (m + 1)) (g := e)
      (fun v hv => mem_range.mpr (Nat.lt_succ_of_le (he v hv)))]
    refine sum_congr rfl fun j _ => ?_
    rw [cross, sum_div]
    refine sum_congr rfl fun v hv => ?_
    rw [sum_div, (mem_filter.mp hv).2]
  · simp only [groupTotal, sumList_cost, cost_map, (rect_spec G hdeg _ X).2]
    rw [sum_map_toList, sum_const, card_range, smul_eq_mul, mul_comm]

omit [Fintype V] [DecidableEq V] in
theorem selScore_nonneg (G : WeightedGraph V) (A : Finset V) (e : V → ℕ) (u : V) :
    0 ≤ selScore G A e u :=
  sum_nonneg fun v _ => div_nonneg (G.nonneg v u) (by positivity)

/-- **One step.** On an honest oracle, with an active row and the invariant, the step selects an
unselected vertex of at least average score and assigns it to its active neighbours. -/
theorem selStep_spec {deg : V → ℝ} (hdeg : ∀ v, deg v = G.degree v)
    (he : ∀ v ∈ rows, e v ≤ searchDepth V) (hA : (activeRows rows e st).Nonempty)
    (hW : (st.C)ᶜ.Nonempty) :
    ∃ u, u ∉ st.C ∧
      (selStep deg rows e (searchDepth V) st).eval G.cut =
        assign st u (activeNbrs G rows e st u) ∧
      (∑ x ∈ (st.C)ᶜ, selScore G (activeRows rows e st) e x) ≤
        selScore G (activeRows rows e st) e u * (st.C)ᶜ.card ∧
      (selStep deg rows e (searchDepth V) st).cost G.cut ≤
        selCost V + recCost V * ((activeNbrs G rows e st u).card + 1) := by
  set A := activeRows rows e st with hAdef
  set m := searchDepth V
  set W := (st.C)ᶜ.toList with hWdef
  have hWne : W ≠ [] := by
    rw [hWdef, Ne, toList_eq_nil, ← Ne, ← nonempty_iff_ne_empty]; exact hW
  have heA : ∀ v ∈ A, e v ≤ m := fun v hv => he v (mem_activeRows.mp hv).1
  have hgt := groupTotal_spec G hdeg heA
  set tot := (groupTotal deg A e m (st.C)ᶜ).eval G.cut with htot
  have hlen : W.length = (st.C)ᶜ.card := length_toList _
  have hlenpos : (0 : ℝ) < W.length := by
    rw [hlen]; exact_mod_cast hW.card_pos
  have havg := avgSearch_spec G.cut (groupTotal deg A e m) (W.head hWne) (selScore G A e)
    (c := 6 * (m + 1)) (fun X => (hgt X).1) (fun X => (hgt X).2.le) (tot / W.length)
    W.length W tot le_rfl (nodup_toList _) hWne
    (by rw [htot, (hgt _).1, hWdef, toList_toFinset]) (by field_simp; exact le_rfl)
  set u := (avgSearch (groupTotal deg A e m) (W.head hWne) W tot).eval G.cut with hudef
  obtain ⟨huW, hτ, hcost⟩ := havg
  have huC : u ∉ st.C := by
    have := (mem_toList.mp huW); rwa [mem_compl] at this
  have hn : Fintype.card V ≤ 2 ^ searchDepth V := Nat.le_pow_clog (by norm_num) _
  have hsupp : rowSupport G u A = activeNbrs G rows e st u := rfl
  have hwork : rowWork G [(u, A)] = (activeNbrs G rows e st u).card + 1 := by
    simp [rowWork, hsupp]
  have hfuel : rowWork G [(u, A)] ≤ Fintype.card V + 1 := by
    rw [hwork]
    have : (activeNbrs G rows e st u).card ≤ Fintype.card V := card_le_univ _
    omega
  have hrec := recoverRows_correct G (searchDepth V) hn _ _ hfuel
  have hreccost := recoverRows_cost G (searchDepth V) hn _ _ hfuel
  have hfilter : (A.filter fun v => (u, v) ∈ rowTargets G [(u, A)]) =
      activeNbrs G rows e st u := by
    ext v
    rw [mem_filter, mem_rowTargets]
    constructor
    · rintro ⟨hv, T, hT, hvT⟩
      rw [List.mem_singleton] at hT
      obtain ⟨-, rfl⟩ := Prod.mk.inj hT
      exact mem_filter.mpr ⟨hv, (mem_filter.mp hvT).2⟩
    · intro h
      obtain ⟨hv, hpos⟩ := mem_filter.mp h
      exact ⟨hv, A, List.mem_singleton_self _, mem_filter.mpr ⟨hv, hpos⟩⟩
  refine ⟨u, huC, ?_, ?_, ?_⟩
  · unfold selStep
    rw [dite_eq_left ⟨hA, hWne⟩]
    simp only [Prog.eval_bind, Search.Comp.eval_toProg, Prog.eval_map, liftDTree_eval]
    rw [← htot, ← hudef, hrec, hfilter]
  · rw [div_le_iff₀ hlenpos] at hτ
    have htot' : tot = ∑ x ∈ (st.C)ᶜ, selScore G A e x := (hgt _).1
    rw [htot', hlen] at hτ
    exact hτ
  · unfold selStep
    rw [dite_eq_left ⟨hA, hWne⟩]
    simp only [Prog.cost_bind, Search.Comp.cost_toProg, Search.Comp.eval_toProg,
      Prog.cost_map, liftDTree_cost]
    rw [← htot, ← hudef, (hgt _).2]
    have hclog : Nat.clog 2 W.length ≤ m := by
      rw [hlen]; exact Nat.clog_mono_right 2 (card_le_univ _)
    have h1 : 6 * (m + 1) * Nat.clog 2 W.length ≤ 6 * (m + 1) * m := Nat.mul_le_mul_left _ hclog
    rw [hwork] at hreccost
    unfold selCost recCost
    nlinarith

/-! ## The loop on an honest oracle -/

theorem sum_card_assign (hI : SelInv G rows e st) {u : V} (hu : u ∉ st.C) :
    ∑ v ∈ rows, ((assign st u (activeNbrs G rows e st u)).asg v).card =
      ∑ v ∈ rows, (st.asg v).card + (activeNbrs G rows e st u).card := by
  have hNr : activeNbrs G rows e st u ⊆ rows := fun v hv =>
    (mem_activeRows.mp (mem_filter.mp hv).1).1
  have hterm : ∀ v ∈ rows, ((assign st u (activeNbrs G rows e st u)).asg v).card =
      (st.asg v).card + if v ∈ activeNbrs G rows e st u then 1 else 0 := by
    intro v hv
    simp only [assign]
    split_ifs
    · rw [card_insert_of_notMem (not_mem_asg hI hu hv)]
    · rfl
  rw [sum_congr rfl hterm, sum_add_distrib, sum_boole, Nat.cast_id, filter_mem_eq_inter,
    inter_eq_right.mpr hNr]

/-- **The loop.** -/
theorem selLoop_spec (hG : Unweighted G) {deg : V → ℝ} (hdeg : ∀ v, deg v = G.degree v)
    (he : ∀ v ∈ rows, e v ≤ searchDepth V) {s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ Fintype.card V)
    (hquota : ∀ v ∈ rows, s * 2 ^ e v ≤ natDegree G v) :
    ∀ (f : ℕ) (st : SelState V), SelInv G rows e st →
      SelInv G rows e ((selLoop deg rows e (searchDepth V) f st).eval G.cut) ∧
      ((selLoop deg rows e (searchDepth V) f st).eval G.cut).C.card ≤ st.C.card + f ∧
      (activeRows rows e ((selLoop deg rows e (searchDepth V) f st).eval G.cut) = ∅ ∨
        selPhi rows e ((selLoop deg rows e (searchDepth V) f st).eval G.cut) ≤
          selPhi rows e st * (1 - (s : ℝ) / Fintype.card V) ^ f) ∧
      (selLoop deg rows e (searchDepth V) f st).cost G.cut +
          recCost V * ∑ v ∈ rows, (st.asg v).card ≤
        f * (selCost V + recCost V) + recCost V *
          ∑ v ∈ rows, (((selLoop deg rows e (searchDepth V) f st).eval G.cut).asg v).card := by
  have hnpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast (lt_of_lt_of_le hs hsn)
  have hx : 0 ≤ 1 - (s : ℝ) / Fintype.card V := by
    rw [sub_nonneg, div_le_one hnpos]; exact_mod_cast hsn
  intro f
  induction f with
  | zero =>
      intro st hI
      simp [selLoop]
      exact hI
  | succ f ih =>
      intro st hI
      simp only [selLoop, Prog.eval_bind, Prog.cost_bind]
      by_cases hA : (activeRows rows e st).Nonempty
      · have hW := compl_nonempty hI hs hquota hA
        obtain ⟨u, hu, heval, hscore, hcost⟩ := selStep_spec hdeg he hA hW
        rw [heval]
        have hI1 := assign_inv hI hu
        obtain ⟨hI', hC', hphi', hcost'⟩ := ih _ hI1
        refine ⟨hI', ?_, ?_, ?_⟩
        · have : (assign st u (activeNbrs G rows e st u)).C.card = st.C.card + 1 :=
            card_insert_of_notMem hu
          omega
        · rcases hphi' with h | h
          · exact Or.inl h
          · right
            have hphi1 := phi_assign hG hI hu
            have htot := score_total hG hI hs hquota
            have hsc0 := selScore_nonneg G (activeRows rows e st) e u
            have hcard : ((st.C)ᶜ.card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ _
            have hp0 := selPhi_nonneg (rows := rows) (e := e) (st := st)
            have hstep : selPhi rows e (assign st u (activeNbrs G rows e st u)) ≤
                selPhi rows e st * (1 - (s : ℝ) / Fintype.card V) := by
              rw [hphi1, mul_sub, mul_one, mul_div_assoc', sub_le_sub_iff_left,
                div_le_iff₀ hnpos]
              have h3 : selScore G (activeRows rows e st) e u * ((st.C)ᶜ.card : ℝ) ≤
                  selScore G (activeRows rows e st) e u * Fintype.card V :=
                mul_le_mul_of_nonneg_left hcard hsc0
              nlinarith
            calc _ ≤ selPhi rows e (assign st u (activeNbrs G rows e st u)) *
                  (1 - (s : ℝ) / Fintype.card V) ^ f := h
              _ ≤ selPhi rows e st * (1 - (s : ℝ) / Fintype.card V) *
                  (1 - (s : ℝ) / Fintype.card V) ^ f :=
                  mul_le_mul_of_nonneg_right hstep (pow_nonneg hx f)
              _ = _ := by rw [pow_succ]; ring
        · have hsum := sum_card_assign hI hu
          rw [hsum] at hcost'
          have e1 : (f + 1) * (selCost V + recCost V) =
              f * (selCost V + recCost V) + selCost V + recCost V := by ring
          rw [e1]
          nlinarith
      · have hstep : selStep deg rows e (searchDepth V) st = Prog.pure st := by
          unfold selStep
          rw [dite_eq_right (fun h => hA h.1)]
        rw [hstep, Prog.eval_pure, Prog.cost_pure]
        obtain ⟨hI', hC', hphi', hcost'⟩ := ih st hI
        refine ⟨hI', by omega, ?_, ?_⟩
        · rcases hphi' with h | h
          · exact Or.inl h
          · right
            have h0 : selPhi rows e st = 0 := by
              rw [selPhi, not_nonempty_iff_eq_empty.mp hA, sum_empty]
            rw [h0, zero_mul] at h ⊢
            exact h
        · have : f * (selCost V + recCost V) ≤ (f + 1) * (selCost V + recCost V) :=
            Nat.mul_le_mul_right _ (Nat.le_succ f)
          omega

/-! ## The number of steps -/

/-- `(1 - x)^k ≤ 1/2` when `0 ≤ x ≤ 1` and `k x ≥ 1`. -/
theorem one_sub_pow_le_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {k : ℕ} (hk : 1 ≤ k * x) :
    (1 - x) ^ k ≤ 1 / 2 := by
  have h1 : 1 + k * x ≤ (1 + x) ^ k := one_add_mul_le_pow (by linarith) k
  have h2 : (1 - x) ^ k * (1 + x) ^ k ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have h3 : 0 ≤ (1 - x) ^ k := pow_nonneg (by linarith) k
  nlinarith

/-- The fuel `2 L (⌊n/s⌋ + 1)`. -/
def selFuel (n s L : ℕ) : ℕ := 2 * L * (n / s + 1)

theorem decay_lt {n s L m : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) (hnm : n * 2 ^ m < 2 ^ (2 * L)) :
    (n : ℝ) * (1 - (s : ℝ) / n) ^ selFuel n s L < 1 / 2 ^ m := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hs hsn)
  set x : ℝ := (s : ℝ) / n
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [div_le_one hn]; exact_mod_cast hsn
  have hk : 1 ≤ ((n / s + 1 : ℕ) : ℝ) * x := by
    have h := Nat.lt_mul_div_succ n (show 0 < s by omega)
    have h' : (n : ℝ) < s * ((n / s + 1 : ℕ) : ℝ) := by exact_mod_cast h
    simp only [x]
    rw [mul_div_assoc', le_div_iff₀ hn]
    linarith
  have hhalf := one_sub_pow_le_half hx0 hx1 hk
  have hpow : (1 - x) ^ selFuel n s L ≤ (1 / 2) ^ (2 * L) := by
    rw [selFuel, mul_comm (2 * L), pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (by linarith) _) hhalf _
  have hnm' : (n : ℝ) * 2 ^ m < 2 ^ (2 * L) := by exact_mod_cast hnm
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have h3 : (0 : ℝ) < 2 ^ (2 * L) := by positivity
  calc (n : ℝ) * (1 - x) ^ selFuel n s L ≤ n * (1 / 2) ^ (2 * L) :=
        mul_le_mul_of_nonneg_left hpow hn.le
    _ < 1 / 2 ^ m := by
        rw [one_div_pow, mul_one_div, div_lt_div_iff₀ h3 h2]
        linarith

theorem card_mul_pow_lt (n : ℕ) :
    n * 2 ^ Nat.clog 2 n < 2 ^ (2 * Nat.clog 2 (2 * n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 : 2 * n ≤ 2 ^ Nat.clog 2 (2 * n) := Nat.le_pow_clog (by norm_num) _
  have h2 : 2 ^ Nat.clog 2 n ≤ 2 ^ Nat.clog 2 (2 * n) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.clog_mono_right 2 (by omega))
  calc n * 2 ^ Nat.clog 2 n ≤ n * 2 ^ Nat.clog 2 (2 * n) := Nat.mul_le_mul_left _ h2
    _ < 2 ^ Nat.clog 2 (2 * n) * 2 ^ Nat.clog 2 (2 * n) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = 2 ^ (2 * Nat.clog 2 (2 * n)) := by rw [← pow_add]; ring_nf

/-- **Selection.** On a simple graph, if every row satisfies `s 2^(e v) ≤ d(v)` with
`1 ≤ s ≤ n`, the loop with fuel `selFuel n s L` (`L = ⌈log₂ 2n⌉`) finishes every row: each row has
exactly `2^(e v)` assigned neighbours, all selected; at most `selFuel` vertices are selected; and
the cost is at most `selFuel (selCost + recCost) + recCost Σ_rows 2^(e v)`. -/
theorem select_spec (hG : Unweighted G) {deg : V → ℝ} (hdeg : ∀ v, deg v = G.degree v)
    (he : ∀ v ∈ rows, e v ≤ searchDepth V) {s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ Fintype.card V)
    (hquota : ∀ v ∈ rows, s * 2 ^ e v ≤ natDegree G v) :
    (∀ v ∈ rows,
        ((selLoop deg rows e (searchDepth V)
          (selFuel (Fintype.card V) s (Nat.clog 2 (2 * Fintype.card V))) selInit).eval G.cut).asg v
          ⊆ ((selLoop deg rows e (searchDepth V)
          (selFuel (Fintype.card V) s (Nat.clog 2 (2 * Fintype.card V))) selInit).eval G.cut).C ∩
            nbrs G v ∧
        (((selLoop deg rows e (searchDepth V)
          (selFuel (Fintype.card V) s (Nat.clog 2 (2 * Fintype.card V))) selInit).eval G.cut).asg
            v).card = 2 ^ e v) ∧
      ((selLoop deg rows e (searchDepth V)
          (selFuel (Fintype.card V) s (Nat.clog 2 (2 * Fintype.card V))) selInit).eval G.cut).C.card
        ≤ selFuel (Fintype.card V) s (Nat.clog 2 (2 * Fintype.card V)) ∧
      (selLoop deg rows e (searchDepth V)
          (selFuel (Fintype.card V) s (Nat.clog 2 (2 * Fintype.card V))) selInit).cost G.cut ≤
        selFuel (Fintype.card V) s (Nat.clog 2 (2 * Fintype.card V)) * (selCost V + recCost V) +
          recCost V * ∑ v ∈ rows, 2 ^ e v := by
  set T := selFuel (Fintype.card V) s (Nat.clog 2 (2 * Fintype.card V))
  obtain ⟨hI, hC, hphi, hcost⟩ :=
    selLoop_spec hG hdeg he hs hsn hquota T selInit (selInv_init G rows e)
  set st := (selLoop deg rows e (searchDepth V) T selInit).eval G.cut
  have hA : activeRows rows e st = ∅ := by
    rcases hphi with h | h
    · exact h
    · by_contra hne
      have hge := selPhi_ge (rows := rows) (e := e) (st := st) he (nonempty_iff_ne_empty.mpr hne)
      have hinit : selPhi rows e selInit ≤ Fintype.card V :=
        (selPhi_le_card (rows := rows) (e := e)).trans (by exact_mod_cast card_le_univ rows)
      have hdec := decay_lt hs hsn (card_mul_pow_lt (Fintype.card V)) (L := Nat.clog 2 (2 * Fintype.card V))
      have hp0 : 0 ≤ (1 - (s : ℝ) / Fintype.card V) ^ T := by
        apply pow_nonneg
        have hnpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast (lt_of_lt_of_le hs hsn)
        rw [sub_nonneg, div_le_one hnpos]; exact_mod_cast hsn
      have : selPhi rows e selInit * (1 - (s : ℝ) / Fintype.card V) ^ T ≤
          Fintype.card V * (1 - (s : ℝ) / Fintype.card V) ^ T :=
        mul_le_mul_of_nonneg_right hinit hp0
      unfold searchDepth at hge
      linarith
  have hfull : ∀ v ∈ rows, (st.asg v).card = 2 ^ e v := by
    intro v hv
    have hle := hI.le v hv
    by_contra hne
    have hmem : v ∈ activeRows rows e st := mem_activeRows.mpr ⟨hv, by omega⟩
    rw [hA] at hmem
    exact notMem_empty v hmem
  refine ⟨fun v hv => ⟨hI.sub v hv, hfull v hv⟩, by simpa [selInit] using hC, ?_⟩
  have h0 : ∑ v ∈ rows, (selInit.asg v).card = 0 := by simp [selInit]
  have hsum : ∑ v ∈ rows, (st.asg v).card = ∑ v ∈ rows, 2 ^ e v := sum_congr rfl hfull
  rw [h0, hsum] at hcost
  omega

end

end CutQueryComplexity.UnitGlobalMinCut
