import CutQueryComplexity.UnitAllPairsMinCut.BatchedRanks

/-! # Cost of the batched rank searches (plan milestone 4, accounting)

Write `L = ⌈log₂(2N)⌉` and `h = quartRoot N = ⌊√⌊√N⌋⌋ + 1`, so `N < h⁴`. A band with
`m⁴ < N` entries costs `3m < 3h` queries (coordinates); for `N ≤ m⁴` the library's bound
`|denseFamily| ≤ 16384 m log(E+1) / log(2m)` with `E = 2^(ℓ+1)` and `log(2m) ≥ L log 2 / 8`
gives `L |denseFamily| ≤ 131072 m (ℓ + 2)` (`dense_card_mul_le`). Hence one band costs at most
`3h + 393216 m (ℓ+2) / L` (`band_cost_le`, multiplied out by `L`). Summing the bands of a row,
`ℓ + 2 = ⌊log₂ mass⌋ + 2 ≤ ⌊log₂ s⌋ + mass/s + 3` per entry; honest entries of a row are
disjoint, so their masses sum to at most the row's counts (`entries_mass_sum_le`).

`searchProg_cost`: with `D = ⌈log₂ b⌉ ≤ L` depths,
`cost ≤ D · 3 N h (⌊log₂ N⌋ + 1) + 393216 W`, where
`W = Σ_v (|requests of v| (⌊log₂ s⌋ + 3) + (Σ_g cnt v g) / s)` depends only on the counts.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CutQueryComplexity.UnitAllPairsMinCut

open WeightedGraph Finset AllPairsAudit UnitGlobalMinCut Search StarContraction2022.Recovery
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

theorem lt_quartRoot_pow (N : ℕ) : N < quartRoot N ^ 4 := by
  have h1 := Nat.lt_succ_sqrt N
  have h2 := Nat.lt_succ_sqrt (Nat.sqrt N)
  unfold quartRoot
  have h3 : Nat.sqrt N + 1 ≤ (Nat.sqrt (Nat.sqrt N) + 1) ^ 2 := by nlinarith
  have h4 : (Nat.sqrt N + 1) ^ 2 ≤ ((Nat.sqrt (Nat.sqrt N) + 1) ^ 2) ^ 2 :=
    Nat.pow_le_pow_left h3 2
  rw [← pow_mul] at h4
  nlinarith

theorem one_le_quartRoot (N : ℕ) : 1 ≤ quartRoot N := by unfold quartRoot; omega

/-- **The dense family per band**: `L |denseFamily| ≤ 131072 m (ℓ + 2)` when `N ≤ m⁴`. -/
theorem dense_card_mul_le (R : Type) [Fintype R] [DecidableEq R] {N : ℕ} (ℓ : ℕ)
    (hN : 1 ≤ N) (hR : N ≤ Fintype.card R ^ 4) :
    (denseFamily R (2 ^ (ℓ + 1))).card * Nat.clog 2 (2 * N) ≤
      131072 * Fintype.card R * (ℓ + 2) := by
  set m := Fintype.card R
  set L := Nat.clog 2 (2 * N)
  have hm : 1 ≤ m := by
    by_contra h0
    have : m = 0 := by omega
    rw [this] at hR
    simp at hR
    omega
  have hF := denseFamily_card_bound R (2 ^ (ℓ + 1)) hm Nat.one_le_two_pow
  have hL1 : 1 ≤ L := Nat.clog_pos (by norm_num) (by omega)
  have hpow : 2 ^ (L - 1) < 2 * N := by
    have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (show 1 < 2 * N by omega)
    simpa [Nat.pred_eq_sub_one] using this
  have h2m : 2 * N < (2 * m) ^ 4 := by
    have : 1 ≤ m ^ 4 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogm : Real.log 2 ≤ Real.log (2 * m) := Real.log_le_log (by norm_num) (by linarith)
  have hreal : ((L : ℝ) - 1) * Real.log 2 < 4 * Real.log (2 * m) := by
    have hlt : ((2 : ℝ) ^ (L - 1)) < (2 * (m : ℝ)) ^ 4 := by
      have := hpow.trans h2m
      exact_mod_cast this
    have h1 := Real.log_lt_log (by positivity) hlt
    rw [Real.log_pow, Real.log_pow] at h1
    push_cast [Nat.cast_sub hL1] at h1
    linarith
  have hLlog : (L : ℝ) * Real.log 2 ≤ 8 * Real.log (2 * m) := by nlinarith
  have hE : Real.log (((2 ^ (ℓ + 1) : ℕ) : ℝ) + 1) ≤ (ℓ + 2) * Real.log 2 := by
    have hle : (((2 ^ (ℓ + 1) : ℕ) : ℝ) + 1) ≤ (2 : ℝ) ^ (ℓ + 2) := by
      push_cast
      have : (1 : ℝ) ≤ 2 ^ (ℓ + 1) := one_le_pow₀ (by norm_num)
      rw [pow_succ (2 : ℝ) (ℓ + 1)]
      linarith
    calc Real.log (((2 ^ (ℓ + 1) : ℕ) : ℝ) + 1) ≤ Real.log ((2 : ℝ) ^ (ℓ + 2)) :=
          Real.log_le_log (by positivity) hle
      _ = (ℓ + 2) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
  have hlogpos : 0 < Real.log (2 * m) := lt_of_lt_of_le hlog2 hlogm
  have key : ((denseFamily R (2 ^ (ℓ + 1))).card : ℝ) * L ≤ 131072 * m * (ℓ + 2) := by
    have hLnn : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    calc ((denseFamily R (2 ^ (ℓ + 1))).card : ℝ) * L
        ≤ (16384 * m * Real.log (((2 ^ (ℓ + 1) : ℕ) : ℝ) + 1) / Real.log (2 * m)) * L :=
          mul_le_mul_of_nonneg_right hF hLnn
      _ ≤ (16384 * m * ((ℓ + 2) * Real.log 2) / Real.log (2 * m)) * L := by
          apply mul_le_mul_of_nonneg_right _ hLnn
          apply div_le_div_of_nonneg_right _ hlogpos.le
          exact mul_le_mul_of_nonneg_left hE (by positivity)
      _ = 16384 * m * (ℓ + 2) * ((L : ℝ) * Real.log 2) / Real.log (2 * m) := by ring
      _ ≤ 16384 * m * (ℓ + 2) * (8 * Real.log (2 * m)) / Real.log (2 * m) := by
          apply div_le_div_of_nonneg_right _ hlogpos.le
          exact mul_le_mul_of_nonneg_left hLlog (by positivity)
      _ = 131072 * m * (ℓ + 2) := by rw [div_eq_iff hlogpos.ne']; ring
  exact_mod_cast key

/-- One band: `L |bandFamily| ≤ L h + 131072 m (ℓ + 2)`, `h = quartRoot N`. -/
theorem band_card_mul_le (R : Type) [Fintype R] [DecidableEq R] (ℓ : ℕ)
    (hN : 1 ≤ Fintype.card V) :
    (bandFamily V R ℓ).card * Nat.clog 2 (2 * Fintype.card V) ≤
      Nat.clog 2 (2 * Fintype.card V) * quartRoot (Fintype.card V) +
        131072 * Fintype.card R * (ℓ + 2) := by
  unfold bandFamily
  split_ifs with hR
  · have hmh : Fintype.card R < quartRoot (Fintype.card V) :=
      (Nat.pow_lt_pow_iff_left (by norm_num)).mp (hR.trans (lt_quartRoot_pow _))
    have hle : (singletonFamily R).card ≤ quartRoot (Fintype.card V) :=
      card_image_le.trans (by rw [card_univ]; omega)
    have := Nat.mul_le_mul_right (Nat.clog 2 (2 * Fintype.card V)) hle
    rw [mul_comm (quartRoot _)] at this
    omega
  · have := dense_card_mul_le R ℓ hN (by omega)
    omega

/-! ## Program costs -/

theorem bandProg_cost (Λ : Layout V) (s : ℕ) (cnt : V → ℕ → ℕ) (st : V → ℕ → ℕ → SState)
    (v : V) (half ℓ : ℕ) (o : Finset V → ℝ) :
    (bandProg Λ s cnt st v half ℓ).cost o =
      3 * (bandFamily V {e // e ∈ band Λ s cnt st v ℓ} ℓ).card := by
  simp only [bandProg, Comp.cost_map, Comp.cost_tabulate, rectQ_cost, sum_map_toList,
    sum_const, smul_eq_mul]
  ring

theorem rowProg_cost (Λ : Layout V) (s : ℕ) (cnt : V → ℕ → ℕ) (st : V → ℕ → ℕ → SState)
    (v : V) (half : ℕ) (o : Finset V → ℝ) :
    (rowProg Λ s cnt st v half).cost o = ∑ ℓ ∈ range (bandMax V + 1),
      3 * (bandFamily V {e // e ∈ band Λ s cnt st v ℓ} ℓ).card := by
  simp only [rowProg, Comp.cost_map, Comp.cost_tabulate, sum_map_toList, bandProg_cost]

theorem depthProg_cost (Λ : Layout V) (s : ℕ) (cnt : V → ℕ → ℕ) (st : V → ℕ → ℕ → SState)
    (half : ℕ) (o : Finset V → ℝ) :
    (depthProg Λ s cnt st half).cost o = ∑ v ∈ Λ.single, (rowProg Λ s cnt st v half).cost o := by
  simp only [depthProg, Comp.cost_map, Comp.cost_tabulate, sum_map_toList]

/-- `⌊log₂ m⌋ + 2 ≤ ⌊log₂ s⌋ + m / s + 3` for `m, s ≥ 1`. -/
theorem log_le_log_add_div {m s : ℕ} (hs : 1 ≤ s) :
    Nat.log 2 m + 2 ≤ Nat.log 2 s + m / s + 3 := by
  set q := m / s
  have hm : m < s * (q + 1) := by
    have := Nat.lt_mul_div_succ m (show 0 < s by omega)
    simpa [q] using this
  have hq : q + 1 < 2 ^ (q + 1) := Nat.lt_two_pow_self
  have hs2 : s < 2 ^ (Nat.log 2 s + 1) := Nat.lt_pow_succ_log_self (by norm_num) s
  have : m < 2 ^ (Nat.log 2 s + q + 2) := by
    calc m < s * (q + 1) := hm
      _ ≤ 2 ^ (Nat.log 2 s + 1) * 2 ^ (q + 1) := Nat.mul_le_mul hs2.le hq.le
      _ = 2 ^ (Nat.log 2 s + q + 2) := by rw [← pow_add]; ring_nf
  by_cases hm0 : m = 0
  · subst hm0; simp
  · have := Nat.log_lt_of_lt_pow hm0 this
    omega

/-- Honest entries of a row: their masses sum to at most the row's counts. -/
theorem entries_mass_sum_le {G : WeightedGraph V} {Λ : Layout V} {s : ℕ} {cnt : V → ℕ → ℕ}
    (hb : 0 < Λ.b) {k : ℕ} {st : V → ℕ → ℕ → SState} (hI : SInv G Λ s cnt k st) {v : V}
    (hv : v ∈ Λ.single) (hcnt : ∀ g < Λ.grp v, cnt v g = pref G Λ v g Λ.b) :
    ∑ e ∈ entries Λ s cnt st v, mass e ≤ ∑ g ∈ range (Λ.grp v), cnt v g := by
  have h1 : ∑ e ∈ entries Λ s cnt st v, mass e =
      ((entries Λ s cnt st v).biUnion fun e =>
        Λ.cell e.1 e.2.1 (e.2.1 + 2 ^ k) ∩ adj G v).card := by
    rw [card_biUnion]
    · exact sum_congr rfl fun e he => (mass_eq hI hv he).1
    · intro e he e' he' hne
      exact disjoint_of_subset_left inter_subset_left
        (disjoint_of_subset_right inter_subset_left (entries_disjoint hI hv he he' hne))
  have h2 : ∑ g ∈ range (Λ.grp v), cnt v g =
      ((range (Λ.grp v)).biUnion fun g => Λ.cell g 0 Λ.b ∩ adj G v).card := by
    rw [card_biUnion]
    · exact sum_congr rfl fun g hg => hcnt g (mem_range.mp hg)
    · intro g _ g' _ hne
      apply disjoint_left.mpr
      intro x hx hx'
      simp only [mem_inter, Layout.mem_cell] at hx hx'
      exact hne (hx.1.2.1.symm.trans hx'.1.2.1)
  rw [h1, h2]
  apply card_le_card
  intro x hx
  obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx
  obtain ⟨q, hq, rfl⟩ := mem_image.mp he
  simp only [mem_inter, Layout.mem_cell] at hxe
  refine mem_biUnion.mpr ⟨q.1, mem_range.mpr (mem_rowReqs.mp hq).1, ?_⟩
  simp only [mem_inter, Layout.mem_cell]
  exact ⟨⟨hxe.1.1, hxe.1.2.1, Nat.zero_le _, Λ.pos_lt hb x⟩, hxe.2⟩

/-- The count-dependent part of the search cost. -/
def searchWork (Λ : Layout V) (s : ℕ) (cnt : V → ℕ → ℕ) : ℕ :=
  ∑ v ∈ Λ.single, ((rowReqs Λ s cnt v).card * (Nat.log 2 s + 3) +
    (∑ g ∈ range (Λ.grp v), cnt v g) / s)

/-- One row at one depth, multiplied by `L`. -/
theorem rowProg_cost_mul_le {G : WeightedGraph V} {Λ : Layout V} {s : ℕ} {cnt : V → ℕ → ℕ}
    (hs : 1 ≤ s) (hb : 0 < Λ.b) {k : ℕ} {st : V → ℕ → ℕ → SState}
    (hI : SInv G Λ s cnt (k + 1) st) {v : V} (hv : v ∈ Λ.single)
    (hcnt : ∀ g < Λ.grp v, cnt v g = pref G Λ v g Λ.b) (hN : 1 ≤ Fintype.card V)
    (o : Finset V → ℝ) :
    (rowProg Λ s cnt st v (2 ^ k)).cost o * Nat.clog 2 (2 * Fintype.card V) ≤
      3 * Nat.clog 2 (2 * Fintype.card V) * quartRoot (Fintype.card V) * (bandMax V + 1) +
        393216 * ((rowReqs Λ s cnt v).card * (Nat.log 2 s + 3) +
          (∑ g ∈ range (Λ.grp v), cnt v g) / s) := by
  set L := Nat.clog 2 (2 * Fintype.card V)
  set E := entries Λ s cnt st v
  rw [rowProg_cost, sum_mul]
  have hband : ∀ ℓ ∈ range (bandMax V + 1),
      3 * (bandFamily V {e // e ∈ band Λ s cnt st v ℓ} ℓ).card * L ≤
        3 * (L * quartRoot (Fintype.card V)) +
          393216 * ((band Λ s cnt st v ℓ).card * (ℓ + 2)) := by
    intro ℓ _
    have := band_card_mul_le (V := V) {e // e ∈ band Λ s cnt st v ℓ} ℓ hN
    rw [Fintype.card_coe] at this
    nlinarith
  refine (sum_le_sum hband).trans ?_
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum]
  -- the band sum is at most the entry sum
  have hfib : ∑ ℓ ∈ range (bandMax V + 1), (band Λ s cnt st v ℓ).card * (ℓ + 2) ≤
      ∑ e ∈ E, (Nat.log 2 (mass e) + 2) := by
    have := sum_fiberwise_eq_sum_filter' E (range (bandMax V + 1)) (fun e => Nat.log 2 (mass e))
      (fun ℓ => ℓ + 2)
    rw [show ∑ ℓ ∈ range (bandMax V + 1), (band Λ s cnt st v ℓ).card * (ℓ + 2) =
        ∑ ℓ ∈ range (bandMax V + 1), ∑ e ∈ E with Nat.log 2 (mass e) = ℓ, (ℓ + 2) from
      sum_congr rfl fun ℓ _ => by rw [sum_const, smul_eq_mul]; rfl, this]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have hentry : ∑ e ∈ E, (Nat.log 2 (mass e) + 2) ≤
      E.card * (Nat.log 2 s + 3) + (∑ e ∈ E, mass e) / s := by
    calc ∑ e ∈ E, (Nat.log 2 (mass e) + 2) ≤ ∑ e ∈ E, (Nat.log 2 s + 3 + mass e / s) :=
          sum_le_sum fun e _ => by have := log_le_log_add_div (m := mass e) hs; omega
      _ = E.card * (Nat.log 2 s + 3) + ∑ e ∈ E, mass e / s := by
          rw [sum_add_distrib, sum_const, smul_eq_mul]
      _ ≤ E.card * (Nat.log 2 s + 3) + (∑ e ∈ E, mass e) / s := by
          apply Nat.add_le_add_left
          apply (Nat.le_div_iff_mul_le (by omega)).mpr
          rw [sum_mul]
          exact sum_le_sum fun e _ => Nat.div_mul_le_self _ _
  have hcard : E.card ≤ (rowReqs Λ s cnt v).card := card_image_le
  have hmass := entries_mass_sum_le hb hI hv hcnt
  have hdiv : (∑ e ∈ E, mass e) / s ≤ (∑ g ∈ range (Λ.grp v), cnt v g) / s :=
    Nat.div_le_div_right hmass
  have := Nat.mul_le_mul_right (Nat.log 2 s + 3) hcard
  nlinarith

/-- One depth, multiplied by `L`. -/
theorem depthProg_cost_mul_le {G : WeightedGraph V} {Λ : Layout V} {s : ℕ} {cnt : V → ℕ → ℕ}
    (hs : 1 ≤ s) (hb : 0 < Λ.b) {k : ℕ} {st : V → ℕ → ℕ → SState}
    (hI : SInv G Λ s cnt (k + 1) st)
    (hcnt : ∀ v ∈ Λ.single, ∀ g < Λ.grp v, cnt v g = pref G Λ v g Λ.b)
    (hN : 1 ≤ Fintype.card V) (o : Finset V → ℝ) :
    (depthProg Λ s cnt st (2 ^ k)).cost o * Nat.clog 2 (2 * Fintype.card V) ≤
      Nat.clog 2 (2 * Fintype.card V) *
        (3 * Fintype.card V * quartRoot (Fintype.card V) * (bandMax V + 1)) +
        393216 * searchWork Λ s cnt := by
  rw [depthProg_cost, sum_mul, searchWork, mul_sum]
  have hrow := fun v (hv : v ∈ Λ.single) =>
    rowProg_cost_mul_le hs hb hI hv (hcnt v hv) hN o
  refine (sum_le_sum hrow).trans ?_
  rw [sum_add_distrib, sum_const, smul_eq_mul]
  have hc : Λ.single.card ≤ Fintype.card V := card_le_univ _
  have := Nat.mul_le_mul_right
    (3 * Nat.clog 2 (2 * Fintype.card V) * quartRoot (Fintype.card V) * (bandMax V + 1)) hc
  nlinarith

theorem searchLoop_cost_mul_le {G : WeightedGraph V} (hG : Unweighted G) {Λ : Layout V}
    {s : ℕ} {cnt : V → ℕ → ℕ} (hs : 1 ≤ s) (hb : 0 < Λ.b)
    (hcnt : ∀ v ∈ Λ.single, ∀ g < Λ.grp v, cnt v g = pref G Λ v g Λ.b)
    (hN : 1 ≤ Fintype.card V) :
    ∀ (k : ℕ) (st : V → ℕ → ℕ → SState), SInv G Λ s cnt k st →
      (searchLoop Λ s cnt k st).cost G.cut * Nat.clog 2 (2 * Fintype.card V) ≤
        k * (Nat.clog 2 (2 * Fintype.card V) *
          (3 * Fintype.card V * quartRoot (Fintype.card V) * (bandMax V + 1)) +
          393216 * searchWork Λ s cnt)
  | 0, st, _ => by simp [searchLoop]
  | k + 1, st, hI => by
      simp only [searchLoop, Comp.cost_bind]
      have h1 := depthProg_cost_mul_le hs hb hI hcnt hN G.cut
      have h2 := searchLoop_cost_mul_le hG hs hb hcnt hN k _
        (sInv_step hI (depthProg_trueLeft hG hI))
      rw [add_mul]
      nlinarith

/-- **Cost of the batched rank search** (honest run, at most `L` depths). -/
theorem searchProg_cost {G : WeightedGraph V} (hG : Unweighted G) {Λ : Layout V} {s : ℕ}
    {cnt : V → ℕ → ℕ} (hs : 1 ≤ s) (hb : 0 < Λ.b)
    (hcnt : ∀ v ∈ Λ.single, ∀ g < Λ.grp v, cnt v g = pref G Λ v g Λ.b)
    (hN : 1 ≤ Fintype.card V) (hD : searchDepthB Λ ≤ Nat.clog 2 (2 * Fintype.card V)) :
    (searchProg Λ s cnt).cost G.cut ≤
      searchDepthB Λ * (3 * Fintype.card V * quartRoot (Fintype.card V) * (bandMax V + 1)) +
        393216 * searchWork Λ s cnt := by
  set L := Nat.clog 2 (2 * Fintype.card V)
  have hL : 1 ≤ L := Nat.clog_pos (by norm_num) (by omega)
  have h := searchLoop_cost_mul_le hG hs hb hcnt hN (searchDepthB Λ) _ (sInv_init hb hcnt)
  simp only [searchProg, Comp.cost_map]
  set c := (searchLoop Λ s cnt (searchDepthB Λ) fun v g _ => (0, 0, cnt v g)).cost G.cut
  set A := 3 * Fintype.card V * quartRoot (Fintype.card V) * (bandMax V + 1)
  set B := 393216 * searchWork Λ s cnt
  have h' : c * L ≤ (searchDepthB Λ * A + B) * L := by
    calc c * L ≤ searchDepthB Λ * (L * A + B) := h
      _ = L * (searchDepthB Λ * A) + searchDepthB Λ * B := by ring
      _ ≤ L * (searchDepthB Λ * A) + L * B := Nat.add_le_add_left (Nat.mul_le_mul_right B hD) _
      _ = (searchDepthB Λ * A + B) * L := by ring
  exact Nat.le_of_mul_le_mul_right h' (by omega)

end

end CutQueryComplexity.UnitAllPairsMinCut
