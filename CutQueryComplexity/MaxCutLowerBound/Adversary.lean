import CutQueryComplexity.MaxCutLowerBound.Trimming
import CutQueryComplexity.MaxCutLowerBound.SignSelection
import CutQueryComplexity.Certificate.LowerBound
import CutQueryComplexity.DetMinCut.Parameters

/-! # The indistinguishable weighted graph

For `n ≥ 3`, a rational `0 < ε < 1`, any family `Q` of shores and any shore `S₀`,
`exists_indistinguishable_graph` builds a graph `G` on `Fin n`, a shore `U` and a count `h` with

* rational weights in `(0, 2)` on every pair of distinct vertices;
* `G.cut S = K.cut S` for every `S ∈ Q` and for `S₀`, where `K = unitComplete n`;
* every weighted degree `n - 1`, hence total weight `n (n - 1) / 2`;
* `h ≤ (1 + 256/ε²) (|Q| + n + 1) L(n)³` and `G.cut U ≥ 2/(1+ε) · (n²/4 - n - h)`.

Construction (proof of manuscript Theorem 1): the crossing vectors of `Q`, `S₀` and the `n`
singletons span a row space with a basis `B` of `r ≤ |Q| + n + 1` of these `0/1` rows
(`exists_row_basis`). Trim `B` with `τ = (ε / (8 L))²` (`exists_trim`), choose signs `z` with
`exists_good_signs` for the low-leverage rows of `P = proj J B`, and put
`w = 1 - (s^J - P s) / (1 + ε)` with `s_e = σ(z_i) σ(z_j)`. Then `B (w - 1) = 0`, so every kept
cut is unchanged. The weights equal `1` off `J` and on unit-leverage coordinates (the `h`
*fixed* pairs); elsewhere they lie in `(0, 2)`, and on pairs crossing `U = {z = 1}` they are at
least `2 / (1 + ε)`.
-/

set_option autoImplicit false

namespace CutQueryComplexity.MaxCutLowerBound

open Finset Matrix

/-- The shores whose cuts the hidden graph must preserve: the queried shores, the output
shore and the singletons. -/
def keptShores {n : ℕ} (Q : Finset (Finset (Fin n))) (S₀ : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  insert S₀ (Q ∪ univ.image fun v => ({v} : Finset (Fin n)))

theorem card_keptShores_le {n : ℕ} (Q : Finset (Finset (Fin n))) (S₀ : Finset (Fin n)) :
    (keptShores Q S₀).card ≤ Q.card + n + 1 := by
  unfold keptShores
  have h1 := card_insert_le S₀ (Q ∪ univ.image fun v => ({v} : Finset (Fin n)))
  have h2 := card_union_le Q (univ.image fun v => ({v} : Finset (Fin n)))
  have h3 : (univ.image fun v => ({v} : Finset (Fin n))).card ≤ n :=
    card_image_le.trans (by simp)
  omega

/-- A basis of the kept crossing vectors, chosen among them: every row of `B` is the crossing
vector of a kept shore, the rows are linearly independent and span the same space as all kept
crossing vectors, so `B` is `0/1` and its kernel is orthogonal to every kept crossing vector. -/
theorem exists_row_basis {n : ℕ} (Sh : Finset (Finset (Fin n))) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (B : Matrix κ (Edge n) ℚ),
      Fintype.card κ ≤ Sh.card ∧ (∀ i e, B i e = 0 ∨ B i e = 1) ∧ LinearIndependent ℚ B ∧
      (∀ i, ∃ S ∈ Sh, B i = cross S) ∧
      Submodule.span ℚ (Set.range B) =
        Submodule.span ℚ (cross '' (Sh : Set (Finset (Fin n)))) ∧
      ∀ x : Edge n → ℚ, B *ᵥ x = 0 → ∀ S ∈ Sh, cross S ⬝ᵥ x = 0 := by
  classical
  set R : Finset (Edge n → ℚ) := Sh.image cross
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℚ (fun x : R => (x : Edge n → ℚ))
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  have hrow : ∀ i, ∃ S ∈ Sh, (a i).1 = cross S := by
    intro i
    obtain ⟨S, hS, hS'⟩ := mem_image.mp (a i).2
    exact ⟨S, hS, hS'.symm⟩
  have hR : Set.range (fun x : R => (x : Edge n → ℚ)) = cross '' (Sh : Set (Finset (Fin n))) := by
    ext y
    simp [R]
  refine ⟨κ, inferInstance, Classical.decEq κ, fun i => (a i).1, ?_, ?_, hli, hrow, ?_, ?_⟩
  · calc Fintype.card κ ≤ Fintype.card R := Fintype.card_le_of_injective a ha
      _ = R.card := Fintype.card_coe R
      _ ≤ Sh.card := card_image_le
  · intro i e
    obtain ⟨S, -, hS⟩ := hrow i
    show (a i).1 e = 0 ∨ (a i).1 e = 1
    rw [hS]
    exact cross_zero_or_one S e
  · rw [← hR]
    exact hspan
  · intro x hx S hS
    let φ : (Edge n → ℚ) →ₗ[ℚ] ℚ :=
      { toFun := fun y => y ⬝ᵥ x
        map_add' := fun y y' => add_dotProduct y y' x
        map_smul' := fun c y => by simp [smul_dotProduct] }
    have hle : Submodule.span ℚ (Set.range ((fun x : R => (x : Edge n → ℚ)) ∘ a)) ≤
        LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have := congrFun hx i
      simpa [φ, mulVec] using this
    have hmem : cross S ∈ Submodule.span ℚ (Set.range fun x : R => (x : Edge n → ℚ)) :=
      Submodule.subset_span ⟨⟨cross S, mem_image_of_mem cross hS⟩, rfl⟩
    rw [← hspan] at hmem
    exact hle hmem

/-- `log |Edge n| ≤ 2 L(n)` for `n ≥ 3`. -/
theorem log_card_edge_le {n : ℕ} (hn : 3 ≤ n) :
    Real.log (Fintype.card (Edge n)) ≤ 2 * (DetMinCut.logL n : ℝ) := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 := two_mul_card_edge n
  have hpos : (0 : ℝ) < Fintype.card (Edge n) := by nlinarith
  have hle := card_edge_le n
  have hlog2n := DetMinCut.realLog_le_logL (le_refl n)
  calc Real.log (Fintype.card (Edge n)) ≤ Real.log ((n : ℝ) ^ 2) :=
        Real.log_le_log hpos hle
    _ = 2 * Real.log n := by rw [Real.log_pow]; push_cast; ring
    _ ≤ 2 * Real.log (2 * n) := by gcongr; linarith
    _ ≤ 2 * (DetMinCut.logL n : ℝ) := by linarith

/-- **The indistinguishable graph** for a fixed family of queried shores and output shore. -/
theorem exists_indistinguishable_graph {n : ℕ} (hn : 3 ≤ n) {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (Q : Finset (Finset (Fin n))) (S₀ : Finset (Fin n)) :
    ∃ (G : WeightedGraph (Fin n)) (U : Finset (Fin n)) (h : ℕ),
      (∀ u v, u ≠ v → ∃ w : ℚ, 0 < w ∧ w < 2 ∧ (w : ℝ) = G.w u v) ∧
      Certificate.Consistent (unitComplete n) G Q ∧
      G.cut S₀ = (unitComplete n).cut S₀ ∧
      (∀ v, G.degree v = (n : ℝ) - 1) ∧
      G.edgeMass = (n : ℝ) * (n - 1) / 2 ∧
      (h : ℝ) ≤ (1 + 256 / (ε : ℝ) ^ 2) * (Q.card + n + 1) * (DetMinCut.logL n : ℝ) ^ 3 ∧
      2 / (1 + (ε : ℝ)) * ((n : ℝ) ^ 2 / 4 - n - h) ≤ G.cut U := by
  classical
  -- The kept rows and their basis.
  obtain ⟨κ, _, _, B, hκ, hB01, hli, -, -, hker⟩ := exists_row_basis (keptShores Q S₀)
  have hH := isUnit_det_gram_univ hli
  have hrQ : Fintype.card κ ≤ Q.card + n + 1 := hκ.trans (card_keptShores_le Q S₀)
  -- Parameters.
  set L := DetMinCut.logL n with hLdef
  have hL : 1 ≤ L := DetMinCut.one_le_logL' n
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hεR0 : (0 : ℝ) < ε := by exact_mod_cast hε0
  have hεR1 : (ε : ℝ) < 1 := by exact_mod_cast hε1
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  set τ : ℝ := ((ε : ℝ) / (8 * L)) ^ 2 with hτdef
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ < 1 := by
    have h1 : (ε : ℝ) / (8 * L) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have h0 : 0 ≤ (ε : ℝ) / (8 * L) := by positivity
    calc τ = ((ε : ℝ) / (8 * L)) ^ 2 := rfl
      _ < 1 := by nlinarith
  -- Trim the columns.
  obtain ⟨J, hHJ, hset, hJc⟩ := exists_trim B hB01 hH hτ0 hτ1
  set P := proj J B with hPdef
  -- Choose the signs.
  set F : Finset (Edge n) := univ.filter fun e => ((P e e : ℚ) : ℝ) ≤ τ with hFdef
  have hF : 8 * (F.card : ℝ) ≤ 4 ^ L := by
    have h1 : (F.card : ℝ) ≤ Fintype.card (Edge n) := by
      exact_mod_cast card_le_univ F
    have h2 := two_mul_card_edge n
    have h3 : ((2 * n : ℕ) : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by
      exact_mod_cast DetMinCut.le_two_pow_logL n
    push_cast at h3
    have h4 : (4 : ℝ) ^ L = (2 ^ L) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4]
    nlinarith
  have hc : ∀ e ∈ F, ∑ a, ((P e a : ℚ) : ℝ) ^ 2 ≤ ((ε : ℝ) / (8 * L)) ^ 2 := by
    intro e he
    have h1 : ∑ a, ((P e a : ℚ) : ℝ) ^ 2 = ((P e e : ℚ) : ℝ) := by
      have hd : P e e = ∑ a, P e a ^ 2 := proj_diag_eq_sum_sq hHJ e
      rw [hd]; push_cast; rfl
    rw [h1]
    exact (mem_filter.mp he).2
  obtain ⟨z, hbal, hsmall⟩ := exists_good_signs (by omega : 1 ≤ n) hL F hF
    (fun e a => ((P e a : ℚ) : ℝ)) hεR0 hc
  -- The perturbation.
  set s : Edge n → ℚ := fun e => sgnQ (z e.1.1) * sgnQ (z e.1.2) with hsdef
  set sJ : Edge n → ℚ := fun e => if e ∈ J then s e else 0 with hsJdef
  set y : Edge n → ℚ := sJ - P *ᵥ s with hydef
  have hs : ∀ e, s e = 1 ∨ s e = -1 := fun e => by
    simp only [hsdef]
    cases z e.1.1 <;> cases z e.1.2 <;> simp [sgnQ]
  have hy_out : ∀ e, e ∉ J → y e = 0 := by
    intro e he
    simp only [hydef, Pi.sub_apply, hsJdef, he, ↓reduceIte, mulVec, dotProduct,
      hPdef, proj_apply_of_not_mem_left he, zero_mul, sum_const_zero, sub_zero]
  have hy_one : ∀ e, e ∈ J → P e e = 1 → y e = 0 := by
    intro e he h1
    simp only [hydef, Pi.sub_apply, hsJdef, he, ↓reduceIte]
    have hm : (P *ᵥ s) e = s e := proj_mulVec_of_diag_one hHJ h1 s
    rw [hm, sub_self]
  -- On the remaining coordinates the projected sign vector is small.
  have hPs : ∀ e, e ∈ J → P e e ≠ 1 → |(P *ᵥ s) e| ≤ ε / 2 := by
    intro e he h1
    have hle : ((P e e : ℚ) : ℝ) ≤ τ := (hset e he).resolve_right h1
    have hmem : e ∈ F := mem_filter.mpr ⟨mem_univ e, hle⟩
    have h := hsmall e hmem
    have hcast : (((P *ᵥ s) e : ℚ) : ℝ) = pairChaos (fun a => ((P e a : ℚ) : ℝ)) z := by
      simp only [mulVec, dotProduct, pairChaos, hsdef, Rat.cast_sum, Rat.cast_mul, cast_sgnQ]
    rw [← hcast] at h
    exact_mod_cast h
  have hy_good : ∀ e, e ∈ J → P e e ≠ 1 → y e = s e - (P *ᵥ s) e := by
    intro e he _
    simp only [hydef, Pi.sub_apply, hsJdef, he, ↓reduceIte]
  have hker_y : B *ᵥ y = 0 := by
    have h1 : B *ᵥ sJ = mask J B *ᵥ s := by
      ext i
      simp only [mulVec, dotProduct, mask_apply, hsJdef]
      exact sum_congr rfl fun e _ => by split_ifs <;> simp
    have h2 : B *ᵥ (P *ᵥ s) = mask J B *ᵥ s := by
      rw [mulVec_mulVec, hPdef, mul_proj hHJ]
    simp only [hydef, mulVec_sub, h1, h2, sub_self]
  -- The weights.
  set w : Edge n → ℚ := fun e => 1 - y e / (1 + ε) with hwdef
  have hε1' : (0 : ℚ) < 1 + ε := by linarith
  have hw_fixed : ∀ e, (e ∉ J ∨ P e e = 1) → w e = 1 := by
    intro e he
    have : y e = 0 := by
      rcases he with he | he
      · exact hy_out e he
      · by_cases hJ : e ∈ J
        · exact hy_one e hJ he
        · exact hy_out e hJ
    simp [hwdef, this]
  have hy_bound : ∀ e, e ∈ J → P e e ≠ 1 → -(1 + ε / 2) ≤ y e ∧ y e ≤ 1 + ε / 2 := by
    intro e he h1
    rw [hy_good e he h1]
    have := abs_le.mp (hPs e he h1)
    rcases hs e with h | h <;> rw [h] <;> constructor <;> linarith [this.1, this.2]
  have hw_pos : ∀ e, 0 < w e ∧ w e < 2 := by
    intro e
    by_cases hb : e ∉ J ∨ P e e = 1
    · rw [hw_fixed e hb]; norm_num
    · push Not at hb
      obtain ⟨hlo, hhi⟩ := hy_bound e hb.1 hb.2
      simp only [hwdef]
      have h1 : y e / (1 + ε) < 1 := by rw [div_lt_one hε1']; linarith
      have h2 : -1 < y e / (1 + ε) := by rw [lt_div_iff₀ hε1']; linarith
      constructor <;> linarith
  have hw_cross : ∀ e, e ∈ J → P e e ≠ 1 → cross (signShore z) e = 1 → 2 / (1 + ε) ≤ w e := by
    intro e he h1 hcr
    have hse : s e = -1 := by
      simp only [hsdef]; rw [sgnQ_mul_of_cross, hcr]; norm_num
    have hy : y e = -1 - (P *ᵥ s) e := by rw [hy_good e he h1, hse]
    have hb := abs_le.mp (hPs e he h1)
    simp only [hwdef]
    rw [hy, div_le_iff₀ hε1', sub_mul, div_mul_cancel₀ _ hε1'.ne']
    nlinarith [hb.1, hb.2]
  -- The graph.
  set G := ofWeights w (fun e => (hw_pos e).1.le) with hGdef
  have hkept : ∀ S ∈ keptShores Q S₀, G.cut S = (unitComplete n).cut S := by
    intro S hS
    rw [hGdef, cut_ofWeights, unitComplete_cut_eq_dot]
    have hw' : w = (fun _ => (1 : ℚ)) - (1 + ε)⁻¹ • y := by
      funext e; simp [hwdef, div_eq_inv_mul]
    rw [hw', dotProduct_sub, dotProduct_smul, hker y hker_y S hS, smul_zero, sub_zero]
  have hdeg : ∀ v, G.degree v = (n : ℝ) - 1 := by
    intro v
    rw [← WeightedGraph.cut_singleton, hkept {v} (mem_insert_of_mem (mem_union_right _
      (mem_image_of_mem _ (mem_univ v)))), unitComplete_cut, card_singleton]
    ring
  refine ⟨G, signShore z, (univ.filter fun e => e ∉ J ∨ P e e = 1).card, ?_, ?_, ?_, hdeg,
    ?_, ?_, ?_⟩
  · -- Rational weights in `(0, 2)`.
    intro u v huv
    refine ⟨wt w u v, ?_, ?_, rfl⟩
    · unfold wt
      split_ifs with h1 h2
      · exact (hw_pos _).1
      · exact (hw_pos _).1
      · exact absurd (le_antisymm (not_lt.mp h2) (not_lt.mp h1)) huv
    · unfold wt
      split_ifs with h1 h2
      · exact (hw_pos _).2
      · exact (hw_pos _).2
      · exact absurd (le_antisymm (not_lt.mp h2) (not_lt.mp h1)) huv
  · -- Consistency on the queried shores.
    intro S hS
    exact hkept S (mem_insert_of_mem (mem_union_left _ hS))
  · exact hkept S₀ (mem_insert_self _ _)
  · -- Total weight from the degrees.
    have hsum : ∀ u, ∑ v, G.w u v = (n : ℝ) - 1 := hdeg
    unfold WeightedGraph.edgeMass
    simp only [hsum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  · -- The count of fixed pairs.
    set r := Fintype.card κ
    set h := (univ.filter fun e => e ∉ J ∨ P e e = 1).card
    have hh : h ≤ Jᶜ.card + r := by
      have hsub : (univ.filter fun e => e ∉ J ∨ P e e = 1) ⊆
          Jᶜ ∪ univ.filter (fun e => P e e = 1) := by
        intro e he
        rcases (mem_filter.mp he).2 with h' | h'
        · exact mem_union_left _ (mem_compl.mpr h')
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ e, h'⟩)
      calc h ≤ (Jᶜ ∪ univ.filter (fun e => P e e = 1)).card := card_le_card hsub
        _ ≤ Jᶜ.card + (univ.filter (fun e => P e e = 1)).card := card_union_le _ _
        _ ≤ Jᶜ.card + r := by
          have : (univ.filter (fun e => P e e = 1)).card ≤ r := card_diag_one_le hHJ
          omega
    have hlogN := log_card_edge_le hn
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hJc' : (Jᶜ.card : ℝ) * τ ≤ 4 * r * L := by
      calc (Jᶜ.card : ℝ) * τ ≤ 2 * r * Real.log (Fintype.card (Edge n)) := hJc
        _ ≤ 2 * r * (2 * L) := by gcongr
        _ = 4 * r * L := by ring
    have hτeq : τ * (64 * (L : ℝ) ^ 2) = (ε : ℝ) ^ 2 := by
      rw [hτdef]; field_simp; ring
    have hJc'' : (Jᶜ.card : ℝ) * (ε : ℝ) ^ 2 ≤ 256 * r * (L : ℝ) ^ 3 := by
      have hL2 : (0 : ℝ) < 64 * (L : ℝ) ^ 2 := by positivity
      calc (Jᶜ.card : ℝ) * (ε : ℝ) ^ 2 = ((Jᶜ.card : ℝ) * τ) * (64 * (L : ℝ) ^ 2) := by
            rw [← hτeq]; ring
        _ ≤ (4 * r * L) * (64 * (L : ℝ) ^ 2) := by gcongr
        _ = 256 * r * (L : ℝ) ^ 3 := by ring
    have hhR : (h : ℝ) ≤ Jᶜ.card + r := by exact_mod_cast hh
    have hL3 : (1 : ℝ) ≤ (L : ℝ) ^ 3 := one_le_pow₀ hLR
    have hrQR : (r : ℝ) ≤ Q.card + n + 1 := by exact_mod_cast hrQ
    have hε2 : (0 : ℝ) < (ε : ℝ) ^ 2 := by positivity
    have key : (h : ℝ) * (ε : ℝ) ^ 2 ≤ ((ε : ℝ) ^ 2 + 256) * (Q.card + n + 1) * (L : ℝ) ^ 3 := by
      have hM : (0 : ℝ) ≤ (L : ℝ) ^ 3 := by positivity
      calc (h : ℝ) * (ε : ℝ) ^ 2 ≤ (Jᶜ.card + r) * (ε : ℝ) ^ 2 := by gcongr
        _ = (Jᶜ.card : ℝ) * (ε : ℝ) ^ 2 + r * (ε : ℝ) ^ 2 := by ring
        _ ≤ 256 * r * (L : ℝ) ^ 3 + r * (ε : ℝ) ^ 2 * (L : ℝ) ^ 3 := by
          have h1 : (r : ℝ) * (ε : ℝ) ^ 2 ≤ r * (ε : ℝ) ^ 2 * (L : ℝ) ^ 3 :=
            le_mul_of_one_le_right (by positivity) hL3
          linarith
        _ = ((ε : ℝ) ^ 2 + 256) * r * (L : ℝ) ^ 3 := by ring
        _ ≤ ((ε : ℝ) ^ 2 + 256) * (Q.card + n + 1) * (L : ℝ) ^ 3 := by gcongr
    have hrw : (1 + 256 / (ε : ℝ) ^ 2) = ((ε : ℝ) ^ 2 + 256) / (ε : ℝ) ^ 2 := by
      field_simp
    rw [hrw, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hε2]
    linarith
  · -- The planted cut.
    set U := signShore z
    set D := univ.filter fun e => cross U e = 1
    set Bad := univ.filter fun e => e ∉ J ∨ P e e = 1
    have hcutG : G.cut U = ∑ e ∈ D, ((w e : ℚ) : ℝ) := by
      rw [hGdef, cut_ofWeights, dotProduct, Rat.cast_sum, sum_filter]
      refine sum_congr rfl fun e _ => ?_
      rcases cross_zero_or_one U e with h | h <;> simp [h]
    have hD : (D.card : ℝ) = (unitComplete n).cut U := by
      rw [unitComplete_cut_eq_dot, dotProduct, Rat.cast_sum, card_eq_sum_ones, Nat.cast_sum,
        sum_filter]
      refine sum_congr rfl fun e _ => ?_
      rcases cross_zero_or_one U e with h | h <;> simp [h]
    have hDlow : (n : ℝ) ^ 2 / 4 - n ≤ D.card := by
      have h4 := four_mul_unitComplete_cut_signShore z
      rw [hD]
      linarith
    have hgood : ∀ e ∈ D \ Bad, 2 / (1 + (ε : ℝ)) ≤ ((w e : ℚ) : ℝ) := by
      intro e he
      rw [mem_sdiff, mem_filter, mem_filter] at he
      have hb : e ∈ J ∧ P e e ≠ 1 := by
        have := he.2
        push Not at this
        exact this (mem_univ e)
      have := hw_cross e hb.1 hb.2 he.1.2
      have hc : (((2 / (1 + ε) : ℚ)) : ℝ) ≤ ((w e : ℚ) : ℝ) := by exact_mod_cast this
      push_cast at hc
      exact hc
    have hcard : (D.card : ℝ) ≤ (D \ Bad).card + Bad.card := by
      exact_mod_cast card_le_card_sdiff_add_card
    have hfac : 0 < 2 / (1 + (ε : ℝ)) := by positivity
    calc 2 / (1 + (ε : ℝ)) * ((n : ℝ) ^ 2 / 4 - n - Bad.card)
        ≤ 2 / (1 + (ε : ℝ)) * ((D \ Bad).card : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ hfac.le; linarith
      _ = ∑ _e ∈ D \ Bad, 2 / (1 + (ε : ℝ)) := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ e ∈ D \ Bad, ((w e : ℚ) : ℝ) := sum_le_sum hgood
      _ ≤ ∑ e ∈ D, ((w e : ℚ) : ℝ) :=
          sum_le_sum_of_subset_of_nonneg sdiff_subset fun e _ _ => by
            exact_mod_cast (hw_pos e).1.le
      _ = G.cut U := hcutG.symm

end CutQueryComplexity.MaxCutLowerBound
