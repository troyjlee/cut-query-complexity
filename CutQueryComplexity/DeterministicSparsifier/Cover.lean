import CutQueryComplexity.DeterministicSparsifier.Interface

/-! # Covering spread rows: the public lists (det-sparsifier.tex, Lemma 9, `lem:cover`)

This file proves the existence part of Lemma 9 (`lem:cover`): for every `2 ≤ s ≤ |U| ≤ n` there
is a public list of `4 s L` subsets of `U` (`L = logLen n = ⌈log₂(2n)⌉`), each of size at most
`5|U|/s`, such that every probability row `x` on `U` with entries at most `1/s` puts mass at
least `1/(2s)` on at least half of the list. The constant is `Ccov = 4`
(`exists_coverProvider`, `coverProvider_coverLists`).

The proof follows the paper in two steps.

* **Three-quarter hitting lists** (`exists_threeQuarter`). There are `k = 4 s L` subsets of
  `U`, each of size at most `z = ⌈4|U|/s⌉ ≤ 5|U|/s`, such that every `s`-subset of `U` meets at
  least three quarters of them (`ThreeQuarter`). The paper argues with uniformly random sets of
  size `min{|U|, z}` and Chernoff's inequality; we count instead. Each set is the image of a
  `z`-tuple of elements of `U`. A tuple avoids a fixed `s`-subset `A` for a fraction
  `((|U| − s)/|U|)^z ≤ e^{−sz/|U|} ≤ e^{−4} ≤ 1/32` of all tuples (`miss_pow_le`). Tuples of
  `k = 4j` sets (`j = sL`) in which at least `j + 1` sets miss `A` number at most
  `C(k, j+1) (1/32)^{j+1}` times all tuples (`card_filter_many_le`), and there are at most
  `C(|U|, s) ≤ |U|^s ≤ 2^{sL}` sets `A`; the total fraction of bad tuples is at most
  `2^j · 16^j · 32^{−(j+1)} = 1/32 < 1` (`bad_count_lt`). So a good tuple of tuples exists, and
  `Classical.choose` fixes one; it depends only on `n`, `s` and `U` (the paper fixes the first
  valid list in a public order).
* **From hitting `s`-subsets to capped rows** (`half_heavy_of_threeQuarter`). The paper uses
  that the capped simplex `{x : Σ x = 1, 0 ≤ x ≤ 1/s}` is the convex hull of the uniform
  measures on `s`-subsets and that `x ↦ avg_Z min{1, s·x(Z)}` is concave. We use the equivalent
  linear-programming form of the same fact (`exists_subset_sum_le`): for every weight `d`, some
  `s`-subset `A` (one minimizing `Σ_{u∈A} d u`) satisfies `Σ_{u∈A} d u ≤ s · Σ_{u∈U} x u d u`.
  Applied to `d u = #{bad sets containing u}`, where a set `Z` of the list is bad when
  `x(Z) < 1/(2s)`: if more than half the list were bad, then fewer than half of the bad sets
  would meet `A`, so more than a quarter of the list would miss `A`.

## Deviations from the paper's proof (the statement is unchanged)

* The sets of the list are images of `z`-tuples, so they have size *at most*
  `z = ⌈4|U|/s⌉` (hence at most `5|U|/s`, as Lemma 9 requires) rather than exactly
  `min{|U|, z}`; the list has length exactly `4 s L`, i.e. the paper's constant `C` is `4`.
* Existence is shown by counting instead of Chernoff's inequality, and the concavity step by the
  exchange (linear-programming) argument above instead of extreme points.
-/

set_option autoImplicit false

namespace CutQueryComplexity.DeterministicSparsifier.Cover

open Finset

section Hitting

variable {α : Type} [DecidableEq α]

/-- Every `s`-subset `A ⊆ U` meets at least three quarters of the sets `Z i`, `i : ι` (counted
over the index type, i.e. with multiplicity): at most a quarter of them are disjoint from `A`.
This is the property of the list fixed in the proof of Lemma 9 (`lem:cover`). -/
def ThreeQuarter {ι : Type} [Fintype ι] (s : ℕ) (U : Finset α) (Z : ι → Finset α) : Prop :=
  ∀ A ⊆ U, A.card = s → 4 * (univ.filter fun i => Disjoint (Z i) A).card ≤ Fintype.card ι

/-- Linear-programming step of Lemma 9 (`lem:cover`): a linear function is minimized over the
capped simplex `{x : Σ_U x = 1, 0 ≤ x ≤ 1/s}` at the uniform measure of an `s`-subset. For every
weight `d` there is an `s`-subset `A ⊆ U` (one minimizing `Σ_{u∈A} d u`) with
`Σ_{u∈A} d u ≤ s · Σ_{u∈U} x u · d u`. -/
theorem exists_subset_sum_le (s : ℕ) (U : Finset α) (hs : 1 ≤ s) (hsU : s ≤ U.card)
    (d x : α → ℝ) (hx0 : ∀ u ∈ U, 0 ≤ x u) (hx1 : ∑ u ∈ U, x u = 1)
    (hxs : ∀ u ∈ U, x u ≤ 1 / s) :
    ∃ A ⊆ U, A.card = s ∧ ∑ u ∈ A, d u ≤ s * ∑ u ∈ U, x u * d u := by
  obtain ⟨A, hA, hmin⟩ := (U.powersetCard s).exists_min_image (fun A => ∑ u ∈ A, d u)
    (powersetCard_nonempty.2 hsU)
  rw [mem_powersetCard] at hA
  obtain ⟨hAU, hAcard⟩ := hA
  -- Exchange: every element of `A` is at most every element of `U \ A`.
  have hex : ∀ a ∈ A, ∀ b ∈ U, b ∉ A → d a ≤ d b := by
    intro a ha b hb hbA
    have hbA' : b ∉ A.erase a := fun h => hbA (mem_of_mem_erase h)
    have hmem : insert b (A.erase a) ∈ U.powersetCard s := by
      rw [mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro y hy
        rw [mem_insert] at hy
        rcases hy with rfl | hy
        · exact hb
        · exact hAU (mem_of_mem_erase hy)
      · rw [card_insert_of_notMem hbA', card_erase_of_mem ha, hAcard]
        omega
    have h1 := hmin _ hmem
    rw [sum_insert hbA'] at h1
    have h2 := sum_erase_add A d ha
    linarith
  have hAne : A.Nonempty := by
    rw [← card_pos, hAcard]
    omega
  obtain ⟨a₀, ha₀, hmax⟩ := A.exists_max_image d hAne
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  -- Each term of `s Σ_U x d − Σ_A d` dominates the same term with `d` replaced by `d a₀`.
  have h1 : ∑ u ∈ A, ((s : ℝ) * x u - 1) * d a₀ ≤ ∑ u ∈ A, ((s : ℝ) * x u - 1) * d u := by
    refine sum_le_sum fun u hu => ?_
    have hxu : (s : ℝ) * x u - 1 ≤ 0 := by
      have := hxs u (hAU hu)
      rw [le_div_iff₀ hs0] at this
      linarith
    exact mul_le_mul_of_nonpos_left (hmax u hu) hxu
  have h2 : ∑ u ∈ U \ A, (s : ℝ) * x u * d a₀ ≤ ∑ u ∈ U \ A, (s : ℝ) * x u * d u := by
    refine sum_le_sum fun u hu => ?_
    rw [mem_sdiff] at hu
    exact mul_le_mul_of_nonneg_left (hex a₀ ha₀ u hu.1 hu.2)
      (mul_nonneg hs0.le (hx0 u hu.1))
  -- The left-hand sides add up to `d a₀ · (s Σ_U x − |A|) = 0`.
  have hsplit_x : ∑ u ∈ U \ A, x u + ∑ u ∈ A, x u = 1 := by rw [sum_sdiff hAU, hx1]
  have hsplit_xd : ∑ u ∈ U \ A, x u * d u + ∑ u ∈ A, x u * d u = ∑ u ∈ U, x u * d u :=
    sum_sdiff hAU
  have e1 : ∑ u ∈ A, ((s : ℝ) * x u - 1) * d a₀ = ((s : ℝ) * ∑ u ∈ A, x u - s) * d a₀ := by
    rw [← sum_mul, sum_sub_distrib, ← mul_sum, sum_const, hAcard, nsmul_eq_mul, mul_one]
  have e2 : ∑ u ∈ U \ A, (s : ℝ) * x u * d a₀ = (s : ℝ) * (∑ u ∈ U \ A, x u) * d a₀ := by
    rw [← sum_mul, ← mul_sum]
  have e3 : ∑ u ∈ A, ((s : ℝ) * x u - 1) * d u = (s : ℝ) * ∑ u ∈ A, x u * d u - ∑ u ∈ A, d u := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun u _ => by ring
  have e4 : ∑ u ∈ U \ A, (s : ℝ) * x u * d u = (s : ℝ) * ∑ u ∈ U \ A, x u * d u := by
    rw [mul_sum]
    exact sum_congr rfl fun u _ => by ring
  refine ⟨A, hAU, hAcard, ?_⟩
  have key : ((s : ℝ) * ∑ u ∈ A, x u - s) * d a₀ + (s : ℝ) * (∑ u ∈ U \ A, x u) * d a₀ = 0 := by
    have : (s : ℝ) * ∑ u ∈ A, x u - s + (s : ℝ) * (∑ u ∈ U \ A, x u) = 0 := by
      have : (s : ℝ) * (∑ u ∈ U \ A, x u + ∑ u ∈ A, x u) = s := by rw [hsplit_x, mul_one]
      linarith
    rw [← add_mul, this, zero_mul]
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h1
  rw [e4] at h2
  rw [← hsplit_xd]
  linarith

/-- Lemma 9 (`lem:cover`), the concavity step: if every `s`-subset of `U` meets at least three
quarters of the sets `Z i ⊆ U`, then every probability row `x` on `U` with entries at most `1/s`
puts mass at least `1/(2s)` on at least half of the sets (counted over the index type).

The paper derives this from concavity of `x ↦ avg_i min{1, s·x(Z i)}` on the capped simplex,
whose extreme points are uniform measures on `s`-subsets. We use the equivalent
linear-programming form `exists_subset_sum_le` with `d u = #{i bad : u ∈ Z i}`. -/
theorem half_heavy_of_threeQuarter {ι : Type} [Fintype ι] (s : ℕ) (U : Finset α)
    (Z : ι → Finset α) (hs : 1 ≤ s) (hsU : s ≤ U.card) (hZU : ∀ i, Z i ⊆ U)
    (h3 : ThreeQuarter s U Z) (x : α → ℝ) (hx0 : ∀ u ∈ U, 0 ≤ x u) (hx1 : ∑ u ∈ U, x u = 1)
    (hxs : ∀ u ∈ U, x u ≤ 1 / s) :
    Fintype.card ι ≤ 2 * (univ.filter fun i => 1 / (2 * s : ℝ) ≤ ∑ u ∈ Z i, x u).card := by
  -- `G`: the good sets; `B`: the bad sets, carrying less than `1/(2s)` of the mass.
  set G := univ.filter fun i => 1 / (2 * s : ℝ) ≤ ∑ u ∈ Z i, x u with hG
  set B := univ.filter fun i => ¬ (1 / (2 * s : ℝ) ≤ ∑ u ∈ Z i, x u) with hB
  have hcard : G.card + B.card = Fintype.card ι := by
    rw [hG, hB, ← card_univ]
    exact card_filter_add_card_filter_not _
  by_contra hlt
  rw [not_le] at hlt
  have hB2 : Fintype.card ι < 2 * B.card := by omega
  have hBne : B.Nonempty := by
    rw [← card_pos]
    omega
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  -- `d u`: the number of bad sets containing `u`.
  set d : α → ℝ := fun u => ((B.filter fun i => u ∈ Z i).card : ℝ) with hd
  obtain ⟨A, hAU, hAcard, hAle⟩ := exists_subset_sum_le s U hs hsU d x hx0 hx1 hxs
  -- Double counting: `Σ_{u∈U} x u d u = Σ_{i∈B} x(Z i)`.
  have hswap : ∑ u ∈ U, x u * d u = ∑ i ∈ B, ∑ u ∈ Z i, x u := by
    have h1 : ∀ u, x u * d u = ∑ i ∈ B, if u ∈ Z i then x u else 0 := by
      intro u
      rw [← sum_filter, sum_const, nsmul_eq_mul, hd, mul_comm]
    simp_rw [h1]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 (hZU i)]
  -- The bad sets carry less than `|B|/(2s)` in total.
  have hlight : ∑ i ∈ B, ∑ u ∈ Z i, x u < ∑ _i ∈ B, 1 / (2 * s : ℝ) :=
    sum_lt_sum_of_nonempty hBne fun i hi => by
      rw [hB, mem_filter] at hi
      exact lt_of_not_ge hi.2
  rw [sum_const, nsmul_eq_mul] at hlight
  -- Double counting: `Σ_{u∈A} d u ≥ #{i ∈ B : Z i meets A}`.
  have hmeet : (B.filter fun i => ¬ Disjoint (Z i) A).card ≤
      ∑ u ∈ A, (B.filter fun i => u ∈ Z i).card := by
    rw [card_filter]
    simp_rw [card_filter]
    rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    by_cases h : Disjoint (Z i) A
    · rw [ite_eq_right (not_not_intro h)]
      exact Nat.zero_le _
    · rw [ite_eq_left h, ← card_filter]
      rw [not_disjoint_iff] at h
      obtain ⟨u, huZ, huA⟩ := h
      exact card_pos.2 ⟨u, mem_filter.2 ⟨huA, huZ⟩⟩
  have hmeet' : ((B.filter fun i => ¬ Disjoint (Z i) A).card : ℝ) ≤ ∑ u ∈ A, d u := by
    simp only [hd]
    exact_mod_cast hmeet
  -- Hence fewer than half of the bad sets meet `A`.
  have hhalf : 2 * (B.filter fun i => ¬ Disjoint (Z i) A).card < B.card := by
    have h : ((B.filter fun i => ¬ Disjoint (Z i) A).card : ℝ) < B.card / 2 := by
      calc ((B.filter fun i => ¬ Disjoint (Z i) A).card : ℝ) ≤ ∑ u ∈ A, d u := hmeet'
        _ ≤ s * ∑ u ∈ U, x u * d u := hAle
        _ = s * ∑ i ∈ B, ∑ u ∈ Z i, x u := by rw [hswap]
        _ < s * (B.card * (1 / (2 * s : ℝ))) := by gcongr
        _ = B.card / 2 := by field_simp
    have h' : (2 * (B.filter fun i => ¬ Disjoint (Z i) A).card : ℝ) < B.card := by linarith
    exact_mod_cast h'
  -- So more than a quarter of the list misses `A`, contradicting `ThreeQuarter`.
  have hsplitB := card_filter_add_card_filter_not (s := B) (fun i => Disjoint (Z i) A)
  have hmono : (B.filter fun i => Disjoint (Z i) A).card ≤
      (univ.filter fun i => Disjoint (Z i) A).card :=
    card_le_card (filter_subset_filter _ (subset_univ B))
  have h4 := h3 A hAU hAcard
  omega

end Hitting

section Counting

/-- Tuples `T : ι → β` with all values in `X` that have at least `m` coordinates in `Y` number
at most `C(|ι|, m) · |Y|^m · |X|^{|ι| − m}`: choose `m` such coordinates, then the values. This
replaces Chernoff's inequality in the proof of Lemma 9 (`lem:cover`). -/
theorem card_filter_many_le {ι β : Type} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (X Y : Finset β) (m : ℕ) :
    ((Fintype.piFinset fun _ : ι => X).filter
        (fun T => m ≤ (univ.filter fun i => T i ∈ Y).card)).card
      ≤ (Fintype.card ι).choose m * (Y.card ^ m * X.card ^ (Fintype.card ι - m)) := by
  calc _ ≤ (((univ : Finset ι).powersetCard m).biUnion fun I =>
        Fintype.piFinset fun i => if i ∈ I then Y else X).card := by
          apply card_le_card
          intro T hT
          rw [mem_filter, Fintype.mem_piFinset] at hT
          obtain ⟨hTX, hmT⟩ := hT
          obtain ⟨I, hIsub, hIcard⟩ := exists_subset_card_eq hmT
          rw [mem_biUnion]
          refine ⟨I, mem_powersetCard.2 ⟨subset_univ _, hIcard⟩, ?_⟩
          rw [Fintype.mem_piFinset]
          intro i
          split_ifs with hi
          · exact (mem_filter.1 (hIsub hi)).2
          · exact hTX i
    _ ≤ ∑ I ∈ (univ : Finset ι).powersetCard m,
          (Fintype.piFinset fun i => if i ∈ I then Y else X).card := card_biUnion_le
    _ = ∑ _I ∈ (univ : Finset ι).powersetCard m, Y.card ^ m * X.card ^ (Fintype.card ι - m) := by
          refine sum_congr rfl fun I hI => ?_
          rw [mem_powersetCard] at hI
          rw [Fintype.card_piFinset]
          have : ∀ i, (if i ∈ I then Y else X).card = if i ∈ I then Y.card else X.card := by
            intro i
            split_ifs <;> rfl
          simp_rw [this]
          rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter, hI.2,
            filter_not, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (subset_univ I),
            card_univ, hI.2]
    _ = _ := by rw [sum_const, card_powersetCard, card_univ, smul_eq_mul]

/-- `e^{−4} ≤ 1/32`, from `e ≥ 1 + 1 + 1/2` (`Real.quadratic_le_exp_of_nonneg`). -/
theorem exp_neg_four_le : Real.exp (-4) ≤ 1 / 32 := by
  have he : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have := Real.quadratic_le_exp_of_nonneg (x := 1) zero_le_one
    norm_num at this
    linarith
  have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h32 : (32 : ℝ) ≤ Real.exp 4 := by
    rw [h4]
    calc (32 : ℝ) ≤ (5 / 2) ^ 4 := by norm_num
      _ ≤ Real.exp 1 ^ 4 := by gcongr
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) h32

/-- The miss probability in Lemma 9 (`lem:cover`): among the `N^z` tuples of `z` elements of an
`N`-set, those avoiding a fixed `s`-subset number `(N − s)^z ≤ e^{−sz/N} N^z ≤ N^z / 32` when
`sz ≥ 4N`. -/
theorem miss_pow_le (N s z : ℕ) (hsN : s ≤ N) (hN : 0 < N) (hz : (4 * N : ℝ) ≤ s * z) :
    ((N - s : ℕ) : ℝ) ^ z ≤ (N : ℝ) ^ z / 32 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Nat.cast_sub hsN]
  have h1 : ((N : ℝ) - s) = N * (1 - s / N) := by
    field_simp
  rw [h1, mul_pow]
  have hp0 : 0 ≤ 1 - (s : ℝ) / N := by
    rw [sub_nonneg, div_le_one hN0]
    exact_mod_cast hsN
  have h2 : (1 - (s : ℝ) / N) ^ z ≤ 1 / 32 := by
    calc (1 - (s : ℝ) / N) ^ z ≤ (Real.exp (-((s : ℝ) / N))) ^ z := by
          gcongr
          linarith [Real.add_one_le_exp (-((s : ℝ) / N))]
      _ = Real.exp (z * (-((s : ℝ) / N))) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-4) := by
          apply Real.exp_le_exp.2
          have : (4 : ℝ) ≤ z * ((s : ℝ) / N) := by
            rw [mul_div_assoc', le_div_iff₀ hN0]
            linarith
          linarith
      _ ≤ 1 / 32 := exp_neg_four_le
  calc (N : ℝ) ^ z * (1 - (s : ℝ) / N) ^ z ≤ (N : ℝ) ^ z * (1 / 32) := by gcongr
    _ = (N : ℝ) ^ z / 32 := by ring

/-- The union bound of Lemma 9 (`lem:cover`): with `k = 4j`, `j = sL` and `N ≤ 2^L`, the bad
tuples (some `s`-subset is missed by at least `j + 1` of the `k` sets) are fewer than all
`(N^z)^k` tuples, since `C(N, s) · C(k, j+1) · (1/32)^{j+1} ≤ 2^j · 16^j · 32^{−(j+1)} < 1`. -/
theorem bad_count_lt (N s L z : ℕ) (hs : 2 ≤ s) (hsN : s ≤ N) (hL : 1 ≤ L) (hNL : N ≤ 2 ^ L)
    (hz : (4 * N : ℝ) ≤ s * z) :
    N.choose s * ((4 * (s * L)).choose (s * L + 1) *
      (((N - s) ^ z) ^ (s * L + 1) * (N ^ z) ^ (4 * (s * L) - (s * L + 1))))
      < (N ^ z) ^ (4 * (s * L)) := by
  set j := s * L with hj
  have hj1 : 1 ≤ j := by
    rw [hj]
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hN : 0 < N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hb : (0 : ℝ) < (N : ℝ) ^ z := by positivity
  have ha : ((N - s : ℕ) : ℝ) ^ z ≤ (N : ℝ) ^ z / 32 := miss_pow_le N s z hsN hN hz
  have hC1 : (N.choose s : ℝ) ≤ 2 ^ j := by
    have h : N.choose s ≤ 2 ^ j := by
      calc N.choose s ≤ N ^ s := Nat.choose_le_pow N s
        _ ≤ (2 ^ L) ^ s := Nat.pow_le_pow_left hNL s
        _ = 2 ^ j := by rw [← pow_mul, hj, mul_comm]
    exact_mod_cast h
  have hC2 : ((4 * j).choose (j + 1) : ℝ) ≤ 16 ^ j := by
    have h : (4 * j).choose (j + 1) ≤ 16 ^ j := by
      calc (4 * j).choose (j + 1) ≤ 2 ^ (4 * j) := Nat.choose_le_two_pow _ _
        _ = 16 ^ j := by rw [pow_mul]; norm_num
    exact_mod_cast h
  have hsplit : ((N : ℝ) ^ z) ^ (4 * j) =
      ((N : ℝ) ^ z) ^ (j + 1) * ((N : ℝ) ^ z) ^ (4 * j - (j + 1)) := by
    rw [← pow_add]
    congr 1
    omega
  have h2_16 : (2 : ℝ) ^ j * 16 ^ j = 32 ^ j := by
    rw [← mul_pow]
    norm_num
  rw [← Nat.cast_lt (α := ℝ)]
  push_cast
  calc (N.choose s : ℝ) * (((4 * j).choose (j + 1) : ℝ) *
        ((((N - s : ℕ) : ℝ) ^ z) ^ (j + 1) * ((N : ℝ) ^ z) ^ (4 * j - (j + 1))))
      ≤ 2 ^ j * (16 ^ j * (((N : ℝ) ^ z / 32) ^ (j + 1) * ((N : ℝ) ^ z) ^ (4 * j - (j + 1)))) := by
        gcongr
    _ = ((N : ℝ) ^ z) ^ (4 * j) / 32 := by
        rw [hsplit, div_pow, pow_succ (32 : ℝ) j, ← mul_assoc, h2_16]
        field_simp
    _ < ((N : ℝ) ^ z) ^ (4 * j) := by
        have := pow_pos hb (4 * j)
        linarith

variable {α : Type} [DecidableEq α]

/-- `L = logLen n ≥ 1` once `n ≥ 1`. -/
theorem one_le_logLen {n : ℕ} (hn : 1 ≤ n) : 1 ≤ logLen n :=
  Nat.clog_pos (by norm_num) (by omega)

/-- Lemma 9 (`lem:cover`), first step of the proof: for `2 ≤ s ≤ |U| ≤ n` there is a list of
`k = 4 s L` subsets of `U` (`L = logLen n`), each of size at most `⌈4|U|/s⌉ ≤ 5|U|/s`, such that
every `s`-subset of `U` meets at least three quarters of the sets of the list.

Each set is the image of a `z`-tuple of elements of `U`, `z = ⌈4|U|/s⌉`; existence is by
counting tuples of tuples (`card_filter_many_le`, `bad_count_lt`). -/
theorem exists_threeQuarter (n s : ℕ) (U : Finset α) (hs : 2 ≤ s) (hsU : s ≤ U.card)
    (hUn : U.card ≤ n) :
    ∃ Z : Fin (4 * s * logLen n) → Finset α,
      (∀ i, Z i ⊆ U ∧ ((Z i).card : ℝ) ≤ 5 * U.card / s) ∧ ThreeQuarter s U Z := by
  set N := U.card with hN
  set L := logLen n with hL
  set z : ℕ := ⌈(4 * N : ℝ) / s⌉₊ with hz
  set j := s * L with hj
  have hk : 4 * s * L = 4 * j := by rw [hj, mul_assoc]
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hL1 : 1 ≤ L := one_le_logLen (by omega)
  have hNL : N ≤ 2 ^ L :=
    le_trans hUn (le_trans (by omega) (Nat.le_pow_clog (by norm_num : 1 < 2) (2 * n)))
  have hzN : (4 * N : ℝ) ≤ s * z := by
    have h := Nat.le_ceil ((4 * N : ℝ) / s)
    rw [div_le_iff₀ hs0] at h
    linarith
  have hz5 : (z : ℝ) ≤ 5 * N / s := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 4 * N / s)
    have h2 : (1 : ℝ) ≤ N / s := by
      rw [le_div_iff₀ hs0, one_mul]
      exact_mod_cast hsU
    have h3 : (5 * N : ℝ) / s = 4 * N / s + N / s := by ring
    rw [← hz] at h1
    linarith
  rw [hk]
  -- The sample space: `4j`-tuples of `z`-tuples of elements of `U`.
  set X : Finset (Fin z → α) := Fintype.piFinset fun _ => U with hX
  set S : Finset (Fin (4 * j) → Fin z → α) := Fintype.piFinset fun _ => X with hS
  set Y : Finset α → Finset (Fin z → α) := fun A => Fintype.piFinset fun _ => U \ A with hY
  set bad : Finset α → Finset (Fin (4 * j) → Fin z → α) := fun A =>
    S.filter fun T => j + 1 ≤ (univ.filter fun i => T i ∈ Y A).card with hbad
  have hXcard : X.card = N ^ z := by
    rw [hX, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  have hScard : S.card = (N ^ z) ^ (4 * j) := by
    rw [hS, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, hXcard]
  have hbadcard : ∀ A ∈ U.powersetCard s, (bad A).card ≤
      (4 * j).choose (j + 1) * (((N - s) ^ z) ^ (j + 1) * (N ^ z) ^ (4 * j - (j + 1))) := by
    intro A hA
    rw [mem_powersetCard] at hA
    have hYcard : (Y A).card = (N - s) ^ z := by
      rw [hY]
      simp only
      rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
        card_sdiff_of_subset hA.1, hA.2]
    have h := card_filter_many_le (ι := Fin (4 * j)) X (Y A) (j + 1)
    rw [hYcard, hXcard, Fintype.card_fin] at h
    exact h
  have hlt : ((U.powersetCard s).biUnion bad).card < S.card := by
    calc ((U.powersetCard s).biUnion bad).card ≤ ∑ A ∈ U.powersetCard s, (bad A).card :=
          card_biUnion_le
      _ ≤ ∑ _A ∈ U.powersetCard s, (4 * j).choose (j + 1) *
            (((N - s) ^ z) ^ (j + 1) * (N ^ z) ^ (4 * j - (j + 1))) := sum_le_sum hbadcard
      _ = N.choose s * ((4 * j).choose (j + 1) *
            (((N - s) ^ z) ^ (j + 1) * (N ^ z) ^ (4 * j - (j + 1)))) := by
          rw [sum_const, card_powersetCard, smul_eq_mul]
      _ < (N ^ z) ^ (4 * j) := bad_count_lt N s L z hs hsU hL1 hNL hzN
      _ = S.card := hScard.symm
  obtain ⟨T, hTS, hTnot⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hTU : ∀ i j', T i j' ∈ U := fun i j' =>
    Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 hTS i) j'
  refine ⟨fun i => univ.image (T i), fun i => ⟨?_, ?_⟩, ?_⟩
  · intro u hu
    obtain ⟨j', _, rfl⟩ := mem_image.1 hu
    exact hTU i j'
  · calc ((univ.image (T i)).card : ℝ) ≤ z := by
          have : (univ.image (T i)).card ≤ z :=
            (card_image_le).trans (by rw [card_univ, Fintype.card_fin])
          exact_mod_cast this
      _ ≤ 5 * N / s := hz5
  · intro A hAU hAcard
    have hA : A ∈ U.powersetCard s := mem_powersetCard.2 ⟨hAU, hAcard⟩
    have hTA : T ∉ bad A := fun h => hTnot (mem_biUnion.2 ⟨A, hA, h⟩)
    have hfilt : (univ.filter fun i => Disjoint (univ.image (T i)) A) =
        univ.filter fun i => T i ∈ Y A := by
      ext i
      simp only [mem_filter, mem_univ, true_and, hY, Fintype.mem_piFinset, mem_sdiff]
      constructor
      · intro hd j'
        exact ⟨hTU i j', fun hj' => disjoint_left.1 hd (mem_image_of_mem _ (mem_univ j')) hj'⟩
      · intro h
        rw [disjoint_left]
        intro u hu
        obtain ⟨j', _, rfl⟩ := mem_image.1 hu
        exact (h j').2
    rw [Fintype.card_fin, hfilt]
    have hnot : ¬ (j + 1 ≤ (univ.filter fun i => T i ∈ Y A).card) := fun h =>
      hTA (by rw [hbad]; exact mem_filter.2 ⟨hTS, h⟩)
    omega

end Counting

section Lists

variable {α : Type} [DecidableEq α]

/-- Counting a filtered `List.ofFn` by indices. -/
theorem length_filter_ofFn {β : Type} {k : ℕ} (f : Fin k → β) (p : β → Bool) :
    ((List.ofFn f).filter p).length = (univ.filter fun i => p (f i) = true).card := by
  rw [List.ofFn_eq_map, List.filter_map, List.length_map, Fin.univ_def]
  simp only [Finset.card_def, Finset.filter_val, Multiset.filter_coe, Multiset.coe_card]
  rfl

/-- A list `List.ofFn Z` of `k ≥ 1` subsets of `U` of size at most `5|U|/s` such that every
`s`-subset of `U` meets at least three quarters of them is a covering list of Lemma 9
(`lem:cover`). -/
theorem coverList_ofFn (s : ℕ) (U : Finset α) {k : ℕ} (Z : Fin k → Finset α) (hk : 0 < k)
    (hs : 1 ≤ s) (hsU : s ≤ U.card) (hZ : ∀ i, Z i ⊆ U ∧ ((Z i).card : ℝ) ≤ 5 * U.card / s)
    (h3 : ThreeQuarter s U Z) : CoverList s U (List.ofFn Z) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Ne, List.ofFn_eq_nil_iff]
    omega
  · intro Y hY
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hY
    exact hZ i
  · intro x hx0 hx1 hxs
    rw [List.length_ofFn, length_filter_ofFn]
    have h := half_heavy_of_threeQuarter s U Z hs hsU (fun i => (hZ i).1) h3 x hx0 hx1 hxs
    rw [Fintype.card_fin] at h
    simpa only [decide_eq_true_eq] using h

/-- The public lists of Lemma 9 (`lem:cover`): for `2 ≤ s ≤ |U| ≤ n`, the list of `4 s L`
subsets fixed by `Classical.choose` from `exists_threeQuarter` (so it depends only on `n`, `s`
and `U`); the list `[U]` for other parameters (never used). -/
noncomputable def coverLists (n s : ℕ) (U : Finset α) : List (Finset α) :=
  if h : 2 ≤ s ∧ s ≤ U.card ∧ U.card ≤ n then
    List.ofFn (Classical.choose (exists_threeQuarter n s U h.1 h.2.1 h.2.2))
  else [U]

/-- Lemma 9 (`lem:cover`), the public lists: `coverLists n` is a covering provider with constant
`Ccov = 4`, i.e. for `2 ≤ s ≤ |U| ≤ n` the list `coverLists n s U` is a covering list of length
`4 s L`. -/
theorem coverProvider_coverLists (n : ℕ) : CoverProvider 4 n (coverLists (α := α) n) := by
  intro s U hs hsU hUn
  have h : 2 ≤ s ∧ s ≤ U.card ∧ U.card ≤ n := ⟨hs, hsU, hUn⟩
  rw [coverLists, dite_eq_left h]
  obtain ⟨hZ, h3⟩ := Classical.choose_spec (exists_threeQuarter n s U h.1 h.2.1 h.2.2)
  have hL := one_le_logLen (n := n) (by omega)
  have hk : 0 < 4 * s * logLen n := Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) hL
  exact ⟨coverList_ofFn s U _ hk (by omega) hsU hZ h3, by rw [List.length_ofFn]⟩

end Lists

/-- Lemma 9 (`lem:cover`), existence of the public lists, with the absolute constant
`Ccov = 4` chosen before `α` and `n`: for every `2 ≤ s ≤ |U| ≤ n` the list `lists s U` is a
nonempty list of at most `4 s L` subsets of `U` (`L = logLen n`), each of size at most `5|U|/s`,
such that every probability row on `U` with entries at most `1/s` puts mass at least `1/(2s)`
on at least half of the list. -/
theorem exists_coverProvider : ∃ Ccov : ℕ, ∀ (α : Type) [DecidableEq α] (n : ℕ),
    ∃ lists : ℕ → Finset α → List (Finset α), CoverProvider Ccov n lists :=
  ⟨4, fun _ _ n => ⟨coverLists n, coverProvider_coverLists n⟩⟩

end CutQueryComplexity.DeterministicSparsifier.Cover
