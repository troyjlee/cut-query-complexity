import CutQueryComplexity.StarContraction2022.Recovery.Decode

/-! # Bilinear anticoncentration

Milestone M2, step 1 of `docs/RANDOMIZED_GOMORY_HU_PLAN.md`. This replaces the quadratic
Littlewood–Offord theorem of Kwan and Sauermann in [LS] Lemma 2: the tests of [LS] are rectangles
`e(U, Z)` with `U` red and `Z` blue, so the form is bilinear, and only polynomial decay is used.

For an integer matrix `A : R → B → ℤ` the test `(U, Z)` has value `bilin A U Z = ∑_{u ∈ U, z ∈ Z} A u z`.
If `A` has `m ≥ 1` nonzero entries `A (row i) (col i)` in distinct rows and columns, then for every
`a` at most `min (3/4, 32 m^{-1/4})` of all `2^{|R| + |B|}` tests take the value `a`
(`level_card_le_three_quarters`, `level_card_le_rpow`).

The only probabilistic input is Erdős's count (`StarContraction2022.Recovery.collision_square_bound`):
a level set of `∑_{u ∈ U} w u` has at most `2^{|R|} / √(k + 1)` members when `w` has `k` nonzero
coordinates. Write `w_Z(u) = ∑_{z ∈ Z} A u z`, so that `bilin A U Z = ∑_{u ∈ U} w_Z(u)`, and let
`D = ⌊√m⌋ + 1`.

* **Heavy rows** (`level_card_le_heavy`): each row with at least `D` nonzeros is zeroed by at most a
  `1/√(D+1)` fraction of the blue sides `Z`; by Markov, at most a `2/√(D+1)` fraction zero half of a
  set `H` of such rows, and every other `Z` leaves `|H|/2` nonzero coordinates. Heavy columns are
  the transpose.
* **Light rows and columns** (`level_card_le_light`): a greedy choice gives `s ≥ √m / 6` matched
  indices with no other nonzero entries among their rows and columns. Toggling `col i` in `Z`
  changes `w_Z(row j)` only for `j = i` among them, and one of the two states makes it nonzero.
  Averaging over the `2^s` toggles, at most a `4/s` fraction of the `Z` leave fewer than `s/4`
  nonzero coordinates (Chebyshev, from `∑_{W ⊆ S} (s - 2|W|)² = s 2^s`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CutQueryComplexity.InterblockDecode

open Finset StarContraction2022.Recovery
open scoped symmDiff
noncomputable section

variable {R B : Type} [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]

/-! ## Tests and levels -/

/-- The row vector of a blue side: `w_Z(u) = ∑_{z ∈ Z} A u z`. -/
def rowSum (A : R → B → ℤ) (Z : Finset B) (u : R) : ℤ := ∑ z ∈ Z, A u z

/-- The value `x_Uᵀ A y_Z` of the test `(U, Z)`. -/
def bilin (A : R → B → ℤ) (U : Finset R) (Z : Finset B) : ℤ := ∑ u ∈ U, rowSum A Z u

/-- The tests on which the form takes the value `a`. -/
def level (A : R → B → ℤ) (a : ℤ) : Finset (Finset R × Finset B) :=
  univ.filter fun p => bilin A p.1 p.2 = a

/-- The red sides completing a blue side `Z` to a test of value `a`. -/
def fiberCount (A : R → B → ℤ) (a : ℤ) (Z : Finset B) : ℕ :=
  (positiveLevel (rowSum A Z) a).card

theorem level_card (A : R → B → ℤ) (a : ℤ) :
    (level A a).card = ∑ Z : Finset B, fiberCount A a Z := by
  rw [level, card_filter, Fintype.sum_prod_type, sum_comm]
  simp only [fiberCount, positiveLevel, card_filter, bilin]

theorem fiberCount_le (A : R → B → ℤ) (a : ℤ) (Z : Finset B) :
    fiberCount A a Z ≤ 2 ^ Fintype.card R := by
  unfold fiberCount
  exact (card_le_univ _).trans (by rw [Fintype.card_finset])

/-- Erdős's count in real form: at most `2^{|C|} / √(k + 1)` subsets reach any level when at
least `k` coordinates are nonzero. -/
theorem positiveLevel_card_le_sqrt {C : Type} [Fintype C] [DecidableEq C] (w : C → ℤ) (a : ℤ)
    {k : ℕ} (hk : k ≤ (univ.filter fun c => w c ≠ 0).card) :
    ((positiveLevel w a).card : ℝ) ≤ 2 ^ Fintype.card C / Real.sqrt (k + 1) := by
  have h := collision_square_bound w a
  rw [Fintype.card_subtype] at h
  have hk' : (k : ℝ) + 1 ≤ ((univ.filter fun c => w c ≠ 0).card : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right hk 1
  have hs : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [le_div_iff₀ hs]
  have hN : (0 : ℝ) ≤ (positiveLevel w a).card := Nat.cast_nonneg _
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (two_ne_zero)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm (Fintype.card C) 2, pow_mul]
  norm_num
  calc ((positiveLevel w a).card : ℝ) ^ 2 * ((k : ℝ) + 1)
      ≤ ((positiveLevel w a).card : ℝ) ^ 2 * (((univ.filter fun c => w c ≠ 0).card : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hk' (by positivity)
    _ ≤ 4 ^ Fintype.card C := h

/-! ## The bound `3/4` -/

theorem rowSum_insert (A : R → B → ℤ) {Z : Finset B} {b : B} (hb : b ∉ Z) (u : R) :
    rowSum A (insert b Z) u = A u b + rowSum A Z u := sum_insert hb

/-- **At most three quarters** of the tests take any value once `A ≠ 0`. -/
theorem level_card_le_three_quarters (A : R → B → ℤ) {r : R} {b : B} (hrb : A r b ≠ 0) (a : ℤ) :
    ((level A a).card : ℝ) ≤ 3 / 4 * 2 ^ (Fintype.card R + Fintype.card B) := by
  obtain ⟨r', hr'⟩ : ∃ r', Fintype.card R = r' + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (Fintype.card_pos_iff.mpr ⟨r⟩)).symm⟩
  obtain ⟨b', hb'⟩ : ∃ b', Fintype.card B = b' + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (Fintype.card_pos_iff.mpr ⟨b⟩)).symm⟩
  have hpair : ∀ Z : Finset B, b ∉ Z →
      fiberCount A a Z + fiberCount A a (insert b Z) ≤ 2 ^ (r' + 1) + 2 ^ r' := by
    intro Z hbZ
    have hall := fun Y => fiberCount_le A a Y
    rw [hr'] at hall
    by_cases h0 : rowSum A Z r = 0
    · have h1 : rowSum A (insert b Z) r ≠ 0 := by
        rw [rowSum_insert A hbZ, h0, add_zero]; exact hrb
      have h2 := collision_card_le_half (rowSum A (insert b Z)) h1 a
      rw [hr', Nat.add_sub_cancel] at h2
      have h3 := hall Z
      unfold fiberCount
      unfold fiberCount at h3
      omega
    · have h2 := collision_card_le_half (rowSum A Z) h0 a
      rw [hr', Nat.add_sub_cancel] at h2
      have h3 := hall (insert b Z)
      unfold fiberCount
      unfold fiberCount at h3
      omega
  have huniv : (univ : Finset (Finset B)) = (insert b (univ.erase b)).powerset := by
    rw [insert_erase (mem_univ b), powerset_univ]
  have hsum : (level A a).card ≤ 2 ^ b' * (2 ^ (r' + 1) + 2 ^ r') := by
    rw [level_card, huniv, sum_powerset_insert (notMem_erase b univ), ← sum_add_distrib]
    calc ∑ Z ∈ (univ.erase b).powerset, (fiberCount A a Z + fiberCount A a (insert b Z))
        ≤ ∑ _Z ∈ (univ.erase b).powerset, (2 ^ (r' + 1) + 2 ^ r') :=
          sum_le_sum fun Z hZ => hpair Z fun h => by simpa using mem_powerset.mp hZ h
      _ = 2 ^ b' * (2 ^ (r' + 1) + 2 ^ r') := by
          rw [sum_const, card_powerset, card_erase_of_mem (mem_univ b), card_univ, hb',
            Nat.add_sub_cancel, smul_eq_mul]
  have hR : ((level A a).card : ℝ) ≤ 2 ^ b' * (2 ^ (r' + 1) + 2 ^ r') := by exact_mod_cast hsum
  refine hR.trans (le_of_eq ?_)
  rw [hr', hb']
  ring

/-! ## Heavy rows -/

/-- The rows of `H` that a blue side zeroes. -/
def zeroRows (A : R → B → ℤ) (H : Finset R) (Z : Finset B) : ℕ :=
  (H.filter fun r => rowSum A Z r = 0).card

/-- **Heavy rows**: if every row of `H` has at least `D` nonzero entries, at most a
`2/√(D+1) + 1/√(|H|/2 + 1)` fraction of the tests take any value. -/
theorem level_card_le_heavy (A : R → B → ℤ) (a : ℤ) (H : Finset R) (D : ℕ)
    (hH : ∀ r ∈ H, D ≤ (univ.filter fun b => A r b ≠ 0).card) :
    ((level A a).card : ℝ) ≤ 2 ^ (Fintype.card R + Fintype.card B) *
      (2 / Real.sqrt (D + 1) + 1 / Real.sqrt (H.card / 2 + 1)) := by
  set nR := Fintype.card R
  set nB := Fintype.card B
  set X : ℝ := 2 ^ nB / Real.sqrt (D + 1) with hX
  have hX0 : 0 ≤ X := by positivity
  -- each heavy row is zeroed by few blue sides
  have hrow : ∀ r ∈ H,
      ((univ.filter fun Z : Finset B => rowSum A Z r = 0).card : ℝ) ≤ X := by
    intro r hr
    have h := positiveLevel_card_le_sqrt (A r) 0 (hH r hr)
    simp only [positiveLevel] at h
    exact h
  have hsum : (∑ Z : Finset B, (zeroRows A H Z : ℝ)) ≤ H.card * X := by
    have e : (∑ Z : Finset B, zeroRows A H Z) =
        ∑ r ∈ H, (univ.filter fun Z : Finset B => rowSum A Z r = 0).card := by
      simp only [zeroRows, card_filter]
      exact sum_comm
    calc (∑ Z : Finset B, (zeroRows A H Z : ℝ))
        = ((∑ Z : Finset B, zeroRows A H Z : ℕ) : ℝ) := by push_cast; rfl
      _ = ∑ r ∈ H, ((univ.filter fun Z : Finset B => rowSum A Z r = 0).card : ℝ) := by
          rw [e]; push_cast; rfl
      _ ≤ ∑ _r ∈ H, X := sum_le_sum hrow
      _ = H.card * X := by rw [sum_const, nsmul_eq_mul]
  -- the blue sides zeroing more than half of `H`
  set bad := univ.filter fun Z : Finset B => H.card < 2 * zeroRows A H Z with hbad_def
  have hbad : (bad.card : ℝ) ≤ 2 * X := by
    rcases Nat.eq_zero_or_pos H.card with h0 | hpos
    · have hempty : bad = ∅ := by
        apply filter_false_of_mem
        intro Z _
        have : zeroRows A H Z ≤ H.card := card_filter_le _ _
        omega
      rw [hempty, card_empty, Nat.cast_zero]
      positivity
    · have h1 : (bad.card : ℝ) * H.card ≤ ∑ Z ∈ bad, 2 * (zeroRows A H Z : ℝ) := by
        calc (bad.card : ℝ) * H.card = ∑ _Z ∈ bad, (H.card : ℝ) := by
              rw [sum_const, nsmul_eq_mul]
          _ ≤ ∑ Z ∈ bad, 2 * (zeroRows A H Z : ℝ) := by
              apply sum_le_sum
              intro Z hZ
              have := (mem_filter.mp hZ).2
              exact_mod_cast this.le
      have h2 : ∑ Z ∈ bad, 2 * (zeroRows A H Z : ℝ) ≤ 2 * ∑ Z : Finset B, (zeroRows A H Z : ℝ) := by
        rw [mul_sum]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
      have hH0 : (0 : ℝ) < H.card := by exact_mod_cast hpos
      have h3 : (bad.card : ℝ) * H.card ≤ 2 * X * H.card := by linarith
      exact le_of_mul_le_mul_right h3 hH0
  -- every other blue side leaves at least half of `H` nonzero
  have hgood : ∀ Z ∉ bad,
      (fiberCount A a Z : ℝ) ≤ 2 ^ nR / Real.sqrt (H.card / 2 + 1) := by
    intro Z hZ
    have hZ' : ¬H.card < 2 * zeroRows A H Z := fun h => hZ (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hsplit := card_filter_add_card_filter_not (s := H) (fun r => rowSum A Z r = 0)
    have hk : H.card - zeroRows A H Z ≤ (univ.filter fun u => rowSum A Z u ≠ 0).card := by
      have hsub : (H.filter fun r => ¬rowSum A Z r = 0) ⊆ univ.filter fun u => rowSum A Z u ≠ 0 :=
        fun r hr => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hr).2⟩
      have := card_le_card hsub
      unfold zeroRows
      omega
    have h := positiveLevel_card_le_sqrt (rowSum A Z) a hk
    refine h.trans (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt ?_))
    have hz : 2 * zeroRows A H Z ≤ H.card := by omega
    have hz' : zeroRows A H Z ≤ H.card := by omega
    have : ((H.card - zeroRows A H Z : ℕ) : ℝ) = H.card - zeroRows A H Z := by
      push_cast [Nat.cast_sub hz']; ring
    rw [this]
    have : (2 : ℝ) * zeroRows A H Z ≤ H.card := by exact_mod_cast hz
    linarith
  -- combine
  rw [level_card]
  push_cast
  rw [← sum_filter_add_sum_filter_not univ (fun Z => H.card < 2 * zeroRows A H Z)]
  have hb1 : ∑ Z ∈ univ.filter (fun Z => H.card < 2 * zeroRows A H Z), (fiberCount A a Z : ℝ) ≤
      bad.card * 2 ^ nR := by
    rw [← hbad_def]
    calc ∑ Z ∈ bad, (fiberCount A a Z : ℝ) ≤ ∑ _Z ∈ bad, (2 : ℝ) ^ nR :=
          sum_le_sum fun Z _ => by exact_mod_cast fiberCount_le A a Z
      _ = bad.card * 2 ^ nR := by rw [sum_const, nsmul_eq_mul]
  have hb2 : ∑ Z ∈ univ.filter (fun Z => ¬H.card < 2 * zeroRows A H Z), (fiberCount A a Z : ℝ) ≤
      2 ^ nB * (2 ^ nR / Real.sqrt (H.card / 2 + 1)) := by
    calc ∑ Z ∈ univ.filter (fun Z => ¬H.card < 2 * zeroRows A H Z), (fiberCount A a Z : ℝ)
        ≤ ∑ _Z ∈ univ.filter (fun Z => ¬H.card < 2 * zeroRows A H Z),
            2 ^ nR / Real.sqrt (H.card / 2 + 1) := by
          apply sum_le_sum
          intro Z hZ
          exact hgood Z fun h => (mem_filter.mp hZ).2 (mem_filter.mp h).2
      _ ≤ ∑ _Z : Finset B, (2 : ℝ) ^ nR / Real.sqrt (H.card / 2 + 1) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
      _ = 2 ^ nB * (2 ^ nR / Real.sqrt (H.card / 2 + 1)) := by
          rw [sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul]; push_cast; ring
  have hbad' : (bad.card : ℝ) * 2 ^ nR ≤ 2 * X * 2 ^ nR :=
    mul_le_mul_of_nonneg_right hbad (by positivity)
  have e : (2 : ℝ) ^ (nR + nB) * (2 / Real.sqrt (D + 1) + 1 / Real.sqrt (H.card / 2 + 1)) =
      2 * X * 2 ^ nR + 2 ^ nB * (2 ^ nR / Real.sqrt (H.card / 2 + 1)) := by
    rw [hX, pow_add]; ring
  rw [e]
  linarith

/-! ## Transposition -/

theorem level_card_transpose (A : R → B → ℤ) (a : ℤ) :
    (level (fun b r => A r b) a).card = (level A a).card := by
  apply card_nbij' Prod.swap Prod.swap
  · intro p hp
    simp only [level, mem_univ, true_and, coe_filter] at hp ⊢
    rw [← hp]
    simp only [bilin, rowSum]
    exact sum_comm
  · intro p hp
    simp only [level, mem_univ, true_and, coe_filter] at hp ⊢
    rw [← hp]
    simp only [bilin, rowSum]
    exact sum_comm
  · intro p _; rfl
  · intro p _; rfl

/-! ## Splitting the blue sides -/

/-- Split the blue sides into a bad set and the rest: if the bad set is at most an `x` fraction
of the blue sides and every other blue side has at most a `y` fraction of red completions, then at
most an `x + y` fraction of the tests take the value `a`. -/
theorem level_card_le_of_split (A : R → B → ℤ) (a : ℤ) (bad : Finset (Finset B)) {x y : ℝ}
    (hbad : (bad.card : ℝ) ≤ 2 ^ Fintype.card B * x)
    (hgood : ∀ Z ∉ bad, (fiberCount A a Z : ℝ) ≤ 2 ^ Fintype.card R * y) (hy : 0 ≤ y) :
    ((level A a).card : ℝ) ≤ 2 ^ (Fintype.card R + Fintype.card B) * (x + y) := by
  rw [level_card]
  push_cast
  rw [← sum_add_sum_compl bad]
  have h1 : ∑ Z ∈ bad, (fiberCount A a Z : ℝ) ≤ bad.card * 2 ^ Fintype.card R := by
    calc ∑ Z ∈ bad, (fiberCount A a Z : ℝ) ≤ ∑ _Z ∈ bad, (2 : ℝ) ^ Fintype.card R :=
          sum_le_sum fun Z _ => by exact_mod_cast fiberCount_le A a Z
      _ = bad.card * 2 ^ Fintype.card R := by rw [sum_const, nsmul_eq_mul]
  have h2 : ∑ Z ∈ badᶜ, (fiberCount A a Z : ℝ) ≤ 2 ^ Fintype.card B * (2 ^ Fintype.card R * y) := by
    calc ∑ Z ∈ badᶜ, (fiberCount A a Z : ℝ) ≤ ∑ _Z ∈ badᶜ, (2 : ℝ) ^ Fintype.card R * y :=
          sum_le_sum fun Z hZ => hgood Z (mem_compl.mp hZ)
      _ ≤ ∑ _Z : Finset B, (2 : ℝ) ^ Fintype.card R * y :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
      _ = 2 ^ Fintype.card B * (2 ^ Fintype.card R * y) := by
          rw [sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul]; push_cast; ring
  have h3 : (bad.card : ℝ) * 2 ^ Fintype.card R ≤ 2 ^ Fintype.card B * x * 2 ^ Fintype.card R :=
    mul_le_mul_of_nonneg_right hbad (by positivity)
  rw [pow_add]
  nlinarith

/-! ## Light rows and columns -/

/-- `∑_{W ⊆ S} (|S| - 2|W|)² = |S| 2^{|S|}`: the variance of a uniform subset's size. -/
theorem sum_powerset_sq {I : Type} [DecidableEq I] (S : Finset I) :
    ∑ W ∈ S.powerset, ((S.card : ℝ) - 2 * W.card) ^ 2 = (S.card : ℝ) * 2 ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [sum_powerset_insert ha, card_insert_of_notMem ha, ← sum_add_distrib]
    have e : ∀ W ∈ S.powerset,
        (((S.card + 1 : ℕ) : ℝ) - 2 * W.card) ^ 2 +
          (((S.card + 1 : ℕ) : ℝ) - 2 * (insert a W).card) ^ 2 =
        2 * ((S.card : ℝ) - 2 * W.card) ^ 2 + 2 := by
      intro W hW
      have haW : a ∉ W := fun h => ha (mem_powerset.mp hW h)
      rw [card_insert_of_notMem haW]
      push_cast
      ring
    rw [sum_congr rfl e, sum_add_distrib, ← mul_sum, ih, sum_const, card_powerset, nsmul_eq_mul]
    push_cast
    ring

/-- **Chebyshev**: if `4k ≤ |S|`, the number `T` of subsets `W ⊆ S` with `|S| < |W| + k`
satisfies `T · |S|² ≤ 4 |S| 2^{|S|}`; for nonempty `S`, at most `4 · 2^{|S|} / |S|` subsets. -/
theorem tail_card_le {I : Type} [DecidableEq I] (S : Finset I) {k : ℕ} (hk : 4 * k ≤ S.card) :
    ((S.powerset.filter fun W => S.card < W.card + k).card : ℝ) * S.card ^ 2 ≤
      4 * S.card * 2 ^ S.card := by
  set s := S.card
  have hW : ∀ W ∈ S.powerset.filter (fun W => s < W.card + k),
      (s : ℝ) ^ 2 ≤ 4 * ((s : ℝ) - 2 * W.card) ^ 2 := by
    intro W hW
    have h := (mem_filter.mp hW).2
    have h' : (s : ℝ) + 1 ≤ W.card + k := by exact_mod_cast h
    have hk' : 4 * (k : ℝ) ≤ s := by exact_mod_cast hk
    have hx : (s : ℝ) / 2 ≤ 2 * W.card - s := by linarith
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (by linarith : (0 : ℝ) ≤ 2 * W.card - s + s / 2)]
  calc ((S.powerset.filter fun W => s < W.card + k).card : ℝ) * s ^ 2
      = ∑ _W ∈ S.powerset.filter (fun W => s < W.card + k), (s : ℝ) ^ 2 := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ W ∈ S.powerset.filter (fun W => s < W.card + k), 4 * ((s : ℝ) - 2 * W.card) ^ 2 :=
        sum_le_sum hW
    _ ≤ ∑ W ∈ S.powerset, 4 * ((s : ℝ) - 2 * W.card) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = 4 * s * 2 ^ s := by rw [← mul_sum, sum_powerset_sq]; ring

theorem rowSum_symmDiff (A : R → B → ℤ) (Z Y : Finset B) (u : R) :
    rowSum A (Z ∆ Y) u = rowSum A Z u + ∑ z ∈ Y, (if z ∈ Z then -A u z else A u z) := by
  unfold rowSum
  rw [← Fintype.sum_ite_mem (Z ∆ Y), ← Fintype.sum_ite_mem Z, ← Fintype.sum_ite_mem Y,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  by_cases hZ : z ∈ Z <;> by_cases hY : z ∈ Y <;> simp [mem_symmDiff, hZ, hY]

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Toggling the columns of `W ⊆ S` changes row `i ∈ S` only through its own column. -/
theorem rowSum_toggle (A : R → B → ℤ) (row : I → R) (col : I → B)
    (hcol : Function.Injective col) {S W : Finset I} (hW : W ⊆ S) {i : I}
    (hoff : ∀ j ∈ S, j ≠ i → A (row i) (col j) = 0) (Z : Finset B) :
    rowSum A (Z ∆ W.image col) (row i) = rowSum A Z (row i) +
      if i ∈ W then (if col i ∈ Z then -A (row i) (col i) else A (row i) (col i)) else 0 := by
  rw [rowSum_symmDiff, sum_image (fun x _ y _ h => hcol h)]
  congr 1
  by_cases hiW : i ∈ W
  · rw [ite_eq_left hiW, sum_eq_single_of_mem i hiW]
    intro j hj hji
    rw [hoff j (hW hj) hji]
    simp
  · rw [ite_eq_right hiW]
    apply sum_eq_zero
    intro j hj
    have hji : j ≠ i := fun h => hiW (h ▸ hj)
    rw [hoff j (hW hj) hji]
    simp

/-- The matched indices whose rows a blue side leaves nonzero. -/
def liveSet (A : R → B → ℤ) (row : I → R) (S : Finset I) (Z : Finset B) : Finset I :=
  S.filter fun i => rowSum A Z (row i) ≠ 0

/-- The matched indices whose rows a blue side zeroes. -/
def deadSet (A : R → B → ℤ) (row : I → R) (S : Finset I) (Z : Finset B) : Finset I :=
  S.filter fun i => rowSum A Z (row i) = 0

theorem symmDiff_subset_of {X Y S : Finset I} (hX : X ⊆ S) (hY : Y ⊆ S) : X ∆ Y ⊆ S := by
  intro x hx
  rcases mem_symmDiff.mp hx with h | h
  exacts [hX h.1, hY h.1]

/-- After toggling `W`, every index of `S` outside `W ∆ dead(Z)` is live. -/
theorem sdiff_subset_liveSet (A : R → B → ℤ) (row : I → R) (col : I → B)
    (hcol : Function.Injective col) {S W : Finset I} (hW : W ⊆ S)
    (hdiag : ∀ i ∈ S, A (row i) (col i) ≠ 0)
    (hoff : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → A (row i) (col j) = 0) (Z : Finset B) :
    S \ (W ∆ deadSet A row S Z) ⊆ liveSet A row S (Z ∆ W.image col) := by
  intro i hi
  obtain ⟨hiS, hnot⟩ := mem_sdiff.mp hi
  rw [mem_symmDiff] at hnot
  refine mem_filter.mpr ⟨hiS, ?_⟩
  rw [rowSum_toggle A row col hcol hW (fun j hj hji => hoff i hiS j hj (Ne.symm hji)) Z]
  by_cases hiW : i ∈ W
  · have hdead : i ∈ deadSet A row S Z := by tauto
    have h0 : rowSum A Z (row i) = 0 := (mem_filter.mp hdead).2
    rw [ite_eq_left hiW, h0, zero_add]
    have hd := hdiag i hiS
    split_ifs <;> simpa using hd
  · have hlive : i ∉ deadSet A row S Z := by tauto
    have h0 : rowSum A Z (row i) ≠ 0 := fun h => hlive (mem_filter.mpr ⟨hiS, h⟩)
    rw [ite_eq_right hiW, add_zero]
    exact h0

/-- **Averaging over toggles**: the blue sides with fewer than `k` live indices are at most the
binomial tail `Pr[|S| < |W| + k]`. -/
theorem badCount_mul_le (A : R → B → ℤ) (row : I → R) (col : I → B)
    (hcol : Function.Injective col) (S : Finset I)
    (hdiag : ∀ i ∈ S, A (row i) (col i) ≠ 0)
    (hoff : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → A (row i) (col j) = 0) (k : ℕ) :
    (univ.filter fun Z : Finset B => (liveSet A row S Z).card < k).card * 2 ^ S.card ≤
      2 ^ Fintype.card B * (S.powerset.filter fun W => S.card < W.card + k).card := by
  set P : Finset B → Prop := fun Z => (liveSet A row S Z).card < k with hP
  have h1 : ∀ W ∈ S.powerset, (univ.filter fun Z : Finset B => P (Z ∆ W.image col)).card =
      (univ.filter P).card := by
    intro W _
    apply card_nbij' (fun Z => Z ∆ W.image col) (fun Z => Z ∆ W.image col)
    · intro Z hZ
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hZ ⊢
      exact hZ
    · intro Z hZ
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hZ ⊢
      rwa [symmDiff_symmDiff_cancel_right]
    · intro Z _
      exact symmDiff_symmDiff_cancel_right _ _
    · intro Z _
      exact symmDiff_symmDiff_cancel_right _ _
  have h2 : ∀ Z : Finset B, (S.powerset.filter fun W => P (Z ∆ W.image col)).card ≤
      (S.powerset.filter fun W => S.card < W.card + k).card := by
    intro Z
    have hG : deadSet A row S Z ⊆ S := filter_subset _ _
    calc (S.powerset.filter fun W => P (Z ∆ W.image col)).card
        ≤ (S.powerset.filter fun W => S.card < (W ∆ deadSet A row S Z).card + k).card := by
          apply card_le_card
          intro W hW
          rw [mem_filter] at hW ⊢
          refine ⟨hW.1, ?_⟩
          have hc := card_le_card
            (sdiff_subset_liveSet A row col hcol (mem_powerset.mp hW.1) hdiag hoff Z)
          have hsd := le_card_sdiff (W ∆ deadSet A row S Z) S
          have hPW : (liveSet A row S (Z ∆ W.image col)).card < k := hW.2
          omega
      _ = (S.powerset.filter fun W => S.card < W.card + k).card := by
          apply card_nbij' (fun W => W ∆ deadSet A row S Z) (fun W => W ∆ deadSet A row S Z)
          · intro W hW
            simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hW ⊢
            exact ⟨symmDiff_subset_of hW.1 hG, hW.2⟩
          · intro W hW
            simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hW ⊢
            rw [symmDiff_symmDiff_cancel_right]
            exact ⟨symmDiff_subset_of hW.1 hG, hW.2⟩
          · intro W _
            exact symmDiff_symmDiff_cancel_right _ _
          · intro W _
            exact symmDiff_symmDiff_cancel_right _ _
  calc (univ.filter P).card * 2 ^ S.card = ∑ _W ∈ S.powerset, (univ.filter P).card := by
        rw [sum_const, card_powerset, smul_eq_mul, Nat.mul_comm]
    _ = ∑ W ∈ S.powerset, (univ.filter fun Z : Finset B => P (Z ∆ W.image col)).card :=
        (sum_congr rfl h1).symm
    _ = ∑ Z : Finset B, (S.powerset.filter fun W => P (Z ∆ W.image col)).card := by
        simp only [card_filter]
        exact sum_comm
    _ ≤ ∑ _Z : Finset B, (S.powerset.filter fun W => S.card < W.card + k).card :=
        sum_le_sum fun Z _ => h2 Z
    _ = 2 ^ Fintype.card B * (S.powerset.filter fun W => S.card < W.card + k).card := by
        rw [sum_const, card_univ, Fintype.card_finset, smul_eq_mul]

/-- **Light rows and columns**: if `S` indexes nonzero entries `A (row i) (col i)` with no other
nonzero entries among their rows and columns, at most a `4/|S| + 1/√(⌊|S|/4⌋ + 1)` fraction of
the tests take any value. -/
theorem level_card_le_light (A : R → B → ℤ) (a : ℤ) (row : I → R) (col : I → B)
    (hrow : Function.Injective row) (hcol : Function.Injective col) (S : Finset I)
    (hS : 1 ≤ S.card) (hdiag : ∀ i ∈ S, A (row i) (col i) ≠ 0)
    (hoff : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → A (row i) (col j) = 0) :
    ((level A a).card : ℝ) ≤ 2 ^ (Fintype.card R + Fintype.card B) *
      (4 / S.card + 1 / Real.sqrt ((S.card / 4 : ℕ) + 1)) := by
  set k := S.card / 4 with hk_def
  set s := S.card with hs_def
  set bad := univ.filter fun Z : Finset B => (liveSet A row S Z).card < k
  set tail := (S.powerset.filter fun W => s < W.card + k).card
  have hdc : (bad.card : ℝ) * 2 ^ s ≤ 2 ^ Fintype.card B * tail := by
    exact_mod_cast badCount_mul_le A row col hcol S hdiag hoff k
  have htail : (tail : ℝ) * s ^ 2 ≤ 4 * s * 2 ^ s := tail_card_le S (by omega)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hS
  apply level_card_le_of_split A a bad (x := 4 / s) (y := 1 / Real.sqrt (k + 1))
  · -- `bad · s ≤ 4 · 2^{|B|}`
    have h2s : (0 : ℝ) < 2 ^ s := by positivity
    have ht : (tail : ℝ) * s ≤ 4 * 2 ^ s := by
      have : (tail : ℝ) * s * s ≤ 4 * 2 ^ s * s := by nlinarith
      exact le_of_mul_le_mul_right this hs0
    have hb : (bad.card : ℝ) * s * 2 ^ s ≤ 4 * 2 ^ Fintype.card B * 2 ^ s := by
      calc (bad.card : ℝ) * s * 2 ^ s = (bad.card * 2 ^ s) * s := by ring
        _ ≤ (2 ^ Fintype.card B * tail) * s := mul_le_mul_of_nonneg_right hdc hs0.le
        _ = 2 ^ Fintype.card B * (tail * s) := by ring
        _ ≤ 2 ^ Fintype.card B * (4 * 2 ^ s) := mul_le_mul_of_nonneg_left ht (by positivity)
        _ = 4 * 2 ^ Fintype.card B * 2 ^ s := by ring
    have hb' : (bad.card : ℝ) * s ≤ 4 * 2 ^ Fintype.card B := le_of_mul_le_mul_right hb h2s
    rw [mul_div_assoc', le_div_iff₀ hs0]
    linarith
  · intro Z hZ
    have hlive : ¬(liveSet A row S Z).card < k := fun h => hZ (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hk : k ≤ (univ.filter fun u => rowSum A Z u ≠ 0).card := by
      calc k ≤ (liveSet A row S Z).card := by omega
        _ = ((liveSet A row S Z).image row).card := (card_image_of_injective _ hrow).symm
        _ ≤ _ := by
            apply card_le_card
            intro u hu
            obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
            exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
    have h := positiveLevel_card_le_sqrt (rowSum A Z) a hk
    unfold fiberCount
    rw [mul_one_div]
    exact h
  · positivity

/-! ## Greedy spreading -/

/-- **Greedy choice**: in a symmetric conflict relation where every element of `T` has at most
`d` conflicts, some conflict-free `S ⊆ T` has `|T| ≤ (d + 1)|S|`. -/
theorem exists_spread_aux (nb : I → Finset I) (d : ℕ) (hsymm : ∀ i j, j ∈ nb i → i ∈ nb j) :
    ∀ n (T : Finset I), T.card ≤ n → (∀ i ∈ T, (nb i).card ≤ d) →
      ∃ S ⊆ T, T.card ≤ (d + 1) * S.card ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → j ∉ nb i := by
  intro n
  induction n with
  | zero =>
    intro T hT _
    obtain rfl : T = ∅ := card_eq_zero.mp (by omega)
    exact ⟨∅, empty_subset _, by simp, by simp⟩
  | succ n ih =>
    intro T hT hd
    rcases T.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · exact ⟨∅, empty_subset _, by simp, by simp⟩
    set T' := T \ insert i (nb i) with hT'
    have hT'e : T' ⊆ T.erase i := fun x hx =>
      mem_erase.mpr ⟨fun h => (mem_sdiff.mp hx).2 (h ▸ mem_insert_self _ _), (mem_sdiff.mp hx).1⟩
    have hcardT' : T'.card ≤ n := by
      have := card_le_card hT'e
      rw [card_erase_of_mem hi] at this
      omega
    obtain ⟨S', hS'T', hcard, hind⟩ := ih T' hcardT' (fun j hj => hd j (mem_sdiff.mp hj).1)
    have hiS' : i ∉ S' := fun h => (mem_sdiff.mp (hS'T' h)).2 (mem_insert_self _ _)
    refine ⟨insert i S', insert_subset hi (hS'T'.trans sdiff_subset), ?_, ?_⟩
    · rw [card_insert_of_notMem hiS']
      have h1 : T.card ≤ T'.card + (insert i (nb i)).card := by
        calc T.card ≤ (T' ∪ insert i (nb i)).card := by
              apply card_le_card
              intro x hx
              by_cases h : x ∈ insert i (nb i)
              · exact mem_union_right _ h
              · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, h⟩)
          _ ≤ _ := card_union_le _ _
      have h2 : (insert i (nb i)).card ≤ d + 1 :=
        (card_insert_le _ _).trans (by have := hd i hi; omega)
      rw [Nat.mul_succ]
      omega
    · intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl | hx'
      · rcases mem_insert.mp hy with rfl | hy'
        · exact absurd rfl hxy
        · exact fun h => (mem_sdiff.mp (hS'T' hy')).2 (mem_insert_of_mem h)
      · rcases mem_insert.mp hy with rfl | hy'
        · exact fun h => (mem_sdiff.mp (hS'T' hx')).2 (mem_insert_of_mem (hsymm _ _ h))
        · exact hind x hx' y hy' hxy

/-! ## The main bound -/

/-- The number of nonzero entries in a row. -/
abbrev rowNnz (A : R → B → ℤ) (r : R) : ℕ := (univ.filter fun b => A r b ≠ 0).card

/-- The number of nonzero entries in a column. -/
abbrev colNnz (A : R → B → ℤ) (b : B) : ℕ := (univ.filter fun r => A r b ≠ 0).card

theorem inv_sqrt_le {x y c : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) (h : y ≤ c ^ 2 * x) :
    1 / Real.sqrt x ≤ c / Real.sqrt y := by
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hx) (Real.sqrt_pos.mpr hy), one_mul]
  calc Real.sqrt y ≤ Real.sqrt (c ^ 2 * x) := Real.sqrt_le_sqrt h
    _ = c * Real.sqrt x := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le]

/-- **Polynomial decay** in square-root form: with `m ≥ 1` nonzero entries in distinct rows and
columns, at most a `32 / √√m` fraction of the tests take any value. -/
theorem level_card_le_sqrt_sqrt (A : R → B → ℤ) (row : I → R) (col : I → B)
    (hrow : Function.Injective row) (hcol : Function.Injective col)
    (hdiag : ∀ i, A (row i) (col i) ≠ 0) (hm : 1 ≤ Fintype.card I) (a : ℤ) :
    ((level A a).card : ℝ) ≤ 2 ^ (Fintype.card R + Fintype.card B) *
      (32 / Real.sqrt (Real.sqrt (Fintype.card I))) := by
  set m := Fintype.card I
  set Y := Real.sqrt m with hY
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hY1 : 1 ≤ Y := Real.one_le_sqrt.mpr hm1
  have hYY : Y * Y = m := Real.mul_self_sqrt (by positivity)
  have hpos : 0 < Real.sqrt Y := Real.sqrt_pos.mpr (by linarith)
  have hsqY : Real.sqrt Y ≤ Y := by
    calc Real.sqrt Y ≤ Real.sqrt (Y * Y) := Real.sqrt_le_sqrt (by nlinarith)
      _ = Y := Real.sqrt_mul_self (by linarith)
  set D := Nat.sqrt m + 1 with hD_def
  have hD : Y ≤ D := by
    have h := Nat.lt_succ_sqrt m
    have h' : (m : ℝ) ≤ (D : ℝ) * D := by exact_mod_cast h.le
    calc Y ≤ Real.sqrt ((D : ℝ) * D) := Real.sqrt_le_sqrt h'
      _ = D := Real.sqrt_mul_self (Nat.cast_nonneg _)
  have hsq : (Nat.sqrt m : ℝ) ≤ Y := by
    apply Real.le_sqrt_of_sq_le
    have := Nat.sqrt_le' m
    exact_mod_cast this
  have hsq1 : 1 ≤ Nat.sqrt m := Nat.le_sqrt.mpr (by omega)
  -- the common estimate for the heavy cases
  have heavy_est : ∀ h : ℕ, m ≤ 4 * h →
      2 / Real.sqrt (D + 1) + 1 / Real.sqrt (h / 2 + 1) ≤ 32 / Real.sqrt Y := by
    intro h hh
    have e1 : 2 / Real.sqrt ((D : ℝ) + 1) ≤ 2 / Real.sqrt Y :=
      div_le_div_of_nonneg_left (by norm_num) hpos (Real.sqrt_le_sqrt (by linarith))
    have e2 : 1 / Real.sqrt ((h : ℝ) / 2 + 1) ≤ 3 / Real.sqrt Y := by
      apply inv_sqrt_le (by positivity) (by linarith) (by norm_num)
      have : (m : ℝ) ≤ 4 * h := by exact_mod_cast hh
      nlinarith
    have e3 : 2 / Real.sqrt Y + 3 / Real.sqrt Y ≤ 32 / Real.sqrt Y := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) hpos.le
    linarith
  set Hr := univ.filter fun i : I => D ≤ rowNnz A (row i)
  set Hc := univ.filter fun i : I => D ≤ colNnz A (col i)
  by_cases h1 : m ≤ 4 * Hr.card
  · -- heavy rows
    have h := level_card_le_heavy A a (Hr.image row) D (by
      intro r hr
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hr
      exact (mem_filter.mp hi).2)
    rw [card_image_of_injective _ hrow] at h
    exact h.trans (mul_le_mul_of_nonneg_left (heavy_est _ h1) (by positivity))
  by_cases h2 : m ≤ 4 * Hc.card
  · -- heavy columns, by transposition
    rw [← level_card_transpose]
    have h := level_card_le_heavy (fun b r => A r b) a (Hc.image col) D (by
      intro b hb
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
      exact (mem_filter.mp hi).2)
    rw [card_image_of_injective _ hcol, Nat.add_comm (Fintype.card B)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (heavy_est _ h2) (by positivity))
  -- light rows and columns
  set T := univ.filter fun i : I => rowNnz A (row i) < D ∧ colNnz A (col i) < D
  have hT : m < 2 * T.card := by
    have hcover : (univ : Finset I) ⊆ Hr ∪ Hc ∪ T := by
      intro i _
      by_cases hr : D ≤ rowNnz A (row i)
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hr⟩))
      by_cases hc : D ≤ colNnz A (col i)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hc⟩))
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by omega, by omega⟩)
    have c1 := card_le_card hcover
    have c2 := card_union_le (Hr ∪ Hc) T
    have c3 := card_union_le Hr Hc
    rw [card_univ] at c1
    omega
  set nb : I → Finset I := fun i =>
    univ.filter fun j => j ≠ i ∧ (A (row i) (col j) ≠ 0 ∨ A (row j) (col i) ≠ 0) with hnb_def
  have hsymm : ∀ i j, j ∈ nb i → i ∈ nb j := by
    intro i j h
    simp only [hnb_def, mem_filter, mem_univ, true_and] at h ⊢
    exact ⟨Ne.symm h.1, h.2.symm⟩
  have hnb : ∀ i ∈ T, (nb i).card ≤ 2 * Nat.sqrt m := by
    intro i hi
    have hiT := (mem_filter.mp hi).2
    have hsub : nb i ⊆ (univ.filter fun j => A (row i) (col j) ≠ 0) ∪
        (univ.filter fun j => A (row j) (col i) ≠ 0) := by
      intro j hj
      simp only [hnb_def, mem_filter, mem_univ, true_and] at hj
      rcases hj.2 with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    have c1 : (univ.filter fun j => A (row i) (col j) ≠ 0).card ≤ rowNnz A (row i) := by
      calc _ = ((univ.filter fun j => A (row i) (col j) ≠ 0).image col).card :=
            (card_image_of_injective _ hcol).symm
        _ ≤ _ := card_le_card fun b hb => by
            obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
            exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
    have c2 : (univ.filter fun j => A (row j) (col i) ≠ 0).card ≤ colNnz A (col i) := by
      calc _ = ((univ.filter fun j => A (row j) (col i) ≠ 0).image row).card :=
            (card_image_of_injective _ hrow).symm
        _ ≤ _ := card_le_card fun r hr => by
            obtain ⟨j, hj, rfl⟩ := mem_image.mp hr
            exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
    have c3 := card_le_card hsub
    have c4 := card_union_le (univ.filter fun j => A (row i) (col j) ≠ 0)
      (univ.filter fun j => A (row j) (col i) ≠ 0)
    omega
  obtain ⟨S, -, hcard, hind⟩ := exists_spread_aux nb (2 * Nat.sqrt m) hsymm T.card T le_rfl hnb
  have hS1 : 1 ≤ S.card := by
    by_contra hS
    have h0 : S.card = 0 := by omega
    rw [h0, Nat.mul_zero] at hcard
    omega
  have h := level_card_le_light A a row col hrow hcol S hS1 (fun i _ => hdiag i)
    (fun i hi j hj hij => by
      by_contra hne
      exact hind i hi j hj hij (by
        simp only [hnb_def, mem_filter, mem_univ, true_and]
        exact ⟨Ne.symm hij, Or.inl hne⟩))
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hs0 : (0 : ℝ) < S.card := by exact_mod_cast hS1
  have hs : Y ≤ 6 * S.card := by
    have hT' : (m : ℝ) < 2 * T.card := by exact_mod_cast hT
    have hc : (T.card : ℝ) ≤ (2 * Nat.sqrt m + 1) * S.card := by exact_mod_cast hcard
    have hsq1' : (1 : ℝ) ≤ Nat.sqrt m := by exact_mod_cast hsq1
    have h3 : 2 * (Nat.sqrt m : ℝ) + 1 ≤ 3 * Y := by linarith
    have h4 : Y * Y < Y * (6 * S.card) := by nlinarith
    exact (lt_of_mul_lt_mul_left h4 (by linarith)).le
  have e1 : 4 / (S.card : ℝ) ≤ 24 / Real.sqrt Y := by
    rw [div_le_div_iff₀ hs0 hpos]
    linarith
  have e2 : 1 / Real.sqrt (((S.card / 4 : ℕ) : ℝ) + 1) ≤ 5 / Real.sqrt Y := by
    apply inv_sqrt_le (by positivity) (by linarith) (by norm_num)
    have hfl : (S.card : ℝ) ≤ 4 * (((S.card / 4 : ℕ) : ℝ) + 1) := by
      have : S.card ≤ 4 * (S.card / 4 + 1) := by omega
      exact_mod_cast this
    nlinarith
  have e3 : 24 / Real.sqrt Y + 5 / Real.sqrt Y ≤ 32 / Real.sqrt Y := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) hpos.le
  linarith

/-- **Polynomial decay**: at most a `32 m^{-1/4}` fraction of the tests take any value. -/
theorem level_card_le_rpow (A : R → B → ℤ) (row : I → R) (col : I → B)
    (hrow : Function.Injective row) (hcol : Function.Injective col)
    (hdiag : ∀ i, A (row i) (col i) ≠ 0) (hm : 1 ≤ Fintype.card I) (a : ℤ) :
    ((level A a).card : ℝ) ≤
      32 * (Fintype.card I : ℝ) ^ (-(1 / 4 : ℝ)) * 2 ^ (Fintype.card R + Fintype.card B) := by
  have h := level_card_le_sqrt_sqrt A row col hrow hcol hdiag hm a
  have hm0 : (0 : ℝ) ≤ Fintype.card I := Nat.cast_nonneg _
  have e : Real.sqrt (Real.sqrt (Fintype.card I)) = (Fintype.card I : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hm0]
    norm_num
  rw [e] at h
  rw [Real.rpow_neg hm0]
  calc ((level A a).card : ℝ) ≤ _ := h
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- **Bilinear anticoncentration** ([LS] Lemma 2's collision bound, with the elementary exponent
`1/4`): an integer matrix with `m ≥ 1` nonzero entries in distinct rows and columns takes any
value on at most a `min (3/4, 32 m^{-1/4})` fraction of the tests. -/
theorem level_card_le (A : R → B → ℤ) (row : I → R) (col : I → B)
    (hrow : Function.Injective row) (hcol : Function.Injective col)
    (hdiag : ∀ i, A (row i) (col i) ≠ 0) (hm : 1 ≤ Fintype.card I) (a : ℤ) :
    ((level A a).card : ℝ) ≤ min (3 / 4) (32 * (Fintype.card I : ℝ) ^ (-(1 / 4 : ℝ))) *
      2 ^ (Fintype.card R + Fintype.card B) := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hm
  rw [min_mul_of_nonneg _ _ (by positivity)]
  exact le_min (level_card_le_three_quarters A (hdiag i) a)
    (level_card_le_rpow A row col hrow hcol hdiag hm a)

end

end CutQueryComplexity.InterblockDecode
