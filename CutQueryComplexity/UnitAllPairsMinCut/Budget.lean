import CutQueryComplexity.UnitAllPairsMinCut.Core
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The budget (plan milestone 5, sums)

* `hj_add_sqrt_le`: for `j > 80`, `h_j + 32 ⌊√⌊3j/4⌋⌋ ≤ 32 ⌊√j⌋`, so the per-level factors
  `h_j` of the schedule sum to at most `32 ⌊√j₀⌋` (`schedCost_le`): a geometric series with ratio
  `√(3/4)`.
* `coreCap_le`: `coreCap N ≤ 2²⁷ K ⌊√j₀⌋ + (j₀ + 1) · 3 N h L (L + 1) + finalCap N`.
* `budget_le_real`: with `N = 3n`, `L_N ≤ 3 L` for `L = ⌈log₂ 2n⌉`, `K ≤ 2 N^{3/2}`,
  `h ≤ 2 N^{1/4}` and `L³ ≤ 46656 N^{1/4}` (`Real.log_le_rpow_div`), the cap is at most
  `budgetConst · n^{3/2} · √L`.
-/

set_option autoImplicit false

namespace CutQueryComplexity.UnitAllPairsMinCut

open Real

/-- The geometric decrease of the level factors. -/
theorem hj_add_sqrt_le {j : ℕ} (hj80 : 80 < j) :
    hj j + 32 * Nat.sqrt (nextLevel j) ≤ 32 * Nat.sqrt j := by
  set a := Nat.sqrt j
  set c := Nat.sqrt (nextLevel j)
  have ha1 := Nat.sqrt_le' j
  have ha2 : j < (a + 1) ^ 2 := Nat.lt_succ_sqrt' j
  have hc1 := Nat.sqrt_le' (nextLevel j)
  have hnl : 4 * nextLevel j ≤ 3 * j := by unfold nextLevel; omega
  have ha9 : 9 ≤ a := by
    by_contra h
    push Not at h
    have : (a + 1) ^ 2 ≤ 81 := by nlinarith
    omega
  unfold hj
  by_contra h
  push Not at h
  have h1 : 31 * a ≤ 32 * c := by omega
  have h2 : (31 * a) ^ 2 ≤ (32 * c) ^ 2 := Nat.pow_le_pow_left h1 2
  nlinarith

/-- The schedule's summed caps. -/
theorem schedCost_le (N : ℕ) : ∀ fuel j, schedCost N fuel j ≤
    2 ^ 22 * KK N * (32 * Nat.sqrt j) + fuel *
      (3 * N * quartRoot N * Nat.clog 2 (2 * N) * (Nat.clog 2 (2 * N) + 1))
  | 0, j => by simp [schedCost]
  | fuel + 1, j => by
      simp only [schedCost]
      split_ifs with h
      · have ih := schedCost_le N fuel (nextLevel j)
        have hs := hj_add_sqrt_le h
        unfold roundCap
        have : 2 ^ 22 * KK N * hj j + 2 ^ 22 * KK N * (32 * Nat.sqrt (nextLevel j)) ≤
            2 ^ 22 * KK N * (32 * Nat.sqrt j) := by
          rw [← mul_add]; exact Nat.mul_le_mul_left _ hs
        nlinarith
      · exact Nat.zero_le _

theorem coreCap_le (N : ℕ) : coreCap N ≤ 2 ^ 27 * KK N * Nat.sqrt (level0 N) +
    (level0 N + 1) * (3 * N * quartRoot N * Nat.clog 2 (2 * N) * (Nat.clog 2 (2 * N) + 1)) +
      finalCap N := by
  have := schedCost_le N (level0 N + 1) (level0 N)
  unfold coreCap
  have e : 2 ^ 22 * KK N * (32 * Nat.sqrt (level0 N)) = 2 ^ 27 * KK N * Nat.sqrt (level0 N) := by
    ring
  omega

/-- The constant of the public cap. -/
def budgetConst : ℝ := 6 * (2 ^ 29 + 13436928 + 4 + 12288 * (2 ^ 81 + 1))

theorem budgetConst_pos : 0 < budgetConst := by unfold budgetConst; positivity

/-- `L ≤ 3 log(2n)`. -/
theorem clog_le_three_log {n : ℕ} (hn : 2 ≤ n) :
    (Nat.clog 2 (2 * n) : ℝ) ≤ 3 * Real.log (2 * n) := by
  set L := Nat.clog 2 (2 * n)
  have hL1 : 1 ≤ L := Nat.clog_pos (by norm_num) (by omega)
  have hpow : 2 ^ (L - 1) < 2 * n := by
    have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (show 1 < 2 * n by omega)
    simpa [Nat.pred_eq_sub_one] using this
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hreal : ((L : ℝ) - 1) * Real.log 2 < Real.log (2 * n) := by
    have hlt : ((2 : ℝ) ^ (L - 1)) < 2 * (n : ℝ) := by exact_mod_cast hpow
    have := Real.log_lt_log (by positivity) hlt
    rw [Real.log_pow] at this
    push_cast [Nat.cast_sub hL1] at this
    linarith
  have hl2 := Real.log_two_gt_d9
  have h4 : 2 * Real.log 2 ≤ Real.log (2 * n) := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by positivity) (by norm_num; linarith)
  have hLnn : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  nlinarith

/-- `L³ ≤ 46656 N^{1/4}` for `N ≥ 2n`. -/
theorem clog_cube_le {n N : ℕ} (hn : 2 ≤ n) (hN : 2 * n ≤ N) :
    (Nat.clog 2 (2 * n) : ℝ) ^ 3 ≤ 46656 * (N : ℝ) ^ (1 / 4 : ℝ) := by
  have h1 := clog_le_three_log hn
  have h0 : (0 : ℝ) ≤ 2 * n := by positivity
  have h2 : Real.log (2 * n) ≤ (2 * (n : ℝ)) ^ (1 / 12 : ℝ) / (1 / 12) :=
    Real.log_le_rpow_div h0 (by norm_num)
  have h3 : (Nat.clog 2 (2 * n) : ℝ) ≤ 36 * (2 * (n : ℝ)) ^ (1 / 12 : ℝ) := by
    have : (2 * (n : ℝ)) ^ (1 / 12 : ℝ) / (1 / 12) = 12 * (2 * (n : ℝ)) ^ (1 / 12 : ℝ) := by
      field_simp
    linarith
  have hpos : (0 : ℝ) ≤ (2 * (n : ℝ)) ^ (1 / 12 : ℝ) := by positivity
  have h4 : (Nat.clog 2 (2 * n) : ℝ) ^ 3 ≤ (36 * (2 * (n : ℝ)) ^ (1 / 12 : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h3 3
  have h5 : ((2 * (n : ℝ)) ^ (1 / 12 : ℝ)) ^ 3 = (2 * (n : ℝ)) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num
  have h6 : (2 * (n : ℝ)) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow h0 (by exact_mod_cast hN) (by norm_num)
  calc (Nat.clog 2 (2 * n) : ℝ) ^ 3 ≤ (36 * (2 * (n : ℝ)) ^ (1 / 12 : ℝ)) ^ 3 := h4
    _ = 46656 * ((2 * (n : ℝ)) ^ (1 / 12 : ℝ)) ^ 3 := by ring
    _ = 46656 * (2 * (n : ℝ)) ^ (1 / 4 : ℝ) := by rw [h5]
    _ ≤ 46656 * (N : ℝ) ^ (1 / 4 : ℝ) := by linarith

/-- `quartRoot N ≤ 2 N^{1/4}`. -/
theorem quartRoot_le {N : ℕ} (hN : 1 ≤ N) :
    (quartRoot N : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 4 : ℝ) := by
  set q := (N : ℝ) ^ (1 / 4 : ℝ)
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hq1 : 1 ≤ q := Real.one_le_rpow hNR (by norm_num)
  have hq4 : q ^ 4 = N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  set a := Nat.sqrt (Nat.sqrt N)
  have ha4 : a ^ 4 ≤ N := by
    have h1 := Nat.sqrt_le' (Nat.sqrt N)
    have h2 := Nat.sqrt_le' N
    have : (a ^ 2) ^ 2 ≤ (Nat.sqrt N) ^ 2 := Nat.pow_le_pow_left h1 2
    have e : (a ^ 2) ^ 2 = a ^ 4 := by ring
    omega
  have haq : (a : ℝ) ≤ q := by
    have : (a : ℝ) ^ 4 ≤ q ^ 4 := by rw [hq4]; exact_mod_cast ha4
    exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by norm_num)).mp this
  unfold quartRoot
  push_cast
  linarith

/-- `K ≤ 2 N √N`. -/
theorem KK_le {N : ℕ} (hN : 1 ≤ N) : (KK N : ℝ) ≤ 2 * N * Real.sqrt N := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (Nat.sqrt N : ℝ) ≤ Real.sqrt N := Real.nat_sqrt_le_real_sqrt
  have h2 : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.mpr hNR
  unfold KK sqB
  push_cast
  nlinarith

/-- **The real form of the cap**: `budget n ≤ budgetConst · n^{3/2} · √⌈log₂ 2n⌉`. -/
theorem budget_le_real {n : ℕ} (hn : 2 ≤ n) :
    (budget n : ℝ) ≤ budgetConst * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Nat.clog 2 (2 * n)) := by
  set N := 3 * n
  set L := Nat.clog 2 (2 * n)
  set LN := Nat.clog 2 (2 * N)
  have hN1 : 1 ≤ N := by omega
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hL1 : 1 ≤ L := Nat.clog_pos (by norm_num) (by omega)
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  -- `L_N ≤ 3 L`
  have hLN : LN ≤ L + 2 := by
    apply Nat.clog_le_of_le_pow
    have h := Nat.le_pow_clog (b := 2) (by norm_num) (2 * n)
    change 2 * n ≤ 2 ^ L at h
    rw [pow_add]
    change 2 * (3 * n) ≤ 2 ^ L * 2 ^ 2
    omega
  have hl0 : level0 N ≤ LN := by
    unfold level0
    exact Nat.clog_mono_right 2 ((sqB_le N (by omega)).trans (by omega))
  -- real pieces
  set x := (N : ℝ)
  set q := x ^ (1 / 4 : ℝ)
  have hsx : Real.sqrt x = q * q := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]; norm_num
  have hq1 : 1 ≤ q := Real.one_le_rpow hNR (by norm_num)
  have hsx1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hNR
  have hsL1 : 1 ≤ Real.sqrt L := Real.one_le_sqrt.mpr hLR
  have hK := KK_le hN1
  have hh := quartRoot_le hN1
  have hcube := clog_cube_le (n := n) (N := N) (by omega) (by omega)
  have hsq0 : (Nat.sqrt (level0 N) : ℝ) ≤ 2 * Real.sqrt L := by
    have h1 : (Nat.sqrt (level0 N) : ℝ) ≤ Real.sqrt (level0 N) := Real.nat_sqrt_le_real_sqrt
    have h2 : Real.sqrt (level0 N) ≤ Real.sqrt (3 * L) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (show level0 N ≤ 3 * L by omega))
    have h3 : Real.sqrt (3 * L) ≤ 2 * Real.sqrt L := by
      rw [Real.sqrt_mul (by norm_num)]
      have : Real.sqrt 3 ≤ 2 := by
        rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg (L : ℝ)]
    linarith
  -- the three parts of the cap
  have hT1 : ((2 ^ 27 * KK N * Nat.sqrt (level0 N) : ℕ) : ℝ) ≤
      2 ^ 29 * (x * Real.sqrt x) * Real.sqrt L := by
    push_cast
    have : (KK N : ℝ) * (Nat.sqrt (level0 N) : ℝ) ≤ (2 * x * Real.sqrt x) * (2 * Real.sqrt L) :=
      mul_le_mul hK hsq0 (Nat.cast_nonneg _) (by positivity)
    nlinarith
  have hT2 : (((level0 N + 1) * (3 * N * quartRoot N * LN * (LN + 1)) : ℕ) : ℝ) ≤
      13436928 * (x * Real.sqrt x) := by
    have hA : ((level0 N + 1 : ℕ) : ℝ) ≤ 4 * L := by
      have : level0 N + 1 ≤ 4 * L := by omega
      exact_mod_cast this
    have hB : ((LN : ℕ) : ℝ) ≤ 3 * L := by exact_mod_cast (show LN ≤ 3 * L by omega)
    have hC : ((LN + 1 : ℕ) : ℝ) ≤ 4 * L := by exact_mod_cast (show LN + 1 ≤ 4 * L by omega)
    have hprod : (((level0 N + 1) * (3 * N * quartRoot N * LN * (LN + 1)) : ℕ) : ℝ) ≤
        (4 * L) * (3 * x * (2 * q) * (3 * L) * (4 * L)) := by
      push_cast
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · exact_mod_cast hA
      · apply mul_le_mul _ (by exact_mod_cast hC) (by positivity) (by positivity)
        apply mul_le_mul _ hB (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_left hh (by positivity)
    have hL3 : (L : ℝ) ^ 3 ≤ 46656 * q := hcube
    calc _ ≤ (4 * L) * (3 * x * (2 * q) * (3 * L) * (4 * L)) := hprod
      _ = 288 * x * q * (L : ℝ) ^ 3 := by ring
      _ ≤ 288 * x * q * (46656 * q) := by
          apply mul_le_mul_of_nonneg_left hL3 (by positivity)
      _ = 13436928 * (x * (q * q)) := by ring
      _ = 13436928 * (x * Real.sqrt x) := by rw [hsx]
  have hT3 : ((finalCap N : ℕ) : ℝ) ≤ (4 + 12288 * (2 ^ 81 + 1)) * (x * Real.sqrt x) := by
    unfold finalCap
    push_cast
    have : x ≤ x * Real.sqrt x := le_mul_of_one_le_right (by positivity) hsx1
    nlinarith
  have hcore := coreCap_le N
  have hcoreR : (budget n : ℝ) ≤ ((2 ^ 27 * KK N * Nat.sqrt (level0 N) : ℕ) : ℝ) +
      (((level0 N + 1) * (3 * N * quartRoot N * LN * (LN + 1)) : ℕ) : ℝ) +
        ((finalCap N : ℕ) : ℝ) := by
    rw [budget_eq]
    exact_mod_cast hcore
  -- `x √x ≤ 6 n^{3/2}`
  have hn32 : (n : ℝ) ^ (3 / 2 : ℝ) = n * Real.sqrt n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by positivity) (by norm_num)]; norm_num
  have hxs : x * Real.sqrt x ≤ 6 * ((n : ℝ) ^ (3 / 2 : ℝ)) := by
    rw [hn32]
    have hx : x = 3 * n := by simp [x, N]
    rw [hx, Real.sqrt_mul (by norm_num)]
    have : Real.sqrt 3 ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have : 0 ≤ (n : ℝ) * Real.sqrt n := by positivity
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have hxs0 : 0 ≤ x * Real.sqrt x := by positivity
  have hsum : (budget n : ℝ) ≤ (2 ^ 29 + 13436928 + 4 + 12288 * (2 ^ 81 + 1)) *
      (x * Real.sqrt x) * Real.sqrt L := by
    have a1 : 13436928 * (x * Real.sqrt x) ≤ 13436928 * (x * Real.sqrt x) * Real.sqrt L :=
      le_mul_of_one_le_right (by positivity) hsL1
    have a2 : (4 + 12288 * (2 ^ 81 + 1)) * (x * Real.sqrt x) ≤
        (4 + 12288 * (2 ^ 81 + 1)) * (x * Real.sqrt x) * Real.sqrt L :=
      le_mul_of_one_le_right (by positivity) hsL1
    nlinarith
  unfold budgetConst
  have hsLnn : 0 ≤ Real.sqrt (L : ℝ) := Real.sqrt_nonneg _
  calc (budget n : ℝ) ≤ (2 ^ 29 + 13436928 + 4 + 12288 * (2 ^ 81 + 1)) *
        (x * Real.sqrt x) * Real.sqrt L := hsum
    _ ≤ (2 ^ 29 + 13436928 + 4 + 12288 * (2 ^ 81 + 1)) *
        (6 * (n : ℝ) ^ (3 / 2 : ℝ)) * Real.sqrt L := by
        apply mul_le_mul_of_nonneg_right _ hsLnn
        exact mul_le_mul_of_nonneg_left hxs (by positivity)
    _ = _ := by ring

end CutQueryComplexity.UnitAllPairsMinCut
