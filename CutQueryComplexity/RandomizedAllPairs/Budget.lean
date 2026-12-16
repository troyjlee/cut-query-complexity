import CutQueryComplexity.RandomizedAllPairs.Core
import CutQueryComplexity.AllPairs.Budget
import CutQueryComplexity.UnitAllPairsMinCut.Budget

/-! # The query budget of the randomized Gomory–Hu program

On the triangle-padded graph (`N = 3n`) the public budget `starBudget (Padded V) σ` is the
sparsifier's cap plus the core cap.

* The sparsifier cap is at most `40000 (σ + 8) N budgetLog(N)²` (`AllPairs.capQ_public_le`), and
  `budgetLog(3n) ≤ ⌈log₂ n⌉ + 4` (`AllPairs.budgetLog_padded_le`). Since
  `(⌈log₂ n⌉ + 4)⁴ ≤ 2000 n` (`clog_add_four_pow_four_le`), the square of the logarithm is at most
  `45 √n`, so the sparsifier costs `O((σ + 8) n^{3/2})`.
* The core cap is `4N + finalCap N = 8N + 6144 (2^81 + 1) KK N` with `KK N ≤ 2 N √N`
  (`UnitAllPairsMinCut.KK_le`), so it is `O(n^{3/2})`.

`starBudget_padded_le`: `starBudget (Padded V) σ ≤ 2^100 (σ + 1) n^{3/2}` for `n ≥ 1`, `σ ≥ 0`.
The constant does not depend on `σ` or `n`.
-/

set_option autoImplicit false

namespace CutQueryComplexity.RandomizedAllPairs

open AllPairs UnitAllPairsMinCut

/-- `(c + 4)⁴ ≤ 1000 · 2^c` for every natural `c`. -/
theorem add_four_pow_four_le (c : ℕ) : (c + 4) ^ 4 ≤ 1000 * 2 ^ c := by
  induction c with
  | zero => norm_num
  | succ c ih =>
    rcases Nat.lt_or_ge c 2 with h | h
    · interval_cases c <;> norm_num
    · have step : (c + 1 + 4) ^ 4 ≤ 2 * (c + 4) ^ 4 := by
        have hc2 : 4 ≤ c * c := by nlinarith
        have hc3 : 8 ≤ c * c * c := by nlinarith
        have hc4 : 16 ≤ c * c * c * c := by nlinarith
        ring_nf
        nlinarith
      calc (c + 1 + 4) ^ 4 ≤ 2 * (c + 4) ^ 4 := step
        _ ≤ 2 * (1000 * 2 ^ c) := Nat.mul_le_mul_left 2 ih
        _ = 1000 * 2 ^ (c + 1) := by ring

/-- `2^{⌈log₂ n⌉} ≤ 2n` for `n ≥ 1`. -/
theorem two_pow_clog_le (n : ℕ) (hn : 1 ≤ n) : 2 ^ Nat.clog 2 n ≤ 2 * n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    simp
  · have hc : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) h
    have hlt := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (show 1 < n by omega)
    obtain ⟨k, hk⟩ : ∃ k, Nat.clog 2 n = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hc).symm⟩
    rw [hk] at hlt ⊢
    simp only [Nat.pred_succ] at hlt
    rw [pow_succ]
    omega

/-- `(⌈log₂ n⌉ + 4)⁴ ≤ 2000 n` for `n ≥ 1`. -/
theorem clog_add_four_pow_four_le (n : ℕ) (hn : 1 ≤ n) :
    (Nat.clog 2 n + 4) ^ 4 ≤ 2000 * n := by
  have h1 := add_four_pow_four_le (Nat.clog 2 n)
  have h2 := two_pow_clog_le n hn
  omega

/-- `budgetLog(3n)² ≤ 45 √n` for `n ≥ 1`. -/
theorem budgetLog_padded_sq_le (n : ℕ) (hn : 1 ≤ n) :
    ((budgetLog (3 * n) : ℕ) : ℝ) ^ 2 ≤ 45 * Real.sqrt n := by
  set c := Nat.clog 2 n
  have hb : ((budgetLog (3 * n) : ℕ) : ℝ) ≤ (c : ℝ) + 4 := by
    exact_mod_cast budgetLog_padded_le n hn
  have h4 : ((c : ℝ) + 4) ^ 4 ≤ 2000 * n := by exact_mod_cast clog_add_four_pow_four_le n hn
  have hs : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hx : 0 ≤ ((c : ℝ) + 4) ^ 2 := by positivity
  have hy : 0 ≤ 45 * Real.sqrt n := by positivity
  have hsq : (((c : ℝ) + 4) ^ 2) ^ 2 ≤ (45 * Real.sqrt n) ^ 2 := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc (((c : ℝ) + 4) ^ 2) ^ 2 = ((c : ℝ) + 4) ^ 4 := by ring
      _ ≤ 2000 * (n : ℝ) := h4
      _ ≤ 2025 * (n : ℝ) := by linarith
      _ = (45 * Real.sqrt n) ^ 2 := by rw [mul_pow, hs]; norm_num
  have hle : ((c : ℝ) + 4) ^ 2 ≤ 45 * Real.sqrt n :=
    (pow_le_pow_iff_left₀ hx hy (by norm_num : (2 : ℕ) ≠ 0)).mp hsq
  have hb0 : (0 : ℝ) ≤ ((budgetLog (3 * n) : ℕ) : ℝ) := Nat.cast_nonneg _
  calc ((budgetLog (3 * n) : ℕ) : ℝ) ^ 2 ≤ ((c : ℝ) + 4) ^ 2 := pow_le_pow_left₀ hb0 hb 2
    _ ≤ 45 * Real.sqrt n := hle

/-- `n^{3/2} = n √n`. -/
theorem rpow_three_halves (n : ℕ) : (n : ℝ) ^ (3 / 2 : ℝ) = n * Real.sqrt n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hpos, Real.rpow_one]

/-- **The public budget**: `starBudget (Padded V) σ ≤ 2^100 (σ + 1) n^{3/2}`. -/
theorem starBudget_padded_le (V : Type) [Fintype V] [DecidableEq V]
    (hn : 1 ≤ Fintype.card V) {σ : ℝ} (hσ : 0 ≤ σ) :
    (starBudget (Padded V) σ : ℝ) ≤
      2 ^ 100 * (σ + 1) * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) := by
  set n := Fintype.card V
  have hN : Fintype.card (Padded V) = 3 * n := padded_card
  have hN1 : 1 ≤ Fintype.card (Padded V) := by rw [hN]; omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr hnR
  set s := Real.sqrt (n : ℝ)
  have hss : s * s = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  -- the sparsifier
  have hsp := capQ_public_le (Padded V) hN1 hσ
  rw [hN] at hsp
  have hlog := budgetLog_padded_sq_le n hn
  have hsp' : (sparsifierBudget (Padded V) σ : ℝ) ≤ 5400000 * (σ + 8) * (n * s) := by
    have h0 : (0 : ℝ) ≤ 40000 * (σ + 8) * ((3 * n : ℕ) : ℝ) := by positivity
    calc (sparsifierBudget (Padded V) σ : ℝ)
        ≤ 40000 * (σ + 8) * ((3 * n : ℕ) : ℝ) * ((budgetLog (3 * n) : ℕ) : ℝ) ^ 2 := hsp
      _ ≤ 40000 * (σ + 8) * ((3 * n : ℕ) : ℝ) * (45 * s) := mul_le_mul_of_nonneg_left hlog h0
      _ = 5400000 * (σ + 8) * (n * s) := by push_cast; ring
  -- the core
  have hK := KK_le (N := 3 * n) (by omega)
  have hs3 : Real.sqrt ((3 * n : ℕ) : ℝ) ≤ 2 * s := by
    push_cast
    rw [Real.sqrt_mul (by norm_num)]
    have : Real.sqrt 3 ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have hKK : (KK (3 * n) : ℝ) ≤ 12 * (n * s) := by
    calc (KK (3 * n) : ℝ) ≤ 2 * ((3 * n : ℕ) : ℝ) * Real.sqrt ((3 * n : ℕ) : ℝ) := hK
      _ ≤ 2 * ((3 * n : ℕ) : ℝ) * (2 * s) := by gcongr
      _ = 12 * (n * s) := by push_cast; ring
  have hcore : (coreCap (Fintype.card (Padded V)) : ℝ) ≤ (24 + 73728 * (2 ^ 81 + 1)) * (n * s) := by
    rw [hN]
    rw [coreCap_eq]
    unfold finalCap
    push_cast
    have hns : (n : ℝ) ≤ n * s := by nlinarith
    nlinarith
  -- total
  rw [rpow_three_halves]
  have hns0 : (0 : ℝ) ≤ n * s := by positivity
  have htot : (starBudget (Padded V) σ : ℝ) =
      (sparsifierBudget (Padded V) σ : ℝ) + (coreCap (Fintype.card (Padded V)) : ℝ) := by
    rw [starBudget_eq, Nat.cast_add]
  rw [htot]
  nlinarith

end CutQueryComplexity.RandomizedAllPairs
