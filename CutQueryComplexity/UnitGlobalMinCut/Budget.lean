import CutQueryComplexity.UnitGlobalMinCut.Routing
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Parameters and budget arithmetic (plan milestone 5)

`L = ⌈log₂(2n)⌉` (`logL`), `r = ⌈n^{1/3}⌉` (`cubeRoot`, the least `r` with `n ≤ r³`), and
`s = r L` (`sParam`). The cap is `budget n = 10⁶ · n · r · L²`, kept in this integer form until
`budget_le_real`, which uses `r ≤ 2 n^{1/3}` to give `budget n ≤ 2·10⁶ · n^{4/3} · L²`.

The lemmas here are pure arithmetic used by the endpoint's cost proof:

* `selFuel_mul_le`: the selection fuel `T = 2L(⌊n/s⌋ + 1)` satisfies `T r ≤ 4n` when `s ≤ n`;
* `sq_add_le`: if moreover the number `k` of nonsingleton blocks has `k r ≤ 16 n + r`, then
  `(T + k)² ≤ 441 n r` (uses `n ≤ r³` and `r ≤ n`);
* `searchDepth_succ_le`: `⌈log₂ n⌉ + 1 ≤ 2L`.
-/

set_option autoImplicit false

namespace CutQueryComplexity.UnitGlobalMinCut

open Finset

/-- `L = ⌈log₂(2n)⌉`. -/
def logL (n : ℕ) : ℕ := Nat.clog 2 (2 * n)

theorem exists_cube_ge (n : ℕ) : ∃ r, n ≤ r ^ 3 :=
  ⟨n, Nat.le_self_pow (by norm_num) n⟩

/-- `r = ⌈n^{1/3}⌉`: the least `r` with `n ≤ r³`. -/
def cubeRoot (n : ℕ) : ℕ := Nat.find (exists_cube_ge n)

/-- `s = r L`. -/
def sParam (n : ℕ) : ℕ := cubeRoot n * logL n

/-- The constant of the cap. -/
def budgetConst : ℕ := 10 ^ 6

/-- **The cap**: `10⁶ · n · r · L²`. -/
def budget (n : ℕ) : ℕ := budgetConst * n * cubeRoot n * logL n ^ 2

theorem le_cubeRoot_cube (n : ℕ) : n ≤ cubeRoot n ^ 3 := Nat.find_spec (exists_cube_ge n)

theorem cubeRoot_le (n : ℕ) : cubeRoot n ≤ n := by
  exact Nat.find_min' _ (Nat.le_self_pow (by norm_num) n)

theorem one_le_cubeRoot {n : ℕ} (hn : 1 ≤ n) : 1 ≤ cubeRoot n := by
  by_contra h
  have h0 : cubeRoot n = 0 := by omega
  have := le_cubeRoot_cube n
  rw [h0] at this
  simp at this
  omega

theorem cubeRoot_sub_one_cube_lt {n : ℕ} (hn : 1 ≤ n) : (cubeRoot n - 1) ^ 3 < n := by
  have h1 := one_le_cubeRoot hn
  have := Nat.find_min (exists_cube_ge n) (m := cubeRoot n - 1) (by unfold cubeRoot at h1 ⊢; omega)
  omega

theorem one_le_logL {n : ℕ} (hn : 1 ≤ n) : 1 ≤ logL n := by
  unfold logL
  rw [Nat.clog_of_two_le (by norm_num) (by omega)]
  omega

theorem searchDepth_succ_le (V : Type) [Fintype V] (hn : 1 ≤ Fintype.card V) :
    searchDepth V + 1 ≤ 2 * logL (Fintype.card V) := by
  have h1 : searchDepth V ≤ logL (Fintype.card V) := Nat.clog_mono_right 2 (by omega)
  have h2 := one_le_logL hn
  omega

/-- `T r ≤ 4n` for the selection fuel when `s = r L ≤ n`. -/
theorem selFuel_mul_le {n r L : ℕ} (hs : r * L ≤ n) :
    selFuel n (r * L) L * r ≤ 4 * n := by
  unfold selFuel
  have h := Nat.div_mul_le_self n (r * L)
  have e : 2 * L * (n / (r * L) + 1) * r = 2 * (n / (r * L) * (r * L)) + 2 * (r * L) := by ring
  rw [e]
  omega

/-- `(T + k)² ≤ 441 n r` when `T r ≤ 4n`, `k r ≤ 16 n + r`, `1 ≤ r ≤ n ≤ r³`. -/
theorem sq_add_le {n r T k : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) (hn3 : n ≤ r ^ 3)
    (hT : T * r ≤ 4 * n) (hk : k * r ≤ 16 * n + r) : (T + k) ^ 2 ≤ 441 * n * r := by
  have h1 : (T + k) * r ≤ 21 * n := by nlinarith
  have h2 : ((T + k) * r) ^ 2 ≤ (21 * n) ^ 2 := Nat.pow_le_pow_left h1 2
  have h3 : (21 * n) ^ 2 ≤ 441 * n * r * r ^ 2 := by nlinarith
  have h4 : (T + k) ^ 2 * r ^ 2 ≤ 441 * n * r * r ^ 2 := by
    calc (T + k) ^ 2 * r ^ 2 = ((T + k) * r) ^ 2 := by ring
      _ ≤ _ := h2.trans h3
  exact Nat.le_of_mul_le_mul_right h4 (by positivity)

/-- `r ≤ 2 n^{1/3}`. -/
theorem cubeRoot_le_two_rpow {n : ℕ} (hn : 1 ≤ n) :
    (cubeRoot n : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 3 : ℝ) := by
  have h1 := one_le_cubeRoot hn
  have hlt := cubeRoot_sub_one_cube_lt hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hnR (by norm_num)
  have hcube : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hsub : ((cubeRoot n : ℝ) - 1) < (n : ℝ) ^ (1 / 3 : ℝ) := by
    by_contra hcon
    push Not at hcon
    have hle : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) ≤ ((cubeRoot n : ℝ) - 1) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (by positivity) hcon 3
    rw [hcube] at hle
    have : ((cubeRoot n - 1 : ℕ) : ℝ) = (cubeRoot n : ℝ) - 1 := by
      rw [Nat.cast_sub h1]; simp
    have hlt' : (((cubeRoot n - 1) ^ 3 : ℕ) : ℝ) < n := by exact_mod_cast hlt
    push_cast [Nat.cast_sub h1] at hlt'
    linarith
  linarith

/-- **The real form of the cap**: `budget n ≤ 2·10⁶ · n^{4/3} · L²`. -/
theorem budget_le_real {n : ℕ} (hn : 1 ≤ n) :
    (budget n : ℝ) ≤ 2 * budgetConst * (n : ℝ) ^ (4 / 3 : ℝ) * (logL n : ℝ) ^ 2 := by
  have hr := cubeRoot_le_two_rpow hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h43 : (n : ℝ) ^ (4 / 3 : ℝ) = n * (n : ℝ) ^ (1 / 3 : ℝ) := by
    rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add hnR, Real.rpow_one]
  unfold budget
  push_cast
  rw [h43]
  have hL : (0 : ℝ) ≤ (logL n : ℝ) ^ 2 := by positivity
  have hC : (0 : ℝ) ≤ budgetConst := by positivity
  have := mul_le_mul_of_nonneg_left hr (mul_nonneg hC hnR.le)
  nlinarith

end CutQueryComplexity.UnitGlobalMinCut
