import CutQueryComplexity.DeterministicSparsifier.Spectral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.IntervalCases

/-! # Numerical facts for Proposition 14 and Theorem 1 (det-sparsifier.tex, §§4.5–4.6)

Standalone real and natural-number lemmas used by the induction over exponents (Proposition 14,
`prop:grid`, Section 4.5 `sec:induction`) and by the choice of the exponent in the proof of
Theorem 1 (`thm:main`, Section 4.6 `sec:choose`). No programs or graphs appear here.

* The grid `t_k = ½(2/3)^k` (`gridPt`) and `f(t) = t^{-2} ln(2/t)` (`gridF`), with
  `f(3t/2) ≤ (4/9) f(t)` (`gridF_three_halves_le`).
* For an exponent `t`: the depth `h` (`depth`), the exponents `p_i` (`pExp`) and `eq:slack`
  (`slack_le`, `slack_lt`, `slack_sum`). The quantities `q = n^{1+t}`, `A = n^{1−t}`, `σ = 3t/4`
  and `ρ = t/2` are written out in the statements.
* The threshold `N_t` (`Nthr`) and the test `eq:absorb` (`Absorb`), with `absorb_of_Nthr_le`.
* The parameters `s_i, P_i, r, M_i` (`sPar`, `PPar`, `rPar`, `MPar`), the loads `ℓ_i` of
  `eq:load` (`loadPar`), the factors `B_ij` (`BPar`) and `a(t)` (`aFac`), with the bounds of the
  paragraphs "Parameters", "Graphs involving the last type", "Pairs of point-mass types"
  (`eq:product` is `product_le`) and "Closing the induction" (`factor_le`).
* The cost terms (`row_cost_le`, `last_type_cost_le`, `MPar_mul_div_BPar_le`, `groups_sq_le`,
  `sq_le_Nthr_mul`) and the recursion: `K_t ≤ exp(C₁/t)(1 + N_t + K_{t'})` gives
  `K_t ≤ exp(C f(t))` with `C = 3(C₁ + 10⁴)` (`poly_le_exp`, `K_step`, `K_base`, `K_bound`).
* The choice of the exponent (`gExp`, `tauExp`, `uExp`, `chosenT`) and the two bounds of
  Theorem 1 (`bound_i`, `bound_ii`), packaged as `theorem1_bounds` in the form of the protected
  statement `deterministic_sparsifier`.

Differences from the paper's text (no statement used later changes):
* `absorb_real` proves the threshold inequality with a tangent-line bound for `ln(1 + y)` instead
  of the monotonicity of `y / ln(3000(1 + y))`.
* Some lemmas hold under weaker hypotheses than the paper states, e.g. the bounds on `P_i`
  without `eq:absorb`, and `M_i M_j^{t'} ≤ q` without `j < h`.
* The constants are explicit: `C₁ = D + 14` (`poly_le_exp`), `C = 3(C₁ + 10⁴)` (`K_step`),
  `C' = 18C + 1` for Theorem 1(ii) (`bound_ii`, with no case split at `L = 44`), and
  `C_ε = exp(C f((2/3) min{1/2, ε})) 2^{9/ε⁶}` for Theorem 1(i) (`bound_i`).
-/

set_option autoImplicit false

namespace CutQueryComplexity.DeterministicSparsifier.Params

open Real

noncomputable section

/-! ## The grid and the function `f` -/

/-- The grid point `t_k = ½ (2/3)^k`; the grid of Section 4.5 is `{½ (2/3)^k : k ≥ 0}`. -/
def gridPt (k : ℕ) : ℝ := (1 / 2) * (2 / 3) ^ k

/-- `f(t) = t^{-2} ln(2/t)` (Proposition 14, `prop:grid`). -/
def gridF (t : ℝ) : ℝ := Real.log (2 / t) / t ^ 2

/-- `t_0 = 1/2`, the base of the induction (Proposition 14). -/
theorem gridPt_zero : gridPt 0 = 1 / 2 := by simp [gridPt]

/-- Grid points are positive. -/
theorem gridPt_pos (k : ℕ) : 0 < gridPt k := by unfold gridPt; positivity

/-- `t_{k+1} = (2/3) t_k`. -/
theorem gridPt_succ (k : ℕ) : gridPt (k + 1) = 2 / 3 * gridPt k := by
  unfold gridPt; rw [pow_succ]; ring

/-- Grid points are at most `1/2`, as Definition 6 (`def:T`) requires. -/
theorem gridPt_le_half (k : ℕ) : gridPt k ≤ 1 / 2 := by
  unfold gridPt
  have : (2 / 3 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

/-- The previous exponent of a grid point after the first: `t' = 3t/2` with `t = t_{k+1}` is
`t_k` (Proposition 14: "the previous exponent `t' = 3t/2` belongs to the grid"). -/
theorem three_halves_gridPt_succ (k : ℕ) : 3 * gridPt (k + 1) / 2 = gridPt k := by
  rw [gridPt_succ]; ring

/-- Every grid point after the first is at most `1/3` (Proposition 14: "Otherwise `t ≤ 1/3`"). -/
theorem gridPt_succ_le_third (k : ℕ) : gridPt (k + 1) ≤ 1 / 3 := by
  rw [gridPt_succ]; have := gridPt_le_half k; linarith

/-- The grid points decrease. -/
theorem gridPt_anti {j k : ℕ} (hjk : j ≤ k) : gridPt k ≤ gridPt j := by
  unfold gridPt
  have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num) hjk
  linarith

/-- Every positive number bounds some grid point from above (used for (i) of Theorem 1). -/
theorem exists_gridPt_le {ε : ℝ} (hε : 0 < ε) : ∃ k, gridPt k ≤ ε := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 / 3 : ℝ) < 1)
  refine ⟨k, ?_⟩
  unfold gridPt
  have : 0 ≤ (2 / 3 : ℝ) ^ k := by positivity
  linarith

/-- `ln(2/t) ≥ 1` on `(0, 1/2]` (the paper uses `u = ln(2/t) ≥ ln 4`). -/
theorem one_le_log_two_div {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 1 ≤ Real.log (2 / t) := by
  have h4 : (4 : ℝ) ≤ 2 / t := by rw [le_div_iff₀ ht0]; linarith
  have he : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (2 / t) := Real.log_le_log (Real.exp_pos 1) (he.trans h4)

/-- `f(t) > 0` on `(0, 1/2]`. -/
theorem gridF_pos {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 0 < gridF t := by
  unfold gridF
  have := one_le_log_two_div ht0 ht
  positivity

/-- `f(1/2) = 4 ln 4`. -/
theorem gridF_half : gridF (1 / 2) = 4 * Real.log 4 := by
  unfold gridF; norm_num; ring

/-- `f(3t/2) ≤ (4/9) f(t)` (Proposition 14, "Closing the induction"); it holds for every
`t > 0`. -/
theorem gridF_three_halves_le {t : ℝ} (ht : 0 < t) : gridF (3 * t / 2) ≤ 4 / 9 * gridF t := by
  unfold gridF
  have h1 : Real.log (2 / (3 * t / 2)) ≤ Real.log (2 / t) := by
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ (by positivity) ht]; nlinarith
  have e : Real.log (2 / (3 * t / 2)) / (3 * t / 2) ^ 2 =
      4 / 9 * (Real.log (2 / (3 * t / 2)) / t ^ 2) := by
    field_simp; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (by positivity)) (by norm_num)

/-- `f` is decreasing on `(0, 2]`. -/
theorem gridF_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2) : gridF b ≤ gridF a := by
  unfold gridF
  have hb0 : 0 < b := lt_of_lt_of_le ha hab
  have hlogb : 0 ≤ Real.log (2 / b) := Real.log_nonneg (by rw [le_div_iff₀ hb0]; linarith)
  have hlog : Real.log (2 / b) ≤ Real.log (2 / a) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) ha hab)
  calc Real.log (2 / b) / b ^ 2 ≤ Real.log (2 / a) / b ^ 2 :=
        div_le_div_of_nonneg_right hlog (by positivity)
    _ ≤ Real.log (2 / a) / a ^ 2 :=
        div_le_div_of_nonneg_left (le_trans hlogb hlog) (by positivity)
          (pow_le_pow_left₀ ha.le hab 2)

/-- `1/t ≤ f(t)` on `(0, 1/2]`. -/
theorem inv_le_gridF {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 1 / t ≤ gridF t := by
  unfold gridF
  have hl := one_le_log_two_div ht0 ht
  rw [div_le_div_iff₀ ht0 (by positivity)]
  nlinarith

/-- `4 ≤ f(t)` on `(0, 1/2]`. -/
theorem four_le_gridF {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2) : 4 ≤ gridF t := by
  unfold gridF
  have hl := one_le_log_two_div ht0 ht
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-! ## The depth and the exponents `p_i` -/

/-- The depth `h = 1 + ⌊(1 − t − σ)/ρ⌋` with `σ = 3t/4` and `ρ = t/2` (Proposition 14). The
natural floor `⌊·⌋₊` agrees with the integer floor for `t ≤ 4/7`, in particular on the grid. -/
def depth (t : ℝ) : ℕ := 1 + ⌊(1 - t - 3 * t / 4) / (t / 2)⌋₊

/-- The exponent `p_i = σ + (i − 1)ρ = 3t/4 + (i − 1) t/2` (Proposition 14). -/
def pExp (t : ℝ) (i : ℕ) : ℝ := 3 * t / 4 + ((i : ℝ) - 1) * (t / 2)

/-- `1 ≤ h` (Proposition 14: "The depth obeys `1 ≤ h ≤ 2/t`"). -/
theorem one_le_depth (t : ℝ) : 1 ≤ depth t := by unfold depth; omega

/-- `p_1 = σ = 3t/4`. -/
theorem pExp_one (t : ℝ) : pExp t 1 = 3 * t / 4 := by simp [pExp]

/-- `p_{i+1} = p_i + ρ`. -/
theorem pExp_succ (t : ℝ) (i : ℕ) : pExp t (i + 1) = pExp t i + t / 2 := by
  unfold pExp; push_cast; ring

/-- `p_i` increases with `i`. -/
theorem pExp_mono {t : ℝ} (ht : 0 ≤ t) {i j : ℕ} (hij : i ≤ j) : pExp t i ≤ pExp t j := by
  unfold pExp
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  nlinarith

/-- `p_h = σ + ⌊(1 − t − σ)/ρ⌋ ρ`. -/
theorem pExp_depth (t : ℝ) :
    pExp t (depth t) = 3 * t / 4 + (⌊(1 - t - 3 * t / 4) / (t / 2)⌋₊ : ℝ) * (t / 2) := by
  unfold pExp depth; push_cast; ring

/-- For `t = 1/2` the depth is `h = 1` (Proposition 14). -/
theorem depth_half : depth (1 / 2) = 1 := by
  unfold depth
  have : ⌊(1 - (1 / 2 : ℝ) - 3 * (1 / 2) / 4) / ((1 / 2) / 2)⌋₊ = 0 :=
    Nat.floor_eq_zero.mpr (by norm_num)
  rw [this]

/-- `h ≤ 2/t` (Proposition 14: "The depth obeys `1 ≤ h ≤ 2/t`"). -/
theorem depth_le {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2) : (depth t : ℝ) ≤ 2 / t := by
  unfold depth
  have hx : 0 ≤ (1 - t - 3 * t / 4) / (t / 2) := div_nonneg (by linarith) (by linarith)
  have hfl := Nat.floor_le hx
  have e : (1 - t - 3 * t / 4) / (t / 2) = 2 / t - 7 / 2 := by field_simp; ring
  push_cast
  linarith

/-- `eq:slack`, first part: `p_h ≤ 1 − t`. -/
theorem slack_le {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2) : pExp t (depth t) ≤ 1 - t := by
  rw [pExp_depth]
  have hx : 0 ≤ (1 - t - 3 * t / 4) / (t / 2) := div_nonneg (by linarith) (by linarith)
  have hfl := Nat.floor_le hx
  have e : (1 - t - 3 * t / 4) / (t / 2) * (t / 2) = 1 - t - 3 * t / 4 :=
    div_mul_cancel₀ _ (by positivity)
  nlinarith

/-- `eq:slack`, second part: `1 − t < p_h + ρ`. -/
theorem slack_lt {t : ℝ} (ht0 : 0 < t) : 1 - t < pExp t (depth t) + t / 2 := by
  rw [pExp_depth]
  have hfl := Nat.lt_floor_add_one ((1 - t - 3 * t / 4) / (t / 2))
  have e : (1 - t - 3 * t / 4) / (t / 2) * (t / 2) = 1 - t - 3 * t / 4 :=
    div_mul_cancel₀ _ (by positivity)
  nlinarith

/-- `eq:slack`, third part: `σ + p_h > 1 − t + t/4`. -/
theorem slack_sum {t : ℝ} (ht0 : 0 < t) : 1 - t + t / 4 < 3 * t / 4 + pExp t (depth t) := by
  have := slack_lt ht0
  linarith

/-- Below the depth, `p_i ≤ p_h − ρ ≤ 1 − 3t/2`. -/
theorem pExp_le_of_lt_depth {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2) {i : ℕ} (hi : i < depth t) :
    pExp t i ≤ 1 - 3 * t / 2 := by
  have h1 : pExp t (i + 1) ≤ pExp t (depth t) := pExp_mono ht0.le hi
  rw [pExp_succ] at h1
  have := slack_le ht0 ht
  linarith

/-- For `i ≤ h`, `p_i ≤ p_h ≤ 1 − t` (`eq:slack`). -/
theorem pExp_le_of_le_depth {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2) {i : ℕ}
    (hi : i ≤ depth t) : pExp t i ≤ 1 - t :=
  (pExp_mono ht0.le hi).trans (slack_le ht0 ht)

/-- `p_i > 0` for `i ≥ 1`. -/
theorem pExp_pos {t : ℝ} (ht0 : 0 < t) {i : ℕ} (hi : 1 ≤ i) : 0 < pExp t i := by
  have := pExp_mono ht0.le hi
  rw [pExp_one] at this
  linarith

/-! ## The length `L = ⌈log₂(2n)⌉` -/

theorem one_le_logLen {n : ℕ} (hn : 1 ≤ n) : 1 ≤ logLen n := by
  unfold logLen
  exact Nat.clog_pos (by norm_num) (by omega)

/-- `L ≥ 2` for `n ≥ 2`. -/
theorem two_le_logLen {n : ℕ} (hn : 2 ≤ n) : 2 ≤ logLen n := by
  unfold logLen
  exact (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by omega)

/-- `2n ≤ 2^L`. -/
theorem two_mul_le_pow_logLen (n : ℕ) : 2 * n ≤ 2 ^ logLen n :=
  Nat.le_pow_clog (by norm_num) _

/-- `2^{L−1} < 2n`. -/
theorem pow_logLen_lt {n : ℕ} (hn : 1 ≤ n) : 2 ^ (logLen n - 1) < 2 * n := by
  have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := 2 * n) (by omega)
  simpa [logLen, Nat.pred_eq_sub_one] using this

/-- `ln n ≤ (L − 1) ln 2`, from `2n ≤ 2^L`. -/
theorem log_le_logLen_mul {n : ℕ} (hn : 1 ≤ n) :
    Real.log n ≤ ((logLen n : ℝ) - 1) * Real.log 2 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h : (2 * n : ℝ) ≤ (2 : ℝ) ^ logLen n := by exact_mod_cast two_mul_le_pow_logLen n
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by norm_num) hnpos.ne', Real.log_pow] at hl
  linarith

/-- `(L − 2) ln 2 < ln n`, from `2^{L−1} < 2n`. -/
theorem logLen_mul_lt {n : ℕ} (hn : 1 ≤ n) :
    ((logLen n : ℝ) - 2) * Real.log 2 < Real.log n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h : (2 : ℝ) ^ (logLen n - 1) < 2 * n := by exact_mod_cast pow_logLen_lt hn
  have hl := Real.log_lt_log (by positivity) h
  rw [Real.log_mul (by norm_num) hnpos.ne', Real.log_pow] at hl
  have hL := one_le_logLen hn
  have hc : ((logLen n - 1 : ℕ) : ℝ) = (logLen n : ℝ) - 1 := by
    rw [Nat.cast_sub hL]; simp
  rw [hc] at hl
  linarith

/-- `L ≤ 2 + 2 ln n`. -/
theorem logLen_le_log {n : ℕ} (hn : 1 ≤ n) : (logLen n : ℝ) ≤ 2 + 2 * Real.log n := by
  have h := logLen_mul_lt hn
  have hl2 := Real.log_two_gt_d9
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  rcases le_or_gt (logLen n : ℝ) 2 with hL | hL
  · linarith
  · have : ((logLen n : ℝ) - 2) * (1 / 2) ≤ ((logLen n : ℝ) - 2) * Real.log 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith

/-- `ln(1000 L) ≤ ln 2000 + ln(1 + ln n)`. -/
theorem log_thousand_logLen_le {n : ℕ} (hn : 1 ≤ n) :
    Real.log (1000 * (logLen n : ℝ)) ≤ Real.log 2000 + Real.log (1 + Real.log n) := by
  have hL1 : (1 : ℝ) ≤ logLen n := by exact_mod_cast one_le_logLen hn
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  rw [← Real.log_mul (by norm_num) (by positivity)]
  apply Real.log_le_log (by positivity)
  have := logLen_le_log hn
  nlinarith

/-! ## The threshold `N_t` and the test `eq:absorb` -/

/-- The threshold `N_t = ⌈exp(10⁴ f(t))⌉` (Proposition 14, "A common threshold"). -/
def Nthr (t : ℝ) : ℕ := ⌈Real.exp (10 ^ 4 * gridF t)⌉₊

/-- The test `eq:absorb`: `(1000 L)^{20/t} ≤ n^{t/8}`, with `L = ⌈log₂(2n)⌉ = logLen n`. -/
def Absorb (t : ℝ) (n : ℕ) : Prop := (1000 * (logLen n : ℝ)) ^ (20 / t) ≤ (n : ℝ) ^ (t / 8)

/-- The real inequality behind the threshold: with `y = ln n ≥ 10⁴ f(t)`,
`160 (ln 2000 + ln(1 + y)) ≤ t² y`. The paper argues with `ln(3000(1+y))` and the monotonicity
of `y / ln(3000(1+y))`; here the increment `ln(1+y) − ln(1+y₀)` is bounded by
`(y − y₀)/(1 + y₀)` instead, with `y₀ = 10⁴ f(t)`. -/
theorem absorb_real {t y : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2) (hy : 10 ^ 4 * gridF t ≤ y) :
    160 * (Real.log 2000 + Real.log (1 + y)) ≤ t ^ 2 * y := by
  set u := Real.log (2 / t) with hu
  have hu1 : 1 ≤ u := one_le_log_two_div ht0 ht
  have hF : gridF t = u / t ^ 2 := rfl
  set y₀ := 10 ^ 4 * gridF t with hy₀
  have ht2 : 0 < t ^ 2 := by positivity
  have hty₀ : t ^ 2 * y₀ = 10 ^ 4 * u := by rw [hy₀, hF]; field_simp
  have hy₀4 : 4 * 10 ^ 4 ≤ y₀ := by
    have := four_le_gridF ht0 ht; rw [hy₀]; linarith
  -- the increment of the logarithm
  have h1 : Real.log (1 + y) ≤ Real.log (1 + y₀) + (y - y₀) / (1 + y₀) := by
    have hpos : 0 < (1 + y) / (1 + y₀) := div_pos (by linarith) (by linarith)
    have hle := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_div (by linarith) (by linarith)] at hle
    have e : (1 + y) / (1 + y₀) - 1 = (y - y₀) / (1 + y₀) := by
      field_simp; ring
    linarith
  have h2 : 160 * ((y - y₀) / (1 + y₀)) ≤ t ^ 2 * y - t ^ 2 * y₀ := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    have hd : 0 ≤ y - y₀ := by linarith
    have : 160 ≤ t ^ 2 * (1 + y₀) := by nlinarith
    nlinarith
  -- the logarithm at `y₀`
  have hlogt : Real.log t = Real.log 2 - u := by
    rw [hu, Real.log_div (by norm_num) ht0.ne']; ring
  have h3 : Real.log (1 + y₀) ≤ Real.log (10 ^ 4) - Real.log 2 + 3 * u - 1 := by
    have h2y : Real.log (1 + y₀) ≤ Real.log (2 * y₀) :=
      Real.log_le_log (by linarith) (by linarith)
    have hy0eq : 2 * y₀ = 2 * 10 ^ 4 * u / t ^ 2 := by rw [hy₀, hF]; ring
    have hlog2y : Real.log (2 * y₀) =
        Real.log 2 + Real.log (10 ^ 4) + Real.log u - 2 * Real.log t := by
      rw [hy0eq, Real.log_div (by positivity) ht2.ne', Real.log_mul (by positivity) (by linarith),
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow t 2]
      push_cast; ring
    have hlogu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos (by linarith)
    linarith
  -- numerical constants
  have hl2000 : Real.log 2000 ≤ 11 * Real.log 2 := by
    have e : (11 : ℝ) * Real.log 2 = Real.log (2 ^ 11) := by rw [Real.log_pow]; norm_num
    rw [e]; exact Real.log_le_log (by norm_num) (by norm_num)
  have hl104 : Real.log (10 ^ 4) ≤ 14 * Real.log 2 := by
    have e : (14 : ℝ) * Real.log 2 = Real.log (2 ^ 14) := by rw [Real.log_pow]; norm_num
    rw [e]; exact Real.log_le_log (by norm_num) (by norm_num)
  have hl2 := Real.log_two_lt_d9
  nlinarith

/-- **`eq:absorb` holds from `N_t` on** (Proposition 14: "so the test holds whenever
`n ≥ N_t`"). -/
theorem absorb_of_Nthr_le {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2) {n : ℕ} (hn : Nthr t ≤ n) :
    Absorb t n := by
  have hNn : (Nthr t : ℝ) ≤ n := by exact_mod_cast hn
  have hexp : Real.exp (10 ^ 4 * gridF t) ≤ n := (Nat.le_ceil _).trans hNn
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hexp
  have hn1 : 1 ≤ n := by exact_mod_cast hnpos
  have hy : 10 ^ 4 * gridF t ≤ Real.log n := by
    rw [← Real.log_exp (10 ^ 4 * gridF t)]; exact Real.log_le_log (Real.exp_pos _) hexp
  have hL1 : (1 : ℝ) ≤ logLen n := by exact_mod_cast one_le_logLen hn1
  have hkey := absorb_real ht0 ht hy
  have hlogL := log_thousand_logLen_le hn1
  unfold Absorb
  rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos hnpos]
  apply Real.exp_le_exp.mpr
  have e1 : Real.log (1000 * (logLen n : ℝ)) * (20 / t) =
      (160 * Real.log (1000 * (logLen n : ℝ))) / (8 * t) := by field_simp; ring_nf
  have e2 : Real.log n * (t / 8) = (t ^ 2 * Real.log n) / (8 * t) := by field_simp
  rw [e1, e2]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

/-- When `eq:absorb` fails, `n < N_t` (the exact-recovery branch of Proposition 14). -/
theorem lt_Nthr_of_not_absorb {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2) {n : ℕ}
    (h : ¬ Absorb t n) : n < Nthr t := by
  by_contra hcon
  exact h (absorb_of_Nthr_le ht0 ht (not_lt.mp hcon))

/-- The cost of exact recovery below the threshold: `n² ≤ N_t q` with `q = n^{1+t}`
(Proposition 14: "This branch costs at most `C N_t q` queries"). -/
theorem sq_le_Nthr_mul {t : ℝ} (ht0 : 0 ≤ t) {n : ℕ} (hn : n ≤ Nthr t) :
    (n : ℝ) ^ 2 ≤ Nthr t * (n : ℝ) ^ (1 + t) := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp; positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hpos
  have hnpos : (0 : ℝ) < n := by linarith
  have e : (n : ℝ) ^ 2 = (n : ℝ) ^ (1 - t) * (n : ℝ) ^ (1 + t) := by
    rw [← Real.rpow_add hnpos, ← Real.rpow_natCast]; norm_num
  have h1 : (n : ℝ) ^ (1 - t) ≤ n := by
    have := Real.rpow_le_rpow_of_exponent_le hn1 (show 1 - t ≤ 1 by linarith)
    simpa using this
  have h2 : (n : ℝ) ≤ Nthr t := by exact_mod_cast hn
  rw [e]
  exact mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)

/-- `N_t ≤ exp(10⁴ f(t)) + 1`. -/
theorem Nthr_le (t : ℝ) : (Nthr t : ℝ) ≤ Real.exp (10 ^ 4 * gridF t) + 1 :=
  (Nat.ceil_lt_add_one (Real.exp_pos _).le).le

/-! ## Consequences of `eq:absorb` -/

section absorb

variable {t : ℝ} {n : ℕ}

/-- `1000 L ≥ 1`. -/
theorem one_le_thousand_logLen (hn : 1 ≤ n) : (1 : ℝ) ≤ 1000 * logLen n := by
  have : (1 : ℝ) ≤ logLen n := by exact_mod_cast one_le_logLen hn
  linarith

/-- `n^a ≤ n^b` for `a ≤ b` and `n ≥ 1`. -/
theorem rpow_mono_exp (hn : 1 ≤ n) {a b : ℝ} (hab : a ≤ b) : (n : ℝ) ^ a ≤ (n : ℝ) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hab

/-- Absorption under `eq:absorb`: every power `(1000 L)^e` with `e ≤ 20/t` is at most
`n^{t/8}`. -/
theorem absorb_rpow (hn : 1 ≤ n) (hab : Absorb t n) {e : ℝ} (he : e ≤ 20 / t) :
    (1000 * (logLen n : ℝ)) ^ e ≤ (n : ℝ) ^ (t / 8) :=
  (Real.rpow_le_rpow_of_exponent_le (one_le_thousand_logLen hn) he).trans hab

/-- Absorption with a natural exponent `k ≤ 20/t`. -/
theorem absorb_pow (hn : 1 ≤ n) (hab : Absorb t n) {k : ℕ} (hk : (k : ℝ) ≤ 20 / t) :
    (1000 * (logLen n : ℝ)) ^ k ≤ (n : ℝ) ^ (t / 8) := by
  rw [← Real.rpow_natCast]; exact absorb_rpow hn hab hk

/-- Under `eq:absorb`, `1000 L ≤ n^{t/8}`. -/
theorem thousand_logLen_le (ht0 : 0 < t) (ht : t ≤ 1 / 2) (hn : 1 ≤ n) (hab : Absorb t n) :
    1000 * (logLen n : ℝ) ≤ (n : ℝ) ^ (t / 8) := by
  have h : ((1 : ℕ) : ℝ) ≤ 20 / t := by rw [le_div_iff₀ ht0]; push_cast; linarith
  simpa using absorb_pow hn hab h

/-- Under `eq:absorb`, `L ≤ n^e` for every `e ≥ t/8`. -/
theorem logLen_le_rpow (ht0 : 0 < t) (ht : t ≤ 1 / 2) (hn : 1 ≤ n) (hab : Absorb t n)
    {e : ℝ} (he : t / 8 ≤ e) : (logLen n : ℝ) ≤ (n : ℝ) ^ e := by
  have h1 := thousand_logLen_le ht0 ht hn hab
  have h2 := rpow_mono_exp hn he
  have : (0 : ℝ) ≤ logLen n := by positivity
  linarith

/-- Under `eq:absorb`, `1000 ≤ n^e` for every `e ≥ t/8`; in particular `n^e ≥ 2`. -/
theorem thousand_le_rpow (ht0 : 0 < t) (ht : t ≤ 1 / 2) (hn : 1 ≤ n) (hab : Absorb t n)
    {e : ℝ} (he : t / 8 ≤ e) : (1000 : ℝ) ≤ (n : ℝ) ^ e := by
  have h1 := thousand_logLen_le ht0 ht hn hab
  have h2 := rpow_mono_exp hn he
  have : (1 : ℝ) ≤ logLen n := by exact_mod_cast one_le_logLen hn
  linarith

/-- `n^σ L ≤ n^t` with `σ = 3t/4` (Proposition 14, "Parameters"). -/
theorem rpow_sigma_mul_logLen_le (ht0 : 0 < t) (ht : t ≤ 1 / 2) (hn : 1 ≤ n)
    (hab : Absorb t n) : (n : ℝ) ^ (3 * t / 4) * logLen n ≤ (n : ℝ) ^ t := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hL := logLen_le_rpow ht0 ht hn hab (e := t / 4) (by linarith)
  calc (n : ℝ) ^ (3 * t / 4) * logLen n ≤ (n : ℝ) ^ (3 * t / 4) * (n : ℝ) ^ (t / 4) :=
        mul_le_mul_of_nonneg_left hL (by positivity)
    _ = (n : ℝ) ^ t := by rw [← Real.rpow_add hnpos]; ring_nf

end absorb

/-! ## The parameters `s_i`, `P_i`, `r`, `M_i` -/

/-- `s₁ = ⌊n^σ⌋` and `s_i = ⌊n^ρ⌋` for `i ≥ 2`, with `σ = 3t/4`, `ρ = t/2` (Proposition 14,
"Parameters"; the value at `i = 0` is never used). -/
def sPar (t : ℝ) (n i : ℕ) : ℕ :=
  if i ≤ 1 then ⌊(n : ℝ) ^ (3 * t / 4)⌋₊ else ⌊(n : ℝ) ^ (t / 2)⌋₊

/-- `P_i = s₁ ⋯ s_i` (`P₀ = 1`). -/
def PPar (t : ℝ) (n i : ℕ) : ℕ := ∏ k ∈ Finset.range i, sPar t n (k + 1)

/-- The exponent `⌈log₂ n^t⌉` of the common denominator `r`. -/
def rExp (t : ℝ) (n : ℕ) : ℕ := ⌈Real.logb 2 ((n : ℝ) ^ t)⌉₊

/-- The common denominator `r = 2^{⌈log₂ n^t⌉}` (Proposition 14, "Parameters"); the natural
ceiling agrees with the integer ceiling for `n ≥ 1` and `t ≥ 0`. -/
def rPar (t : ℝ) (n : ℕ) : ℕ := 2 ^ rExp t n

/-- The pool bound `M_i = ⌈n (10L)^i / P_i⌉` (Proposition 14, "Parameters"). -/
def MPar (t : ℝ) (n i : ℕ) : ℕ := ⌈(n : ℝ) * (10 * (logLen n : ℝ)) ^ i / (PPar t n i : ℝ)⌉₊

/-- `⌊x⌋ ≥ x/2` for `x ≥ 1`. -/
theorem half_le_floor {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ ⌊x⌋₊ := by
  have h1 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff x).mpr hx
  have h2 := Nat.lt_floor_add_one x
  linarith

/-- `⌈x⌉ ≤ 2x` for `x ≥ 1`. -/
theorem ceil_le_two_mul {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
  have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ x)
  linarith

section params

variable {t : ℝ} {n : ℕ}

/-- `s₁ = ⌊n^{3t/4}⌋`. -/
theorem sPar_one (t : ℝ) (n : ℕ) : sPar t n 1 = ⌊(n : ℝ) ^ (3 * t / 4)⌋₊ := by simp [sPar]

/-- `s_i = ⌊n^{t/2}⌋` for `i ≥ 2`. -/
theorem sPar_of_two_le {i : ℕ} (hi : 2 ≤ i) : sPar t n i = ⌊(n : ℝ) ^ (t / 2)⌋₊ := by
  simp [sPar, show ¬ i ≤ 1 by omega]

/-- `n^e ≥ 1` for `n ≥ 1` and `e ≥ 0`. -/
theorem one_le_rpow_nat (hn : 1 ≤ n) {e : ℝ} (he : 0 ≤ e) : (1 : ℝ) ≤ (n : ℝ) ^ e :=
  Real.one_le_rpow (by exact_mod_cast hn) he

/-- `s_i ≤ n^σ` for every `i`. -/
theorem sPar_le_sigma (hn : 1 ≤ n) (ht : 0 ≤ t) (i : ℕ) :
    (sPar t n i : ℝ) ≤ (n : ℝ) ^ (3 * t / 4) := by
  unfold sPar
  split_ifs
  · exact Nat.floor_le (by positivity)
  · exact (Nat.floor_le (by positivity)).trans (rpow_mono_exp hn (by linarith))

/-- `s_i ≤ n^ρ` for `i ≥ 2`. -/
theorem sPar_le_rho {i : ℕ} (hi : 2 ≤ i) : (sPar t n i : ℝ) ≤ (n : ℝ) ^ (t / 2) := by
  rw [sPar_of_two_le hi]; exact Nat.floor_le (by positivity)

/-- `s₁ ≥ n^σ/2`. -/
theorem half_le_sPar_one (hn : 1 ≤ n) (ht : 0 ≤ t) :
    (n : ℝ) ^ (3 * t / 4) / 2 ≤ sPar t n 1 := by
  rw [sPar_one]; exact half_le_floor (one_le_rpow_nat hn (by linarith))

/-- `s_i ≥ 1`. -/
theorem one_le_sPar (hn : 1 ≤ n) (ht : 0 ≤ t) (i : ℕ) : 1 ≤ sPar t n i := by
  unfold sPar
  split_ifs
  · exact (Nat.one_le_floor_iff _).mpr (one_le_rpow_nat hn (by linarith))
  · exact (Nat.one_le_floor_iff _).mpr (one_le_rpow_nat hn (by linarith))

/-- `s_i ≥ 10 L` under `eq:absorb` (Proposition 14, "Parameters"). -/
theorem ten_logLen_le_sPar (ht0 : 0 < t) (ht : t ≤ 1 / 2) (hn : 1 ≤ n) (hab : Absorb t n)
    (i : ℕ) : 10 * logLen n ≤ sPar t n i := by
  have h1 := thousand_logLen_le ht0 ht hn hab
  have hL : (0 : ℝ) ≤ logLen n := by positivity
  unfold sPar
  split_ifs
  · apply Nat.le_floor
    have := rpow_mono_exp hn (show t / 8 ≤ 3 * t / 4 by linarith)
    push_cast; linarith
  · apply Nat.le_floor
    have := rpow_mono_exp hn (show t / 8 ≤ t / 2 by linarith)
    push_cast; linarith

/-- `s_i ≥ 2` under `eq:absorb` (Lemma 10 needs integers `s_i ≥ 2`). -/
theorem two_le_sPar (ht0 : 0 < t) (ht : t ≤ 1 / 2) (hn : 1 ≤ n) (hab : Absorb t n) (i : ℕ) :
    2 ≤ sPar t n i := by
  have := ten_logLen_le_sPar ht0 ht hn hab i
  have := one_le_logLen hn
  omega

/-- `P_0 = 1`. -/
theorem PPar_zero (t : ℝ) (n : ℕ) : PPar t n 0 = 1 := by simp [PPar]

/-- `P_{i+1} = P_i s_{i+1}`. -/
theorem PPar_succ (t : ℝ) (n i : ℕ) : PPar t n (i + 1) = PPar t n i * sPar t n (i + 1) := by
  simp [PPar, Finset.prod_range_succ]

/-- `P_1 = s_1`. -/
theorem PPar_one (t : ℝ) (n : ℕ) : PPar t n 1 = sPar t n 1 := by simp [PPar]

/-- `P_i > 0`. -/
theorem PPar_pos (hn : 1 ≤ n) (ht : 0 ≤ t) (i : ℕ) : 0 < PPar t n i := by
  unfold PPar
  exact Finset.prod_pos fun k _ => one_le_sPar hn ht (k + 1)

/-- `P_i` increases with `i`. -/
theorem PPar_mono (hn : 1 ≤ n) (ht : 0 ≤ t) {i j : ℕ} (hij : i ≤ j) :
    PPar t n i ≤ PPar t n j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [PPar_succ]
    exact ih.trans (Nat.le_mul_of_pos_right _ (one_le_sPar hn ht _))

/-- `s₁ ≤ P_i` for `i ≥ 1` (used in `eq:product`: `s_{j+1}/P_i ≤ s_{j+1}/s_1`). -/
theorem sPar_one_le_PPar (hn : 1 ≤ n) (ht : 0 ≤ t) {i : ℕ} (hi : 1 ≤ i) :
    sPar t n 1 ≤ PPar t n i := by
  rw [← PPar_one]; exact PPar_mono hn ht hi

/-- `P_i ≤ n^{p_i}` (Proposition 14, "Parameters"). -/
theorem PPar_le_rpow (hn : 1 ≤ n) (ht : 0 ≤ t) {i : ℕ} (hi : 1 ≤ i) :
    (PPar t n i : ℝ) ≤ (n : ℝ) ^ pExp t i := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  induction i, hi using Nat.le_induction with
  | base => rw [PPar_one, pExp_one]; exact sPar_le_sigma hn ht 1
  | succ i hi ih =>
    rw [PPar_succ, pExp_succ, Real.rpow_add hnpos]
    push_cast
    exact mul_le_mul ih (sPar_le_rho (by omega)) (by positivity) (by positivity)

/-- `2^{-i} n^{p_i} ≤ P_i` (Proposition 14, "Parameters"). -/
theorem rpow_le_PPar (hn : 1 ≤ n) (ht : 0 ≤ t) {i : ℕ} (hi : 1 ≤ i) :
    (n : ℝ) ^ pExp t i / 2 ^ i ≤ PPar t n i := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  induction i, hi using Nat.le_induction with
  | base => rw [PPar_one, pExp_one]; simpa using half_le_sPar_one hn ht
  | succ i hi ih =>
    rw [PPar_succ, pExp_succ, Real.rpow_add hnpos]
    push_cast
    have hs : (n : ℝ) ^ (t / 2) / 2 ≤ sPar t n (i + 1) := by
      rw [sPar_of_two_le (by omega)]; exact half_le_floor (one_le_rpow_nat hn (by linarith))
    calc (n : ℝ) ^ pExp t i * (n : ℝ) ^ (t / 2) / 2 ^ (i + 1)
        = ((n : ℝ) ^ pExp t i / 2 ^ i) * ((n : ℝ) ^ (t / 2) / 2) := by rw [pow_succ]; ring
      _ ≤ (PPar t n i : ℝ) * sPar t n (i + 1) :=
          mul_le_mul ih hs (by positivity) (by positivity)

/-- `P_i ≤ n^{p_i} ≤ n^{1−t} = A` for `i ≤ h`. -/
theorem PPar_le_A (ht0 : 0 < t) (ht : t ≤ 1 / 2) (hn : 1 ≤ n) {i : ℕ} (hi : i ≤ depth t) :
    (PPar t n i : ℝ) ≤ (n : ℝ) ^ (1 - t) := by
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0; rw [PPar_zero]; push_cast; exact one_le_rpow_nat hn (by linarith)
  · exact (PPar_le_rpow hn ht0.le hpos).trans (rpow_mono_exp hn (pExp_le_of_le_depth ht0 ht hi))

/-- `P_i ≤ n` for `i ≤ h`. -/
theorem PPar_le_n (ht0 : 0 < t) (ht : t ≤ 1 / 2) (hn : 1 ≤ n) {i : ℕ} (hi : i ≤ depth t) :
    (PPar t n i : ℝ) ≤ n := by
  have := rpow_mono_exp hn (show 1 - t ≤ 1 by linarith)
  rw [Real.rpow_one] at this
  exact (PPar_le_A ht0 ht hn hi).trans this

/-- `r > 0`. -/
theorem rPar_pos (t : ℝ) (n : ℕ) : 0 < rPar t n := by unfold rPar; positivity

/-- `n^t ≤ r`. -/
theorem rpow_le_rPar (hn : 1 ≤ n) : (n : ℝ) ^ t ≤ rPar t n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hx := Nat.le_ceil (Real.logb 2 ((n : ℝ) ^ t))
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hx
  rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast] at h
  unfold rPar rExp; push_cast; exact h

/-- `r ≤ 2 n^t` (Proposition 14, "Parameters"). -/
theorem rPar_le (hn : 1 ≤ n) (ht : 0 ≤ t) : (rPar t n : ℝ) ≤ 2 * (n : ℝ) ^ t := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hx0 : 0 ≤ Real.logb 2 ((n : ℝ) ^ t) :=
    Real.logb_nonneg (by norm_num) (one_le_rpow_nat hn ht)
  have hx := Nat.ceil_lt_add_one hx0
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hx.le
  rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
    Real.rpow_natCast, Real.rpow_one] at h
  unfold rPar rExp; push_cast; linarith

/-- `log₂(2r) = ⌈log₂ n^t⌉ + 1 ≤ L` (for the simulation cost `O(log²(2r))` of Lemma 11). -/
theorem rExp_add_one_le (hn : 1 ≤ n) (ht1 : t ≤ 1) :
    rExp t n + 1 ≤ logLen n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hL := one_le_logLen hn
  have hlog : Real.logb 2 (n : ℝ) ≤ (logLen n : ℝ) - 1 := by
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
    exact log_le_logLen_mul hn
  have hlogb0 : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have h1 : Real.logb 2 ((n : ℝ) ^ t) ≤ ((logLen n - 1 : ℕ) : ℝ) := by
    rw [Real.logb_rpow_eq_mul_logb_of_pos hnpos, Nat.cast_sub hL]
    push_cast
    nlinarith
  have := Nat.ceil_le.mpr h1
  unfold rExp
  omega

/-- `⌊log₂(2r)⌋ = ⌈log₂ n^t⌉ + 1`, since `r` is a power of two. -/
theorem natLog_two_mul_rPar (t : ℝ) (n : ℕ) : Nat.log 2 (2 * rPar t n) = rExp t n + 1 := by
  unfold rPar
  rw [← pow_succ', Nat.log_pow (by norm_num)]

/-- `⌈log₂(2r)⌉ = ⌈log₂ n^t⌉ + 1`, since `r` is a power of two. -/
theorem natClog_two_mul_rPar (t : ℝ) (n : ℕ) : Nat.clog 2 (2 * rPar t n) = rExp t n + 1 := by
  unfold rPar
  rw [← pow_succ', Nat.clog_pow _ _ (by norm_num)]

/-- `log₂(2r) = ⌈log₂ n^t⌉ + 1` as a real logarithm. -/
theorem logb_two_mul_rPar (t : ℝ) (n : ℕ) :
    Real.logb 2 (2 * (rPar t n : ℝ)) = (rExp t n : ℝ) + 1 := by
  unfold rPar
  push_cast
  rw [← pow_succ', Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  push_cast; ring

end params

/-! ## The pool bounds `M_i` -/

section pools

variable {t : ℝ} {n : ℕ}

/-- `n (10L)^i / P_i ≤ M_i`. -/
theorem ratio_le_MPar (t : ℝ) (n i : ℕ) :
    (n : ℝ) * (10 * (logLen n : ℝ)) ^ i / (PPar t n i : ℝ) ≤ MPar t n i := Nat.le_ceil _

/-- `10 L ≥ 1`. -/
theorem one_le_ten_logLen (hn : 1 ≤ n) : (1 : ℝ) ≤ 10 * logLen n := by
  have : (1 : ℝ) ≤ logLen n := by exact_mod_cast one_le_logLen hn
  linarith

/-- `1 ≤ n (10L)^i / P_i` for `i ≤ h`. -/
theorem one_le_ratio (ht0 : 0 < t) (ht : t ≤ 1 / 2) (hn : 1 ≤ n) {i : ℕ} (hi : i ≤ depth t) :
    1 ≤ (n : ℝ) * (10 * (logLen n : ℝ)) ^ i / (PPar t n i : ℝ) := by
  have hP : (0 : ℝ) < PPar t n i := by exact_mod_cast PPar_pos hn ht0.le i
  have hPn := PPar_le_n ht0 ht hn hi
  have hL : (1 : ℝ) ≤ (10 * logLen n) ^ i := one_le_pow₀ (one_le_ten_logLen hn)
  rw [le_div_iff₀ hP, one_mul]
  have : (0 : ℝ) ≤ n := by positivity
  nlinarith

/-- `M_i ≤ 2 n (10L)^i / P_i` for `i ≤ h` (`⌈x⌉ ≤ 2x` for `x ≥ 1`). -/
theorem MPar_le_two_mul (ht0 : 0 < t) (ht : t ≤ 1 / 2) (hn : 1 ≤ n) {i : ℕ} (hi : i ≤ depth t) :
    (MPar t n i : ℝ) ≤ 2 * ((n : ℝ) * (10 * (logLen n : ℝ)) ^ i / (PPar t n i : ℝ)) :=
  ceil_le_two_mul (one_le_ratio ht0 ht hn hi)

/-- `M_i ≤ 2 (20L)^i n^{1−p_i}` for `1 ≤ i ≤ h` (Proposition 14, "Parameters"). -/
theorem MPar_le (ht0 : 0 < t) (ht : t ≤ 1 / 2) (hn : 1 ≤ n) {i : ℕ} (hi1 : 1 ≤ i)
    (hi : i ≤ depth t) :
    (MPar t n i : ℝ) ≤ 2 * (20 * (logLen n : ℝ)) ^ i * (n : ℝ) ^ (1 - pExp t i) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hP := rpow_le_PPar hn ht0.le hi1
  have hpos : 0 < (n : ℝ) ^ pExp t i / 2 ^ i :=
    div_pos (Real.rpow_pos_of_pos hnpos _) (by positivity)
  have h20 : (20 * (logLen n : ℝ)) ^ i = 2 ^ i * (10 * (logLen n : ℝ)) ^ i := by
    rw [← mul_pow]; ring_nf
  calc (MPar t n i : ℝ) ≤ 2 * ((n : ℝ) * (10 * (logLen n : ℝ)) ^ i / (PPar t n i : ℝ)) :=
        MPar_le_two_mul ht0 ht hn hi
    _ ≤ 2 * ((n : ℝ) * (10 * (logLen n : ℝ)) ^ i / ((n : ℝ) ^ pExp t i / 2 ^ i)) := by
        gcongr
    _ = 2 * (20 * (logLen n : ℝ)) ^ i * (n : ℝ) ^ (1 - pExp t i) := by
        rw [Real.rpow_sub hnpos, Real.rpow_one, h20]
        field_simp

/-- The pool bounds decrease: `M_{i+1} ≤ M_i` (Proposition 14: "the decreasing integer bounds
`M_i`"), since `s_{i+1} ≥ 10L`. -/
theorem MPar_succ_le (ht0 : 0 < t) (ht : t ≤ 1 / 2) (hn : 1 ≤ n) (hab : Absorb t n) (i : ℕ) :
    MPar t n (i + 1) ≤ MPar t n i := by
  unfold MPar
  apply Nat.ceil_mono
  rw [PPar_succ]
  push_cast
  have hP : (0 : ℝ) < PPar t n i := by exact_mod_cast PPar_pos hn ht0.le i
  have hs : (10 * logLen n : ℝ) ≤ sPar t n (i + 1) := by
    exact_mod_cast ten_logLen_le_sPar ht0 ht hn hab (i + 1)
  have hL : (0 : ℝ) < 10 * logLen n := by linarith [one_le_ten_logLen hn]
  have hs1 : (0 : ℝ) < sPar t n (i + 1) := by exact_mod_cast one_le_sPar hn ht0.le (i + 1)
  rw [div_le_div_iff₀ (mul_pos hP hs1) hP, pow_succ]
  have : 0 ≤ (n : ℝ) * (10 * (logLen n : ℝ)) ^ i * PPar t n i := by positivity
  nlinarith

/-- `M_j ≤ M_i` for `i ≤ j`. -/
theorem MPar_anti (ht0 : 0 < t) (ht : t ≤ 1 / 2) (hn : 1 ≤ n) (hab : Absorb t n) {i j : ℕ}
    (hij : i ≤ j) : MPar t n j ≤ MPar t n i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (MPar_succ_le ht0 ht hn hab j).trans ih

/-- `n^{1−p_i} ≤ M_i` for `i ≥ 1`. -/
theorem rpow_le_MPar (ht0 : 0 ≤ t) (hn : 1 ≤ n) {i : ℕ} (hi1 : 1 ≤ i) :
    (n : ℝ) ^ (1 - pExp t i) ≤ MPar t n i := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hP := PPar_le_rpow hn ht0 hi1
  have hPpos : (0 : ℝ) < PPar t n i := by exact_mod_cast PPar_pos hn ht0 i
  have hL : (1 : ℝ) ≤ (10 * logLen n) ^ i := one_le_pow₀ (one_le_ten_logLen hn)
  calc (n : ℝ) ^ (1 - pExp t i) = n / (n : ℝ) ^ pExp t i := by
        rw [Real.rpow_sub hnpos, Real.rpow_one]
    _ ≤ n / (PPar t n i : ℝ) := div_le_div_of_nonneg_left (by positivity) hPpos hP
    _ ≤ (n : ℝ) * (10 * (logLen n : ℝ)) ^ i / (PPar t n i : ℝ) := by
        gcongr; exact le_mul_of_one_le_right (by positivity) hL
    _ ≤ MPar t n i := ratio_le_MPar t n i

/-- `n^t ≤ M_i` for `1 ≤ i ≤ h` (Proposition 14: "`M_j ≥ n^t`"). -/
theorem rpow_t_le_MPar (ht0 : 0 < t) (ht : t ≤ 1 / 2) (hn : 1 ≤ n) {i : ℕ} (hi1 : 1 ≤ i)
    (hi : i ≤ depth t) : (n : ℝ) ^ t ≤ MPar t n i :=
  (rpow_mono_exp hn (by have := pExp_le_of_le_depth ht0 ht hi; linarith)).trans
    (rpow_le_MPar ht0.le hn hi1)

/-- `n^{3t/2} ≤ M_i` for `1 ≤ i < h`. -/
theorem rpow_le_MPar_of_lt (ht0 : 0 < t) (ht : t ≤ 1 / 2) (hn : 1 ≤ n) {i : ℕ} (hi1 : 1 ≤ i)
    (hi : i < depth t) : (n : ℝ) ^ (3 * t / 2) ≤ MPar t n i :=
  (rpow_mono_exp hn (by have := pExp_le_of_lt_depth ht0 ht hi; linarith)).trans
    (rpow_le_MPar ht0.le hn hi1)

/-- `M_i ≥ 2` for `1 ≤ i ≤ h` under `eq:absorb`, so a pool padded to `M_i` vertices is
a valid input size for Definition 6. -/
theorem two_le_MPar (ht0 : 0 < t) (ht : t ≤ 1 / 2) (hn : 1 ≤ n) (hab : Absorb t n) {i : ℕ}
    (hi1 : 1 ≤ i) (hi : i ≤ depth t) : 2 ≤ MPar t n i := by
  have h1 := rpow_t_le_MPar ht0 ht hn hi1 hi
  have h2 := thousand_le_rpow ht0 ht hn hab (e := t) (by linarith)
  have : (2 : ℝ) ≤ MPar t n i := by linarith
  exact_mod_cast this

/-- The pool bound `|C_i| ≤ n(5L)^i/P_i` of `eq:pools` fits in `M_i`. -/
theorem pool_le_MPar (hn : 1 ≤ n) (i : ℕ) :
    (n : ℝ) * (5 * (logLen n : ℝ)) ^ i / (PPar t n i : ℝ) ≤ MPar t n i := by
  refine le_trans ?_ (ratio_le_MPar t n i)
  have hL : (0 : ℝ) ≤ logLen n := by positivity
  gcongr
  linarith

/-- The set bound `|Z_v^i| ≤ 5^i n/P_i` of `eq:pools` fits in `M_i`. -/
theorem set_le_MPar (hn : 1 ≤ n) (i : ℕ) :
    5 ^ i * (n : ℝ) / (PPar t n i : ℝ) ≤ MPar t n i := by
  refine le_trans ?_ (ratio_le_MPar t n i)
  have hL : (1 : ℝ) ≤ logLen n := by exact_mod_cast one_le_logLen hn
  rw [mul_comm (5 ^ i : ℝ)]
  gcongr
  linarith

end pools

/-! ## The loads `ℓ_i` -/

/-- The load bounds `ℓ_i` of `eq:load` (Lemma 10) for the parameters of Proposition 14:
`ℓ_i = 2^i P_i s_{i+1}` for `i < h` and `ℓ_h = 4·2^h max{P_h, 5^h n / r}`. -/
def loadPar (t : ℝ) (n i : ℕ) : ℝ :=
  if i < depth t then 2 ^ i * (PPar t n i : ℝ) * sPar t n (i + 1)
  else 4 * 2 ^ depth t * max (PPar t n (depth t) : ℝ) (5 ^ depth t * (n : ℝ) / rPar t n)

section loads

variable {t : ℝ} {n : ℕ}

/-- `ℓ_i = 2^i P_i s_{i+1}` for `i < h`. -/
theorem loadPar_of_lt {i : ℕ} (hi : i < depth t) :
    loadPar t n i = 2 ^ i * (PPar t n i : ℝ) * sPar t n (i + 1) := ite_eq_left hi

/-- `ℓ_h = 4·2^h max{P_h, 5^h n/r}`. -/
theorem loadPar_depth :
    loadPar t n (depth t) =
      4 * 2 ^ depth t * max (PPar t n (depth t) : ℝ) (5 ^ depth t * (n : ℝ) / rPar t n) :=
  ite_eq_right (lt_irrefl _)

/-- For `i < h`, `ℓ_i = 2^i P_i s_{i+1} = 2^i P_{i+1} ≤ 2^h P_h`. -/
theorem early_load_le_PPar (hn : 1 ≤ n) (ht0 : 0 ≤ t) {i : ℕ} (hi : i < depth t) :
    2 ^ i * (PPar t n i : ℝ) * sPar t n (i + 1) ≤ 2 ^ depth t * (PPar t n (depth t) : ℝ) := by
  have e : (PPar t n i : ℝ) * sPar t n (i + 1) = PPar t n (i + 1) := by
    rw [PPar_succ]; push_cast; ring
  have h1 : (PPar t n (i + 1) : ℝ) ≤ PPar t n (depth t) := by exact_mod_cast PPar_mono hn ht0 hi
  have h2 : (2 : ℝ) ^ i ≤ 2 ^ depth t := pow_le_pow_right₀ (by norm_num) hi.le
  rw [mul_assoc, e]
  exact mul_le_mul h2 h1 (by positivity) (by positivity)

/-- `ℓ_i ≤ 2^h P_h ≤ 2^h A` for `i < h` (Proposition 14, "Parameters"). -/
theorem early_load_le_A (ht0 : 0 < t) (ht : t ≤ 1 / 2) (hn : 1 ≤ n) {i : ℕ} (hi : i < depth t) :
    2 ^ i * (PPar t n i : ℝ) * sPar t n (i + 1) ≤ 2 ^ depth t * (n : ℝ) ^ (1 - t) :=
  (early_load_le_PPar hn ht0.le hi).trans
    (mul_le_mul_of_nonneg_left (PPar_le_A ht0 ht hn le_rfl) (by positivity))

/-- `ℓ_h ≤ 4·10^h A` (Proposition 14, "Parameters"). -/
theorem last_load_le (ht0 : 0 < t) (ht : t ≤ 1 / 2) (hn : 1 ≤ n) :
    4 * 2 ^ depth t * max (PPar t n (depth t) : ℝ) (5 ^ depth t * (n : ℝ) / rPar t n) ≤
      4 * 10 ^ depth t * (n : ℝ) ^ (1 - t) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hA := PPar_le_A ht0 ht hn (le_refl (depth t))
  have hr := rpow_le_rPar (t := t) hn
  have h5 : (1 : ℝ) ≤ 5 ^ depth t := one_le_pow₀ (by norm_num)
  have hA0 : 0 ≤ (n : ℝ) ^ (1 - t) := by positivity
  have hnr : (n : ℝ) / rPar t n ≤ (n : ℝ) ^ (1 - t) := by
    rw [Real.rpow_sub hnpos, Real.rpow_one]
    exact div_le_div_of_nonneg_left hnpos.le (by positivity) hr
  have hmax : max (PPar t n (depth t) : ℝ) (5 ^ depth t * (n : ℝ) / rPar t n) ≤
      5 ^ depth t * (n : ℝ) ^ (1 - t) := by
    apply max_le
    · nlinarith
    · rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hnr (by positivity)
  have e : (10 : ℝ) ^ depth t = 2 ^ depth t * 5 ^ depth t := by rw [← mul_pow]; norm_num
  calc 4 * 2 ^ depth t * max (PPar t n (depth t) : ℝ) (5 ^ depth t * (n : ℝ) / rPar t n)
      ≤ 4 * 2 ^ depth t * (5 ^ depth t * (n : ℝ) ^ (1 - t)) := by gcongr
    _ = 4 * 10 ^ depth t * (n : ℝ) ^ (1 - t) := by rw [e]; ring

/-- `ℓ_i ≤ 2^h A` for `i < h`. -/
theorem loadPar_le_of_lt (ht0 : 0 < t) (ht : t ≤ 1 / 2) (hn : 1 ≤ n) {i : ℕ}
    (hi : i < depth t) : loadPar t n i ≤ 2 ^ depth t * (n : ℝ) ^ (1 - t) := by
  rw [loadPar_of_lt hi]; exact early_load_le_A ht0 ht hn hi

/-- Every load is at most `4·10^h A`. -/
theorem loadPar_le (ht0 : 0 < t) (ht : t ≤ 1 / 2) (hn : 1 ≤ n) {i : ℕ} (hi : i ≤ depth t) :
    loadPar t n i ≤ 4 * 10 ^ depth t * (n : ℝ) ^ (1 - t) := by
  rcases hi.lt_or_eq with hlt | heq
  · refine (loadPar_le_of_lt ht0 ht hn hlt).trans ?_
    have h1 : (2 : ℝ) ^ depth t ≤ 10 ^ depth t := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hA : (0 : ℝ) ≤ (n : ℝ) ^ (1 - t) := by positivity
    have h10 : (0 : ℝ) ≤ 10 ^ depth t := by positivity
    calc (2 : ℝ) ^ depth t * (n : ℝ) ^ (1 - t) ≤ 10 ^ depth t * (n : ℝ) ^ (1 - t) :=
          mul_le_mul_of_nonneg_right h1 hA
      _ ≤ 4 * 10 ^ depth t * (n : ℝ) ^ (1 - t) := by nlinarith
  · rw [heq, loadPar_depth]; exact last_load_le ht0 ht hn

/-- `ℓ_i ≥ 1`. -/
theorem one_le_loadPar (hn : 1 ≤ n) (ht0 : 0 ≤ t) (i : ℕ) : 1 ≤ loadPar t n i := by
  unfold loadPar
  have hP : (1 : ℝ) ≤ PPar t n i := by exact_mod_cast PPar_pos hn ht0 i
  have hPh : (1 : ℝ) ≤ PPar t n (depth t) := by exact_mod_cast PPar_pos hn ht0 _
  have hs : (1 : ℝ) ≤ sPar t n (i + 1) := by exact_mod_cast one_le_sPar hn ht0 _
  have h2 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have h2h : (1 : ℝ) ≤ 2 ^ depth t := one_le_pow₀ (by norm_num)
  split_ifs
  · have : (1 : ℝ) ≤ 2 ^ i * (PPar t n i : ℝ) := by nlinarith
    nlinarith
  · have hm : (1 : ℝ) ≤ max (PPar t n (depth t) : ℝ) (5 ^ depth t * (n : ℝ) / rPar t n) :=
      hPh.trans (le_max_left _ _)
    nlinarith

/-- For `i ≤ j < h`, `ℓ_i ≤ ℓ_j` (Proposition 14: "both load bounds are at most
`2^j P_j s_{j+1}`"). -/
theorem loadPar_mono (hn : 1 ≤ n) (ht0 : 0 ≤ t) {i j : ℕ} (hij : i ≤ j) (hj : j < depth t) :
    loadPar t n i ≤ loadPar t n j := by
  rw [loadPar_of_lt (lt_of_le_of_lt hij hj), loadPar_of_lt hj]
  have e : ∀ k, (PPar t n k : ℝ) * sPar t n (k + 1) = PPar t n (k + 1) := by
    intro k; rw [PPar_succ]; push_cast; ring
  rw [mul_assoc, e, mul_assoc, e]
  have h1 : (PPar t n (i + 1) : ℝ) ≤ PPar t n (j + 1) := by
    exact_mod_cast PPar_mono hn ht0 (by omega)
  have h2 : (2 : ℝ) ^ i ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hij
  exact mul_le_mul h2 h1 (by positivity) (by positivity)

end loads

/-! ## The middle graphs and the factors `B_ij` -/

section middle

variable {t : ℝ} {n : ℕ}

/-- **Graphs involving the last type** (Proposition 14): `M₁ M_h X ≤ q` for every
`0 ≤ X ≤ (10L)²`, in particular for `X = log₂²(2r) = (⌈log₂ n^t⌉ + 1)² ≤ L²`
(`rExp_add_one_le`). The paper's chain is
`M₁ M_h log₂²(2r) ≤ (1000L)^{h+4} n^{2−σ−p_h} ≤ q`, by `eq:slack` and `eq:absorb`. -/
theorem last_type_cost_le (ht0 : 0 < t) (ht : t ≤ 1 / 2) (hn : 1 ≤ n) (hab : Absorb t n)
    {X : ℝ} (hX0 : 0 ≤ X) (hX : X ≤ (10 * (logLen n : ℝ)) ^ 2) :
    (MPar t n 1 : ℝ) * MPar t n (depth t) * X ≤ (n : ℝ) ^ (1 + t) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hL1 : (1 : ℝ) ≤ logLen n := by exact_mod_cast one_le_logLen hn
  have hh1 := one_le_depth t
  have hM1 := MPar_le ht0 ht hn le_rfl hh1
  rw [pExp_one] at hM1
  have hMh := MPar_le ht0 ht hn hh1 le_rfl
  have hhd := depth_le ht0 ht
  have habs : (1000 * (logLen n : ℝ)) ^ (depth t + 4) ≤ (n : ℝ) ^ (t / 8) := by
    apply absorb_pow hn hab
    have h2t : (4 : ℝ) ≤ 2 / t := by rw [le_div_iff₀ ht0]; linarith
    have : (20 : ℝ) / t = 2 / t + 18 / t := by ring
    have h18 : (4 : ℝ) ≤ 18 / t := by rw [le_div_iff₀ ht0]; linarith
    push_cast; linarith
  have hconst : 4 * (20 * (logLen n : ℝ)) ^ (depth t + 1) * (10 * (logLen n : ℝ)) ^ 2 ≤
      (1000 * (logLen n : ℝ)) ^ (depth t + 4) := by
    have h1 : (20 * (logLen n : ℝ)) ^ (depth t + 1) ≤ (1000 * (logLen n : ℝ)) ^ (depth t + 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 : 4 * (10 * (logLen n : ℝ)) ^ 2 ≤ (1000 * (logLen n : ℝ)) ^ 3 := by
      have : (logLen n : ℝ) ^ 2 ≤ (logLen n : ℝ) ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
      nlinarith
    calc 4 * (20 * (logLen n : ℝ)) ^ (depth t + 1) * (10 * (logLen n : ℝ)) ^ 2
        = (20 * (logLen n : ℝ)) ^ (depth t + 1) * (4 * (10 * (logLen n : ℝ)) ^ 2) := by ring
      _ ≤ (1000 * (logLen n : ℝ)) ^ (depth t + 1) * (1000 * (logLen n : ℝ)) ^ 3 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (1000 * (logLen n : ℝ)) ^ (depth t + 4) := by ring
  have hexp : (n : ℝ) ^ (t / 8) * ((n : ℝ) ^ (1 - 3 * t / 4) * (n : ℝ) ^ (1 - pExp t (depth t)))
      ≤ (n : ℝ) ^ (1 + t) := by
    rw [← Real.rpow_add hnpos, ← Real.rpow_add hnpos]
    apply rpow_mono_exp hn
    have := slack_sum ht0
    linarith
  calc (MPar t n 1 : ℝ) * MPar t n (depth t) * X
      ≤ (2 * (20 * (logLen n : ℝ)) ^ 1 * (n : ℝ) ^ (1 - 3 * t / 4)) *
          (2 * (20 * (logLen n : ℝ)) ^ depth t * (n : ℝ) ^ (1 - pExp t (depth t))) *
          (10 * (logLen n : ℝ)) ^ 2 := by
        gcongr
    _ = (4 * (20 * (logLen n : ℝ)) ^ (depth t + 1) * (10 * (logLen n : ℝ)) ^ 2) *
          ((n : ℝ) ^ (1 - 3 * t / 4) * (n : ℝ) ^ (1 - pExp t (depth t))) := by ring
    _ ≤ (1000 * (logLen n : ℝ)) ^ (depth t + 4) *
          ((n : ℝ) ^ (1 - 3 * t / 4) * (n : ℝ) ^ (1 - pExp t (depth t))) := by gcongr
    _ ≤ (n : ℝ) ^ (t / 8) *
          ((n : ℝ) ^ (1 - 3 * t / 4) * (n : ℝ) ^ (1 - pExp t (depth t))) := by gcongr
    _ ≤ (n : ℝ) ^ (1 + t) := hexp

/-- `M₁ M_h log₂²(2r) ≤ q` with `log₂(2r) = ⌈log₂ n^t⌉ + 1` (Proposition 14, "Graphs
involving the last type"). -/
theorem last_type_cost_rExp_le (ht0 : 0 < t) (ht : t ≤ 1 / 2) (hn : 1 ≤ n) (hab : Absorb t n) :
    (MPar t n 1 : ℝ) * MPar t n (depth t) * ((rExp t n : ℝ) + 1) ^ 2 ≤ (n : ℝ) ^ (1 + t) := by
  apply last_type_cost_le ht0 ht hn hab (by positivity)
  have h := rExp_add_one_le (t := t) hn (by linarith)
  have h' : (rExp t n : ℝ) + 1 ≤ logLen n := by exact_mod_cast h
  have hL : (0 : ℝ) ≤ logLen n := by positivity
  have : (0 : ℝ) ≤ (rExp t n : ℝ) + 1 := by positivity
  nlinarith

/-- `M₁ M_h ⌊log₂(2r)⌋² ≤ q`, in the form of the simulation cost `6 ⌊log₂(2r)⌋²` per cut of
Lemma 11 (`lem:middle`, `Nat.log 2 (2 * r)`). -/
theorem last_type_cost_natLog_le (ht0 : 0 < t) (ht : t ≤ 1 / 2) (hn : 1 ≤ n) (hab : Absorb t n) :
    (MPar t n 1 : ℝ) * MPar t n (depth t) * ((Nat.log 2 (2 * rPar t n) : ℕ) : ℝ) ^ 2 ≤
      (n : ℝ) ^ (1 + t) := by
  rw [natLog_two_mul_rPar]
  push_cast
  exact last_type_cost_rExp_le ht0 ht hn hab

/-- `M_i M_h ≤ M₁ M_h` for `i ≥ 1`: every graph `Q_{ih}`, on pools padded to `M_i` and `M_h`
vertices, has at most `M₁ M_h` pairs (Proposition 14: "The largest number of pairs"). -/
theorem MPar_mul_le_one (ht0 : 0 < t) (ht : t ≤ 1 / 2) (hn : 1 ≤ n) (hab : Absorb t n) {i : ℕ}
    (hi1 : 1 ≤ i) : (MPar t n i : ℝ) * MPar t n (depth t) ≤ MPar t n 1 * MPar t n (depth t) := by
  have : (MPar t n i : ℝ) ≤ MPar t n 1 := by exact_mod_cast MPar_anti ht0 ht hn hab hi1
  exact mul_le_mul_of_nonneg_right this (by positivity)

/-- `M_i M_j^{t'} ≤ q` with `t' = 3t/2`, for `1 ≤ i ≤ j` (Proposition 14, "Pairs of point-mass
types", stated there for `i ≤ j < h`: `M_i M_j^{t'} ≤ M_1^{1+t'} ≤ (1000L)² n^{(1−σ)(1+3t/2)} ≤ q`;
the bound needs neither `j < h` nor `t ≤ 1/3`). -/
theorem MPar_mul_rpow_le (ht0 : 0 < t) (ht2 : t ≤ 1 / 2) (hn : 1 ≤ n) (hab : Absorb t n)
    {i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) :
    (MPar t n i : ℝ) * (MPar t n j : ℝ) ^ (3 * t / 2) ≤ (n : ℝ) ^ (1 + t) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hL1 : (1 : ℝ) ≤ logLen n := by exact_mod_cast one_le_logLen hn
  have hh1 := one_le_depth t
  have hM1 : (MPar t n 1 : ℝ) ≤ 40 * logLen n * (n : ℝ) ^ (1 - 3 * t / 4) := by
    have := MPar_le ht0 ht2 hn le_rfl hh1
    rw [pExp_one, pow_one] at this
    linarith
  have hMi : (MPar t n i : ℝ) ≤ MPar t n 1 := by exact_mod_cast MPar_anti ht0 ht2 hn hab hi1
  have hMj : (MPar t n j : ℝ) ≤ MPar t n 1 := by
    exact_mod_cast MPar_anti ht0 ht2 hn hab (hi1.trans hij)
  set B := 40 * (logLen n : ℝ) * (n : ℝ) ^ (1 - 3 * t / 4) with hB
  have hB40 : (1 : ℝ) ≤ 40 * logLen n := by linarith
  have hBpos : 0 < B := by positivity
  have step1 : (MPar t n i : ℝ) * (MPar t n j : ℝ) ^ (3 * t / 2) ≤ B * B ^ (3 * t / 2) :=
    mul_le_mul (hMi.trans hM1) (Real.rpow_le_rpow (by positivity) (hMj.trans hM1) (by positivity))
      (by positivity) hBpos.le
  have step2 : B * B ^ (3 * t / 2) =
      (40 * (logLen n : ℝ)) ^ (1 + 3 * t / 2) * (n : ℝ) ^ ((1 - 3 * t / 4) * (1 + 3 * t / 2)) := by
    rw [show B * B ^ (3 * t / 2) = B ^ (1 + 3 * t / 2) by
      rw [Real.rpow_add hBpos, Real.rpow_one]]
    rw [hB, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hnpos.le]
  have step3 : (40 * (logLen n : ℝ)) ^ (1 + 3 * t / 2) ≤ (1000 * (logLen n : ℝ)) ^ 2 := by
    calc (40 * (logLen n : ℝ)) ^ (1 + 3 * t / 2) ≤ (40 * (logLen n : ℝ)) ^ ((2 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hB40 (by push_cast; linarith)
      _ = (40 * (logLen n : ℝ)) ^ 2 := Real.rpow_natCast _ 2
      _ ≤ (1000 * (logLen n : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) _
  have step4 : (1000 * (logLen n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (t / 8) := by
    apply absorb_pow hn hab
    rw [le_div_iff₀ ht0]; push_cast; linarith
  have step5 : (n : ℝ) ^ (t / 8) * (n : ℝ) ^ ((1 - 3 * t / 4) * (1 + 3 * t / 2)) ≤
      (n : ℝ) ^ (1 + t) := by
    rw [← Real.rpow_add hnpos]
    apply rpow_mono_exp hn
    nlinarith
  calc (MPar t n i : ℝ) * (MPar t n j : ℝ) ^ (3 * t / 2) ≤ B * B ^ (3 * t / 2) := step1
    _ = (40 * (logLen n : ℝ)) ^ (1 + 3 * t / 2) *
          (n : ℝ) ^ ((1 - 3 * t / 4) * (1 + 3 * t / 2)) := step2
    _ ≤ (n : ℝ) ^ (t / 8) * (n : ℝ) ^ ((1 - 3 * t / 4) * (1 + 3 * t / 2)) := by
        gcongr; exact step3.trans step4
    _ ≤ (n : ℝ) ^ (1 + t) := step5

/-- `M_j^{1−t'} ≥ 2` with `t' = 3t/2`, for `1 ≤ j < h` and `t ≤ 1/3` (Proposition 14: "Also
`M_j^{1−t'} ≥ 2`, as `M_j ≥ n^t` and `t' ≤ 1/2`"). -/
theorem two_le_rpow_MPar (ht0 : 0 < t) (ht : t ≤ 1 / 3) (hn : 1 ≤ n) (hab : Absorb t n) {j : ℕ}
    (hj1 : 1 ≤ j) (hj : j < depth t) : 2 ≤ (MPar t n j : ℝ) ^ (1 - 3 * t / 2) := by
  have ht2 : t ≤ 1 / 2 := by linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := rpow_le_MPar_of_lt ht0 ht2 hn hj1 hj
  have h2 : ((n : ℝ) ^ (3 * t / 2)) ^ (1 - 3 * t / 2) ≤ (MPar t n j : ℝ) ^ (1 - 3 * t / 2) :=
    Real.rpow_le_rpow (by positivity) h1 (by linarith)
  rw [← Real.rpow_mul hnpos.le] at h2
  have h3 : (1000 : ℝ) ≤ (n : ℝ) ^ (3 * t / 2 * (1 - 3 * t / 2)) :=
    thousand_le_rpow ht0 ht2 hn hab (by nlinarith)
  linarith

/-- **`B_ij ≤ M_j^{1−t'}`** for `1 ≤ i ≤ j < h`, `t ≤ 1/3`, with `B_ij = max{2, M_iM_j/q}` and
`t' = 3t/2` (Proposition 14: "To use the previous exponent we need `B_ij ≤ M_j^{1−t'}`"). -/
theorem max_two_le_rpow (ht0 : 0 < t) (ht : t ≤ 1 / 3) (hn : 1 ≤ n) (hab : Absorb t n)
    {i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) (hj : j < depth t) :
    max 2 ((MPar t n i : ℝ) * MPar t n j / (n : ℝ) ^ (1 + t)) ≤
      (MPar t n j : ℝ) ^ (1 - 3 * t / 2) := by
  have ht2 : t ≤ 1 / 2 := by linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  apply max_le (two_le_rpow_MPar ht0 ht hn hab (hi1.trans hij) hj)
  have hMj : (2 : ℝ) ≤ MPar t n j := by
    exact_mod_cast two_le_MPar ht0 ht2 hn hab (hi1.trans hij) hj.le
  have hMjpos : (0 : ℝ) < MPar t n j := by linarith
  have key := MPar_mul_rpow_le ht0 ht2 hn hab hi1 hij
  rw [div_le_iff₀ (by positivity)]
  have e : (MPar t n i : ℝ) * MPar t n j =
      ((MPar t n i : ℝ) * (MPar t n j : ℝ) ^ (3 * t / 2)) * (MPar t n j : ℝ) ^ (1 - 3 * t / 2) := by
    rw [mul_assoc, ← Real.rpow_add hMjpos]
    norm_num
  rw [e, mul_comm ((MPar t n j : ℝ) ^ (1 - 3 * t / 2))]
  exact mul_le_mul_of_nonneg_right key (by positivity)

/-- The same bound on a padded bipartite piece of `2M_j` vertices. -/
theorem max_two_le_rpow_two_mul (ht0 : 0 < t) (ht : t ≤ 1 / 3) (hn : 1 ≤ n) (hab : Absorb t n)
    {i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) (hj : j < depth t) :
    max 2 ((MPar t n i : ℝ) * MPar t n j / (n : ℝ) ^ (1 + t)) ≤
      ((2 * MPar t n j : ℕ) : ℝ) ^ (1 - 3 * t / 2) := by
  refine (max_two_le_rpow ht0 ht hn hab hi1 hij hj).trans ?_
  push_cast
  exact Real.rpow_le_rpow (by positivity) (by linarith [(Nat.cast_nonneg (MPar t n j) : (0:ℝ) ≤ _)])
    (by linarith)

/-- `x / max{2, x/q} ≤ q`: a recursive call at target `B_ij` costs
`C K_{t'} M_iM_j/B_ij ≤ C K_{t'} q` (Proposition 14). -/
theorem div_max_two_le {x q : ℝ} (hx : 0 ≤ x) (hq : 0 < q) : x / max 2 (x / q) ≤ q := by
  rcases le_total 2 (x / q) with h | h
  · rw [max_eq_right h]
    have hxq : 0 < x / q := by linarith
    have hx' : 0 < x := by
      rcases hx.lt_or_eq with h' | h'
      · exact h'
      · rw [← h', zero_div] at hxq; exact absurd hxq (lt_irrefl 0)
    have e : x / (x / q) = q := by field_simp
    rw [e]
  · rw [max_eq_left h]
    rw [div_le_iff₀ hq] at h
    linarith

/-- The groups of a padded bipartite piece: if `g` groups of `b` vertices do not over-cover a
side of at most `a` vertices (`g b < a + b`) and `b ≤ a`, then `g (2b)² ≤ 8ab`; so the pieces
cost `C K_{t'} (2M_j)²/B_ij` each and `8 C K_{t'} M_iM_j/B_ij` in all (Proposition 14). -/
theorem groups_sq_le {g a b : ℕ} (hg : g * b < a + b) (hba : b ≤ a) :
    g * (2 * b) ^ 2 ≤ 8 * a * b := by
  have h : g * b ≤ 2 * a := by omega
  calc g * (2 * b) ^ 2 = 4 * b * (g * b) := by ring
    _ ≤ 4 * b * (2 * a) := Nat.mul_le_mul_left _ h
    _ = 8 * a * b := by ring

/-- `⌈c/b⌉ = (c + b − 1)/b` groups of at most `b` elements cover `c` elements without
over-covering: `⌈c/b⌉ · b < c + b`. -/
theorem ceilDiv_mul_lt (c : ℕ) {b : ℕ} (hb : 0 < b) : (c + b - 1) / b * b < c + b := by
  have := Nat.div_mul_le_self (c + b - 1) b
  omega

/-- **`eq:product`**: for `1 ≤ i ≤ j < h`,
`(M_iM_j/q) · (2^j P_j s_{j+1}/A) ≤ 4·2^j(10L)^{i+j} s_{j+1}/P_i ≤ (1000L)^{2h+3} n^{−t/4} ≤ 1`,
with `q = n^{1+t}` and `A = n^{1−t}`. -/
theorem product_le (ht0 : 0 < t) (ht : t ≤ 1 / 2) (hn : 1 ≤ n) (hab : Absorb t n) {i j : ℕ}
    (hi1 : 1 ≤ i) (hij : i ≤ j) (hj : j < depth t) :
    ((MPar t n i : ℝ) * MPar t n j / (n : ℝ) ^ (1 + t)) *
      (2 ^ j * (PPar t n j : ℝ) * sPar t n (j + 1) / (n : ℝ) ^ (1 - t)) ≤ 1 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hL1 : (1 : ℝ) ≤ logLen n := by exact_mod_cast one_le_logLen hn
  set L : ℝ := (logLen n : ℝ) with hLdef
  have hPi : (0 : ℝ) < PPar t n i := by exact_mod_cast PPar_pos hn ht0.le i
  have hPj : (0 : ℝ) < PPar t n j := by exact_mod_cast PPar_pos hn ht0.le j
  have hnt : (0 : ℝ) < (n : ℝ) ^ t := by positivity
  have hq : (n : ℝ) ^ (1 + t) = n * (n : ℝ) ^ t := by rw [Real.rpow_add hnpos, Real.rpow_one]
  have hA : (n : ℝ) ^ (1 - t) = n / (n : ℝ) ^ t := by rw [Real.rpow_sub hnpos, Real.rpow_one]
  have hMi := MPar_le_two_mul ht0 ht hn (hij.trans hj.le)
  have hMj := MPar_le_two_mul ht0 ht hn hj.le
  -- step 1: replace `M_i, M_j` by their upper bounds and simplify
  have step1 : ((MPar t n i : ℝ) * MPar t n j / (n : ℝ) ^ (1 + t)) *
      (2 ^ j * (PPar t n j : ℝ) * sPar t n (j + 1) / (n : ℝ) ^ (1 - t)) ≤
      4 * 2 ^ j * (10 * L) ^ (i + j) * (sPar t n (j + 1) / (PPar t n i : ℝ)) := by
    calc ((MPar t n i : ℝ) * MPar t n j / (n : ℝ) ^ (1 + t)) *
          (2 ^ j * (PPar t n j : ℝ) * sPar t n (j + 1) / (n : ℝ) ^ (1 - t))
        ≤ ((2 * ((n : ℝ) * (10 * L) ^ i / (PPar t n i : ℝ))) *
            (2 * ((n : ℝ) * (10 * L) ^ j / (PPar t n j : ℝ))) / (n : ℝ) ^ (1 + t)) *
          (2 ^ j * (PPar t n j : ℝ) * sPar t n (j + 1) / (n : ℝ) ^ (1 - t)) := by
          gcongr
      _ = 4 * 2 ^ j * (10 * L) ^ (i + j) * (sPar t n (j + 1) / (PPar t n i : ℝ)) := by
          rw [hq, hA, pow_add]
          field_simp
          ring
  -- step 2: `s_{j+1}/P_i ≤ 2 n^{t/2}/n^{3t/4} = 2 n^{−t/4}`
  have hs : (sPar t n (j + 1) : ℝ) ≤ (n : ℝ) ^ (t / 2) := sPar_le_rho (by omega)
  have hP1 : (n : ℝ) ^ (3 * t / 4) / 2 ≤ PPar t n i := by
    have := half_le_sPar_one hn ht0.le
    have h2 : (sPar t n 1 : ℝ) ≤ PPar t n i := by exact_mod_cast sPar_one_le_PPar hn ht0.le hi1
    linarith
  have step2 : (sPar t n (j + 1) : ℝ) / (PPar t n i : ℝ) ≤ 2 * (n : ℝ) ^ (-(t / 4)) := by
    have e : (n : ℝ) ^ (t / 2) = (n : ℝ) ^ (-(t / 4)) * (n : ℝ) ^ (3 * t / 4) := by
      rw [← Real.rpow_add hnpos]; ring_nf
    rw [div_le_iff₀ hPi]
    calc (sPar t n (j + 1) : ℝ) ≤ (n : ℝ) ^ (t / 2) := hs
      _ = 2 * (n : ℝ) ^ (-(t / 4)) * ((n : ℝ) ^ (3 * t / 4) / 2) := by rw [e]; ring
      _ ≤ 2 * (n : ℝ) ^ (-(t / 4)) * PPar t n i := by gcongr
  -- step 3: the constant
  have hh := depth_le ht0 ht
  have h10 : (1 : ℝ) ≤ 10 * L := by linarith
  have step3 : 8 * 2 ^ j * (10 * L) ^ (i + j) ≤ (1000 * L) ^ (2 * depth t + 3) := by
    have hij2 : i + j ≤ 2 * depth t := by omega
    have e1 : (1000 * L) ^ (2 * depth t + 3) =
        100 ^ (2 * depth t + 3) * (10 * L) ^ (2 * depth t + 3) := by
      rw [← mul_pow]; ring_nf
    have h1 : (10 * L) ^ (i + j) ≤ (10 * L) ^ (2 * depth t + 3) :=
      pow_le_pow_right₀ h10 (by omega)
    have h2 : (8 : ℝ) * 2 ^ j ≤ 100 ^ (2 * depth t + 3) := by
      have h2j : (2 : ℝ) ^ j ≤ 2 ^ (2 * depth t) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h22 : (2 : ℝ) ^ (2 * depth t) ≤ 100 ^ (2 * depth t) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have h100 : (0 : ℝ) ≤ 100 ^ (2 * depth t) := by positivity
      calc (8 : ℝ) * 2 ^ j ≤ 8 * 100 ^ (2 * depth t) := by linarith
        _ ≤ 100 ^ 3 * 100 ^ (2 * depth t) := by linarith
        _ = 100 ^ (2 * depth t + 3) := by ring
    rw [e1]
    exact mul_le_mul h2 h1 (by positivity) (by positivity)
  have step4 : (1000 * L) ^ (2 * depth t + 3) ≤ (n : ℝ) ^ (t / 8) := by
    apply absorb_pow hn hab
    have h1 : (3 : ℝ) ≤ 12 / t := by rw [le_div_iff₀ ht0]; linarith
    have : (20 : ℝ) / t = 2 * (2 / t) + 4 / t + 12 / t := by ring
    have h4 : (0 : ℝ) ≤ 4 / t := by positivity
    push_cast; linarith
  have step5 : (n : ℝ) ^ (t / 8) * (n : ℝ) ^ (-(t / 4)) ≤ 1 := by
    rw [← Real.rpow_add hnpos]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)
  calc ((MPar t n i : ℝ) * MPar t n j / (n : ℝ) ^ (1 + t)) *
        (2 ^ j * (PPar t n j : ℝ) * sPar t n (j + 1) / (n : ℝ) ^ (1 - t))
      ≤ 4 * 2 ^ j * (10 * L) ^ (i + j) * (sPar t n (j + 1) / (PPar t n i : ℝ)) := step1
    _ ≤ 4 * 2 ^ j * (10 * L) ^ (i + j) * (2 * (n : ℝ) ^ (-(t / 4))) := by gcongr
    _ = (8 * 2 ^ j * (10 * L) ^ (i + j)) * (n : ℝ) ^ (-(t / 4)) := by ring
    _ ≤ (n : ℝ) ^ (t / 8) * (n : ℝ) ^ (-(t / 4)) := by
        gcongr; exact step3.trans step4
    _ ≤ 1 := step5

/-- For `1 ≤ i ≤ j < h`: `max{2, M_iM_j/q} · 2^j P_j s_{j+1} ≤ 2^{h+1} A` (Proposition 14:
"When `B_ij = 2`, their product with `B_ij` is at most `2^{h+1}A`", and `eq:product` in the other
case). -/
theorem max_two_mul_load_le (ht0 : 0 < t) (ht : t ≤ 1 / 2) (hn : 1 ≤ n) (hab : Absorb t n)
    {i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) (hj : j < depth t) :
    max 2 ((MPar t n i : ℝ) * MPar t n j / (n : ℝ) ^ (1 + t)) *
        (2 ^ j * (PPar t n j : ℝ) * sPar t n (j + 1)) ≤
      2 ^ (depth t + 1) * (n : ℝ) ^ (1 - t) := by
  have hA : (0 : ℝ) < (n : ℝ) ^ (1 - t) := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hl := early_load_le_A ht0 ht hn hj
  have hl0 : (0 : ℝ) ≤ 2 ^ j * (PPar t n j : ℝ) * sPar t n (j + 1) := by positivity
  rcases le_total 2 ((MPar t n i : ℝ) * MPar t n j / (n : ℝ) ^ (1 + t)) with h | h
  · rw [max_eq_right h]
    have hp := product_le ht0 ht hn hab hi1 hij hj
    rw [← mul_div_assoc, div_le_one hA] at hp
    have : (n : ℝ) ^ (1 - t) ≤ 2 ^ (depth t + 1) * (n : ℝ) ^ (1 - t) :=
      le_mul_of_one_le_left hA.le (one_le_pow₀ (by norm_num))
    linarith
  · rw [max_eq_left h]
    rw [pow_succ]
    nlinarith

/-- The factors `B_ij` of Proposition 14 for `i ≤ j`: `B_ij = max{2, M_iM_j/q}` when `j < h`
("Pairs of point-mass types") and `B_ih = 1` ("Graphs involving the last type"). -/
def BPar (t : ℝ) (n i j : ℕ) : ℝ :=
  if j < depth t then max 2 ((MPar t n i : ℝ) * MPar t n j / (n : ℝ) ^ (1 + t)) else 1

/-- `B_ij = max{2, M_iM_j/q}` for `j < h`. -/
theorem BPar_of_lt {i j : ℕ} (hj : j < depth t) :
    BPar t n i j = max 2 ((MPar t n i : ℝ) * MPar t n j / (n : ℝ) ^ (1 + t)) := ite_eq_left hj

/-- `B_ih = 1`. -/
theorem BPar_of_not_lt {i j : ℕ} (hj : ¬ j < depth t) : BPar t n i j = 1 := ite_eq_right hj

/-- `B_ij ≥ 1`, as Lemma 12 (`lem:assembly`) requires. -/
theorem one_le_BPar (i j : ℕ) : 1 ≤ BPar t n i j := by
  unfold BPar
  split_ifs
  · exact le_trans (by norm_num) (le_max_left _ _)
  · exact le_rfl

/-- `B_ij ≥ 2` for `j < h`, a valid target for Definition 6. -/
theorem two_le_BPar {i j : ℕ} (hj : j < depth t) : 2 ≤ BPar t n i j := by
  rw [BPar_of_lt hj]; exact le_max_left _ _

/-- A recursive call at target `B_ij` costs at most `q` times the constant:
`M_i M_j / B_ij ≤ q` for `j < h` (Proposition 14). -/
theorem MPar_mul_div_BPar_le (hn : 1 ≤ n) {i j : ℕ} (hj : j < depth t) :
    (MPar t n i : ℝ) * MPar t n j / BPar t n i j ≤ (n : ℝ) ^ (1 + t) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [BPar_of_lt hj]
  exact div_max_two_le (by positivity) (by positivity)

/-- The constant `a(t) = 1000 (h+1)² 20^h` of Proposition 14. -/
def aFac (t : ℝ) : ℝ := 1000 * ((depth t : ℝ) + 1) ^ 2 * 20 ^ depth t

/-- `a(t) ≥ 1`. -/
theorem one_le_aFac (t : ℝ) : 1 ≤ aFac t := by
  unfold aFac
  have h0 : (0 : ℝ) ≤ depth t := by positivity
  have h1 : (1 : ℝ) ≤ ((depth t : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
  have h2 : (1 : ℝ) ≤ 20 ^ depth t := one_le_pow₀ (by norm_num)
  nlinarith

/-- Exact recovery (factor `1`) is within the factor `a(t) A` of Lemma 7's hypothesis. -/
theorem one_le_aFac_mul {t : ℝ} {n : ℕ} (hn : 1 ≤ n) (ht : t ≤ 1) :
    1 ≤ aFac t * (n : ℝ) ^ (1 - t) := by
  have h1 := one_le_aFac t
  have h2 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - t) := one_le_rpow_nat hn (by linarith)
  nlinarith

/-- One term of `eq:routing`: for `1 ≤ i ≤ j ≤ h`,
`B_ij (9 + 24 max(ℓ_i, ℓ_j)) ≤ 105·10^h A`. -/
theorem term_le (ht0 : 0 < t) (ht : t ≤ 1 / 2) (hn : 1 ≤ n) (hab : Absorb t n) {i j : ℕ}
    (hi1 : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ depth t) :
    BPar t n i j * (9 + 24 * max (loadPar t n i) (loadPar t n j)) ≤
      105 * 10 ^ depth t * (n : ℝ) ^ (1 - t) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hA1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - t) := one_le_rpow_nat hn (by linarith)
  have h10 : (1 : ℝ) ≤ 10 ^ depth t := one_le_pow₀ (by norm_num)
  have h2 : (2 : ℝ) ^ depth t ≤ 10 ^ depth t := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rcases hj.lt_or_eq with hlt | heq
  · rw [BPar_of_lt hlt, max_eq_right (loadPar_mono hn ht0.le hij hlt), loadPar_of_lt hlt]
    have key := max_two_mul_load_le ht0 ht hn hab hi1 hij hlt
    have hl1 : (1 : ℝ) ≤ 2 ^ j * (PPar t n j : ℝ) * sPar t n (j + 1) := by
      have := one_le_loadPar hn ht0.le (t := t) j
      rwa [loadPar_of_lt hlt] at this
    have hB : (0 : ℝ) ≤ max 2 ((MPar t n i : ℝ) * MPar t n j / (n : ℝ) ^ (1 + t)) :=
      le_trans (by norm_num) (le_max_left _ _)
    have hA0 : (0 : ℝ) ≤ (n : ℝ) ^ (1 - t) := by positivity
    rw [pow_succ] at key
    nlinarith
  · have hBj : BPar t n i j = 1 := BPar_of_not_lt (by omega)
    rw [hBj, one_mul]
    have hli := loadPar_le ht0 ht hn (t := t) (hij.trans hj)
    have hlj := loadPar_le ht0 ht hn (t := t) hj
    have hm : max (loadPar t n i) (loadPar t n j) ≤ 4 * 10 ^ depth t * (n : ℝ) ^ (1 - t) :=
      max_le hli hlj
    nlinarith

/-- The number of pairs `1 ≤ i ≤ j ≤ h` in a set `S` of such pairs is at most `h²`. -/
theorem card_pairs_le (S : Finset (ℕ × ℕ)) {h : ℕ}
    (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ h) : S.card ≤ h * h := by
  have hsub : S ⊆ Finset.Icc 1 h ×ˢ Finset.Icc 1 h := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := hS p hp
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega
  calc S.card ≤ (Finset.Icc 1 h ×ˢ Finset.Icc 1 h).card := Finset.card_le_card hsub
    _ = h * h := by simp

/-- The arithmetic behind `a(t)`: `1 + T ≤ a(t) A` when `T ≤ k·105·10^h A`, `k ≤ h²`
and `A ≥ 1`. -/
theorem one_add_le_aFac (t : ℝ) {T A : ℝ} (hA : 1 ≤ A) {k : ℕ} (hk : k ≤ depth t * depth t)
    (hT : T ≤ k * (105 * 10 ^ depth t * A)) : 1 + T ≤ aFac t * A := by
  unfold aFac
  set h := depth t
  have hk' : (k : ℝ) ≤ (h : ℝ) * h := by exact_mod_cast hk
  have h20 : (10 : ℝ) ^ h ≤ 20 ^ h := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h10 : (1 : ℝ) ≤ 10 ^ h := one_le_pow₀ (by norm_num)
  have hh0 : (0 : ℝ) ≤ h := by positivity
  have hA0 : (0 : ℝ) ≤ A := by linarith
  have e1 : (k : ℝ) * (105 * 10 ^ h * A) ≤ (h : ℝ) * h * (105 * 20 ^ h * A) := by
    have : (105 : ℝ) * 10 ^ h * A ≤ 105 * 20 ^ h * A := by nlinarith
    exact mul_le_mul hk' this (by positivity) (by positivity)
  have e2 : (h : ℝ) * h * (105 * 20 ^ h * A) + 1 ≤
      1000 * ((h : ℝ) + 1) ^ 2 * 20 ^ h * A := by
    have h201 : (1 : ℝ) ≤ 20 ^ h := one_le_pow₀ (by norm_num)
    have : (1 : ℝ) ≤ 20 ^ h * A := by nlinarith
    have : (h : ℝ) * h * (20 ^ h * A) ≤ ((h : ℝ) + 1) ^ 2 * (20 ^ h * A) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity); nlinarith
    nlinarith
  linarith

/-- **The final factor** (Proposition 14, "Closing the induction"): for every set `S` of pairs
`1 ≤ i ≤ j ≤ h`, `1 + Σ_{(i,j)∈S} B_ij (9 + 24 max(ℓ_i, ℓ_j)) ≤ a(t) A` with
`a(t) = 1000 (h+1)² 20^h` and `A = n^{1−t}`; this bounds the factor of `eq:routing`. -/
theorem factor_le (ht0 : 0 < t) (ht : t ≤ 1 / 2) (hn : 1 ≤ n) (hab : Absorb t n)
    (S : Finset (ℕ × ℕ)) (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ depth t) :
    1 + ∑ p ∈ S, BPar t n p.1 p.2 * (9 + 24 * max (loadPar t n p.1) (loadPar t n p.2)) ≤
      aFac t * (n : ℝ) ^ (1 - t) := by
  have hA1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - t) := one_le_rpow_nat hn (by linarith)
  apply one_add_le_aFac t hA1 (card_pairs_le S hS)
  have := Finset.sum_le_card_nsmul S _ (105 * 10 ^ depth t * (n : ℝ) ^ (1 - t)) fun p hp => by
    obtain ⟨h1, h2, h3⟩ := hS p hp
    exact term_le ht0 ht hn hab h1 h2 h3
  simpa [nsmul_eq_mul] using this

/-- The final factor with the double sum `Σ_{j=1}^{h} Σ_{i=1}^{j}` over the pairs `i ≤ j`. -/
theorem factor_le_doubleSum (ht0 : 0 < t) (ht : t ≤ 1 / 2) (hn : 1 ≤ n) (hab : Absorb t n) :
    1 + ∑ j ∈ Finset.Icc 1 (depth t), ∑ i ∈ Finset.Icc 1 j,
        BPar t n i j * (9 + 24 * max (loadPar t n i) (loadPar t n j)) ≤
      aFac t * (n : ℝ) ^ (1 - t) := by
  have hA1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - t) := one_le_rpow_nat hn (by linarith)
  apply one_add_le_aFac t hA1 (k := depth t * depth t) le_rfl
  set T := 105 * 10 ^ depth t * (n : ℝ) ^ (1 - t)
  have hT : 0 ≤ T := by positivity
  calc ∑ j ∈ Finset.Icc 1 (depth t), ∑ i ∈ Finset.Icc 1 j,
        BPar t n i j * (9 + 24 * max (loadPar t n i) (loadPar t n j))
      ≤ ∑ j ∈ Finset.Icc 1 (depth t), (depth t : ℝ) * T := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Finset.mem_Icc] at hj
        have := Finset.sum_le_card_nsmul (Finset.Icc 1 j)
          (fun i => BPar t n i j * (9 + 24 * max (loadPar t n i) (loadPar t n j))) T
          fun i hi => by
            rw [Finset.mem_Icc] at hi
            exact term_le ht0 ht hn hab hi.1 hi.2 hj.2
        rw [nsmul_eq_mul, Nat.card_Icc] at this
        refine this.trans ?_
        apply mul_le_mul_of_nonneg_right _ hT
        have : j + 1 - 1 ≤ depth t := by omega
        exact_mod_cast this
    _ = ((depth t * depth t : ℕ) : ℝ) * T := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring_nf

end middle

/-! ## Costs -/

section costs

variable {t : ℝ} {n : ℕ}

/-- `n ≤ q = n^{1+t}`; e.g. the `O(nh²)` degree queries of Section 4.4 cost at most
`C (h+1)² q` (Proposition 14, "All row and degree queries"). -/
theorem n_le_q (hn : 1 ≤ n) (ht0 : 0 ≤ t) : (n : ℝ) ≤ (n : ℝ) ^ (1 + t) := by
  have := rpow_mono_exp hn (show (1 : ℝ) ≤ 1 + t by linarith)
  rwa [Real.rpow_one] at this

/-- `L Σ_{i∈I} s_{f(i)} ≤ |I| n^t`, from `s_i ≤ n^σ` and `n^σ L ≤ n^t` (any indexing `f` of the
rounds, e.g. `f = id` on `[1, h]` or `f i = i + 1` on `range h`). -/
theorem logLen_mul_sum_sPar_le (ht0 : 0 < t) (ht : t ≤ 1 / 2) (hn : 1 ≤ n) (hab : Absorb t n)
    (I : Finset ℕ) (f : ℕ → ℕ) :
    (logLen n : ℝ) * ∑ i ∈ I, (sPar t n (f i) : ℝ) ≤ I.card * (n : ℝ) ^ t := by
  have hsum : ∑ i ∈ I, (sPar t n (f i) : ℝ) ≤ I.card * (n : ℝ) ^ (3 * t / 4) := by
    have := Finset.sum_le_card_nsmul I _ ((n : ℝ) ^ (3 * t / 4)) fun i _ =>
      sPar_le_sigma hn ht0.le (f i)
    simpa [nsmul_eq_mul] using this
  have hL : (0 : ℝ) ≤ logLen n := by positivity
  calc (logLen n : ℝ) * ∑ i ∈ I, (sPar t n (f i) : ℝ)
      ≤ (logLen n : ℝ) * (I.card * (n : ℝ) ^ (3 * t / 4)) := mul_le_mul_of_nonneg_left hsum hL
    _ = I.card * ((n : ℝ) ^ (3 * t / 4) * logLen n) := by ring
    _ ≤ I.card * (n : ℝ) ^ t :=
        mul_le_mul_of_nonneg_left (rpow_sigma_mul_logLen_le ht0 ht hn hab) (by positivity)

/-- **Row queries** (Proposition 14: "All row and degree queries cost at most `C(h+1)²q`, since
`n^σ L ≤ n^t` and `r ≤ 2n^t`"): the cost `n (L Σ_i s_i + r + L)` of Lemma 10 over the rounds
`I` (at most `h` of them, indexed by any `f`) is at most `(h+3) q`. -/
theorem row_cost_le (ht0 : 0 < t) (ht : t ≤ 1 / 2) (hn : 1 ≤ n) (hab : Absorb t n)
    (I : Finset ℕ) (f : ℕ → ℕ) (hI : I.card ≤ depth t) :
    (n : ℝ) * ((logLen n : ℝ) * ∑ i ∈ I, (sPar t n (f i) : ℝ) + rPar t n + logLen n) ≤
      ((depth t : ℝ) + 3) * (n : ℝ) ^ (1 + t) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := logLen_mul_sum_sPar_le ht0 ht hn hab I f
  have hI' : (I.card : ℝ) ≤ depth t := by exact_mod_cast hI
  have hr := rPar_le hn ht0.le
  have hL := logLen_le_rpow ht0 ht hn hab (e := t) (by linarith)
  have hnt : (0 : ℝ) ≤ (n : ℝ) ^ t := by positivity
  have hinner : (logLen n : ℝ) * ∑ i ∈ I, (sPar t n (f i) : ℝ) + rPar t n + logLen n ≤
      ((depth t : ℝ) + 3) * (n : ℝ) ^ t := by nlinarith
  calc (n : ℝ) * ((logLen n : ℝ) * ∑ i ∈ I, (sPar t n (f i) : ℝ) + rPar t n + logLen n)
      ≤ (n : ℝ) * (((depth t : ℝ) + 3) * (n : ℝ) ^ t) := mul_le_mul_of_nonneg_left hinner hnpos.le
    _ = ((depth t : ℝ) + 3) * (n : ℝ) ^ (1 + t) := by
        rw [Real.rpow_add hnpos, Real.rpow_one]; ring

/-- `h + 3 ≤ 3 (h+1)²`, to collect the cost terms as `C (h+1)² q`. -/
theorem depth_add_three_le (t : ℝ) : (depth t : ℝ) + 3 ≤ 3 * ((depth t : ℝ) + 1) ^ 2 := by
  have : (0 : ℝ) ≤ depth t := by positivity
  nlinarith

end costs

/-! ## Closing the induction -/

/-- `D (h+1)^4 20^h ≤ exp((D + 14)/t)` for `D ≥ 0`: with `D = C · 1000 · C'`, the constant
`C a(t) b(t)` of Lemma 7, where `a(t) = 1000(h+1)²20^h` and `b(t) = C'(h+1)²(1 + N_t + K_{t'})`,
is at most `exp(C₁/t)(1 + N_t + K_{t'})` with `C₁ = D + 14` (Proposition 14). -/
theorem poly_le_exp {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2) {D : ℝ} (hD : 0 ≤ D) :
    D * ((depth t : ℝ) + 1) ^ 4 * 20 ^ depth t ≤ Real.exp ((D + 14) / t) := by
  set h := depth t
  have hh := depth_le ht0 ht
  have hh0 : (0 : ℝ) ≤ h := by positivity
  have h1 : (h : ℝ) + 1 ≤ Real.exp h := by linarith [Real.add_one_le_exp (h : ℝ)]
  have h1' : ((h : ℝ) + 1) ^ 4 ≤ Real.exp (4 * h) := by
    calc ((h : ℝ) + 1) ^ 4 ≤ Real.exp h ^ 4 := pow_le_pow_left₀ (by positivity) h1 _
      _ = Real.exp (4 * h) := by rw [← Real.exp_nat_mul]; norm_num
  have h20 : (20 : ℝ) ≤ Real.exp 3 := by
    have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    have := Real.exp_one_gt_d9
    nlinarith [sq_nonneg (Real.exp 1)]
  have h20' : (20 : ℝ) ^ h ≤ Real.exp (3 * h) := by
    calc (20 : ℝ) ^ h ≤ Real.exp 3 ^ h := pow_le_pow_left₀ (by norm_num) h20 _
      _ = Real.exp (3 * h) := by rw [← Real.exp_nat_mul]; ring_nf
  have hDt : D ≤ Real.exp (D / t) := by
    have : D ≤ D / t := by
      rw [le_div_iff₀ ht0]; nlinarith
    linarith [Real.add_one_le_exp (D / t)]
  calc D * ((h : ℝ) + 1) ^ 4 * 20 ^ h ≤ Real.exp (D / t) * Real.exp (4 * h) * Real.exp (3 * h) := by
        gcongr
    _ = Real.exp (D / t + 7 * h) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp ((D + 14) / t) := by
        apply Real.exp_le_exp.mpr
        have : (D + 14) / t = D / t + 14 / t := by ring
        have h7 : 7 * (h : ℝ) ≤ 14 / t := by
          have : 7 * (2 / t) = 14 / t := by ring
          linarith
        linarith

/-- The constant of Lemma 7 (`lem:block`) in the form used by Proposition 14: with
`a(t) = 1000(h+1)²20^h` and `b(t) = C'(h+1)² X`, `X = 1 + N_t + K_{t'}`, the constant
`C a(t) b(t)` is at most `exp(C₁/t) X` with `C₁ = 1000 C C' + 14`. -/
theorem blocks_const_le {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2) {C C' X : ℝ} (hC : 0 ≤ C)
    (hC' : 0 ≤ C') (hX : 0 ≤ X) :
    C * aFac t * (C' * ((depth t : ℝ) + 1) ^ 2 * X) ≤
      Real.exp ((1000 * C * C' + 14) / t) * X := by
  have h := poly_le_exp ht0 ht (D := 1000 * C * C') (by positivity)
  have e : C * aFac t * (C' * ((depth t : ℝ) + 1) ^ 2 * X) =
      1000 * C * C' * ((depth t : ℝ) + 1) ^ 4 * 20 ^ depth t * X := by
    unfold aFac; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right h hX

/-- The constant `C = 3 (C₁ + 10⁴)` of Proposition 14, for the recursion constant `C₁ ≥ 0`. -/
def gridC (C₁ : ℝ) : ℝ := 3 * (C₁ + 10 ^ 4)

/-- **The induction step** (Proposition 14, "Closing the induction"): if
`K' ≤ exp(C f(3t/2))` then `exp(C₁/t)(1 + N_t + K') ≤ exp(C f(t))` with `C = 3(C₁ + 10⁴)`, using
`f(3t/2) ≤ (4/9) f(t)`. -/
theorem K_step {C₁ t K' : ℝ} (hC₁ : 0 ≤ C₁) (ht0 : 0 < t) (ht : t ≤ 1 / 2)
    (hK' : K' ≤ Real.exp (gridC C₁ * gridF (3 * t / 2))) :
    Real.exp (C₁ / t) * (1 + Nthr t + K') ≤ Real.exp (gridC C₁ * gridF t) := by
  set F := gridF t with hFdef
  have hF4 : 4 ≤ F := four_le_gridF ht0 ht
  have hFt : 1 / t ≤ F := inv_le_gridF ht0 ht
  have hG : 0 ≤ gridC C₁ := by unfold gridC; positivity
  set M := 4 / 9 * gridC C₁ with hM
  have hM4 : 10 ^ 4 ≤ M := by rw [hM]; unfold gridC; nlinarith
  have hK'' : K' ≤ Real.exp (M * F) := by
    refine hK'.trans (Real.exp_le_exp.mpr ?_)
    have := gridF_three_halves_le ht0
    calc gridC C₁ * gridF (3 * t / 2) ≤ gridC C₁ * (4 / 9 * F) :=
          mul_le_mul_of_nonneg_left this hG
      _ = M * F := by rw [hM]; ring
  have hN : (Nthr t : ℝ) ≤ Real.exp (M * F) + 1 := by
    refine (Nthr_le t).trans ?_
    have : Real.exp (10 ^ 4 * F) ≤ Real.exp (M * F) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hM4 (by linarith))
    linarith
  have h1 : (1 : ℝ) ≤ Real.exp (M * F) := Real.one_le_exp (by positivity)
  have h4 : (4 : ℝ) ≤ Real.exp F := by linarith [Real.add_one_le_exp F]
  have hsum : 1 + (Nthr t : ℝ) + K' ≤ Real.exp F * Real.exp (M * F) := by nlinarith
  have hC : Real.exp (C₁ / t) ≤ Real.exp (C₁ * F) := by
    apply Real.exp_le_exp.mpr
    have : C₁ / t = C₁ * (1 / t) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hFt hC₁
  have hsum0 : 0 ≤ 1 + (Nthr t : ℝ) + K' ∨ 1 + (Nthr t : ℝ) + K' < 0 := le_or_gt _ _
  calc Real.exp (C₁ / t) * (1 + Nthr t + K')
      ≤ Real.exp (C₁ * F) * (Real.exp F * Real.exp (M * F)) := by
        rcases hsum0 with h0 | h0
        · exact mul_le_mul hC hsum h0 (by positivity)
        · have : Real.exp (C₁ / t) * (1 + Nthr t + K') ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
          exact this.trans (by positivity)
    _ = Real.exp ((C₁ + 1 + M) * F) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (gridC C₁ * F) := by
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        rw [hM]; unfold gridC; nlinarith

/-- **The base case** (Proposition 14: "The base case follows from the same inequality with the
last summand omitted"). -/
theorem K_base {C₁ t : ℝ} (hC₁ : 0 ≤ C₁) (ht0 : 0 < t) (ht : t ≤ 1 / 2) :
    Real.exp (C₁ / t) * (1 + Nthr t) ≤ Real.exp (gridC C₁ * gridF t) := by
  simpa using K_step hC₁ ht0 ht (K' := 0) (Real.exp_pos _).le

/-- **`K_t ≤ exp(C f(t))` by induction over the grid index** (Proposition 14): if
`K_{t_0} ≤ exp(C₁/t_0)(1 + N_{t_0})` and `K_{t_{k+1}} ≤ exp(C₁/t_{k+1})(1 + N_{t_{k+1}} + K_{t_k})`,
then `K_{t_k} ≤ exp(C f(t_k))` for all `k`, with the absolute constant `C = 3(C₁ + 10⁴)`. -/
theorem K_bound {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (K : ℕ → ℝ)
    (h0 : K 0 ≤ Real.exp (C₁ / gridPt 0) * (1 + Nthr (gridPt 0)))
    (hs : ∀ k, K (k + 1) ≤
      Real.exp (C₁ / gridPt (k + 1)) * (1 + Nthr (gridPt (k + 1)) + K k)) :
    ∀ k, K k ≤ Real.exp (gridC C₁ * gridF (gridPt k)) := by
  intro k
  induction k with
  | zero => exact h0.trans (K_base hC₁ (gridPt_pos 0) (gridPt_le_half 0))
  | succ k ih =>
    refine (hs k).trans (K_step hC₁ (gridPt_pos _) (gridPt_le_half _) ?_)
    rw [three_halves_gridPt_succ]
    exact ih

/-! ## Choosing the exponent (proof of Theorem 1) -/

/-- `g = ln(n/α)/ln n` (proof of Theorem 1). -/
def gExp (n : ℕ) (α : ℝ) : ℝ := Real.log (n / α) / Real.log n

/-- `τ = (log₂ L / L)^{1/3}` (proof of Theorem 1). -/
def tauExp (n : ℕ) : ℝ := (Real.logb 2 (logLen n) / logLen n) ^ (1 / 3 : ℝ)

/-- `u = min{1/2, max{g, τ}}` (proof of Theorem 1). -/
def uExp (n : ℕ) (α : ℝ) : ℝ := min (1 / 2) (max (gExp n α) (tauExp n))

open Classical in
/-- The index of the largest grid point at most `u` (for `u > 0`), i.e. the least `k` with
`t_k ≤ u`; it is `0` when no grid point is at most `u` (only for `u ≤ 0`). -/
def gridIdx (u : ℝ) : ℕ := if h : ∃ k, gridPt k ≤ u then Nat.find h else 0

/-- The grid index chosen in the proof of Theorem 1. It depends only on `n` and `α`. -/
def chosenIdx (n : ℕ) (α : ℝ) : ℕ := gridIdx (uExp n α)

/-- The exponent chosen in the proof of Theorem 1: the largest `t ∈ grid` with `t ≤ u`. -/
def chosenT (n : ℕ) (α : ℝ) : ℝ := gridPt (chosenIdx n α)

/-- The exponent `(L² log₂ L)^{1/3}` of Theorem 1(ii), `L = logLen n`. -/
def logExp (n : ℕ) : ℝ := ((logLen n : ℝ) ^ 2 * Real.logb 2 (logLen n)) ^ (1 / 3 : ℝ)

/-- The grid point of index `gridIdx u` is at most `u`. -/
theorem gridPt_gridIdx_le {u : ℝ} (hu : 0 < u) : gridPt (gridIdx u) ≤ u := by
  classical
  have hex := exists_gridPt_le hu
  unfold gridIdx
  rw [dite_eq_left hex]
  exact Nat.find_spec hex

/-- `2u/3 < t ≤ u` for the largest grid point `t ≤ u`, when `0 < u ≤ 1/2`. -/
theorem lt_gridPt_gridIdx {u : ℝ} (hu : 0 < u) (hu2 : u ≤ 1 / 2) :
    2 * u / 3 < gridPt (gridIdx u) := by
  classical
  have hex := exists_gridPt_le hu
  unfold gridIdx
  rw [dite_eq_left hex]
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, gridPt_zero]; linarith
  · obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hmin : ¬ gridPt m ≤ u := Nat.find_min hex (by omega)
    rw [hm, gridPt_succ]
    have := lt_of_not_ge hmin
    linarith

section choose

variable {n : ℕ} {α : ℝ}

/-- `log₂ L ≥ 1` for `n ≥ 2`. -/
theorem one_le_logb_logLen (hn : 2 ≤ n) : 1 ≤ Real.logb 2 (logLen n) := by
  have hL : (2 : ℝ) ≤ logLen n := by exact_mod_cast two_le_logLen hn
  rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  exact (Real.logb_le_logb (by norm_num) (by norm_num) (by linarith)).mpr hL

/-- `τ > 0` for `n ≥ 2`, so `u > 0` and some grid point is at most `u`. -/
theorem tauExp_pos (hn : 2 ≤ n) : 0 < tauExp n := by
  unfold tauExp
  have hL : (2 : ℝ) ≤ logLen n := by exact_mod_cast two_le_logLen hn
  have hlog := one_le_logb_logLen hn
  apply Real.rpow_pos_of_pos
  exact div_pos (by linarith) (by linarith)

/-- `τ³ = log₂ L / L`. -/
theorem tauExp_pow_three (hn : 2 ≤ n) :
    tauExp n ^ 3 = Real.logb 2 (logLen n) / logLen n := by
  unfold tauExp
  have hL : (2 : ℝ) ≤ logLen n := by exact_mod_cast two_le_logLen hn
  have hlog := one_le_logb_logLen hn
  rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.rpow_inv_natCast_pow (div_nonneg (by linarith) (by linarith)) (by norm_num)

/-- `τ L = (L² log₂ L)^{1/3}`. -/
theorem tauExp_mul_logLen (hn : 2 ≤ n) : tauExp n * logLen n = logExp n := by
  unfold tauExp logExp
  have hL : (2 : ℝ) ≤ logLen n := by exact_mod_cast two_le_logLen hn
  have hlog := one_le_logb_logLen hn
  have e : (logLen n : ℝ) = ((logLen n : ℝ) ^ 3) ^ (1 / 3 : ℝ) := by
    rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
    exact (Real.pow_rpow_inv_natCast (by linarith) (by norm_num)).symm
  calc (Real.logb 2 (logLen n) / logLen n) ^ (1 / 3 : ℝ) * (logLen n : ℝ)
      = (Real.logb 2 (logLen n) / logLen n) ^ (1 / 3 : ℝ) *
          ((logLen n : ℝ) ^ 3) ^ (1 / 3 : ℝ) := by rw [← e]
    _ = (Real.logb 2 (logLen n) / logLen n * (logLen n : ℝ) ^ 3) ^ (1 / 3 : ℝ) :=
        (Real.mul_rpow (div_nonneg (by linarith) (by linarith)) (by positivity)).symm
    _ = ((logLen n : ℝ) ^ 2 * Real.logb 2 (logLen n)) ^ (1 / 3 : ℝ) := by
        congr 1; field_simp

/-- `(L² log₂ L)^{1/3} = log₂ L / τ²`. -/
theorem logExp_eq_div (hn : 2 ≤ n) : logExp n = Real.logb 2 (logLen n) / tauExp n ^ 2 := by
  have hτ := tauExp_pos hn
  have h3 := tauExp_pow_three hn
  have hL : (0 : ℝ) < logLen n := by
    have : (2 : ℝ) ≤ logLen n := by exact_mod_cast two_le_logLen hn
    linarith
  rw [← tauExp_mul_logLen hn, eq_div_iff (by positivity)]
  rw [eq_div_iff hL.ne'] at h3
  rw [← h3]; ring

/-- `(L² log₂ L)^{1/3} ≥ 1` for `n ≥ 2`. -/
theorem one_le_logExp (hn : 2 ≤ n) : 1 ≤ logExp n := by
  unfold logExp
  have hL : (2 : ℝ) ≤ logLen n := by exact_mod_cast two_le_logLen hn
  have hlog := one_le_logb_logLen hn
  apply Real.one_le_rpow _ (by norm_num)
  nlinarith

/-- `g ≥ 0` for `α ≤ n`. -/
theorem gExp_nonneg (hn : 2 ≤ n) (hα0 : 0 < α) (hαn : α ≤ n) : 0 ≤ gExp n α := by
  unfold gExp
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  apply div_nonneg _ (Real.log_pos hn1).le
  apply Real.log_nonneg
  rw [le_div_iff₀ hα0]; linarith

/-- `n^g = n/α`. -/
theorem rpow_gExp (hn : 2 ≤ n) (hα0 : 0 < α) : (n : ℝ) ^ gExp n α = n / α := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hlog : 0 < Real.log n := Real.log_pos hn1
  unfold gExp
  rw [Real.rpow_def_of_pos hnpos, mul_div_cancel₀ _ hlog.ne', Real.exp_log (by positivity)]

/-- If `α ≤ n^{1−ε}` then `g ≥ ε` (proof of Theorem 1). -/
theorem le_gExp (hn : 2 ≤ n) (hα0 : 0 < α) {ε : ℝ} (hαε : α ≤ (n : ℝ) ^ (1 - ε)) :
    ε ≤ gExp n α := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hlog : 0 < Real.log n := Real.log_pos hn1
  unfold gExp
  rw [le_div_iff₀ hlog]
  have h1 : (n : ℝ) ^ ε ≤ n / α := by
    rw [le_div_iff₀ hα0]
    calc (n : ℝ) ^ ε * α ≤ (n : ℝ) ^ ε * (n : ℝ) ^ (1 - ε) :=
          mul_le_mul_of_nonneg_left hαε (by positivity)
      _ = n := by rw [← Real.rpow_add hnpos]; norm_num
  have h2 := Real.log_le_log (by positivity) h1
  rwa [Real.log_rpow hnpos] at h2

/-- `u > 0` for `n ≥ 2`. -/
theorem uExp_pos (hn : 2 ≤ n) : 0 < uExp n α :=
  lt_min (by norm_num) (lt_max_of_lt_right (tauExp_pos hn))

/-- `u ≤ 1/2`. -/
theorem uExp_le_half : uExp n α ≤ 1 / 2 := min_le_left _ _

/-- `u ≤ max{g, τ}`. -/
theorem uExp_le_max : uExp n α ≤ max (gExp n α) (tauExp n) := min_le_right _ _

/-- `min{1/2, τ} ≤ u`. -/
theorem min_tau_le_uExp : min (1 / 2) (tauExp n) ≤ uExp n α :=
  min_le_min_left _ (le_max_right _ _)

/-- `min{1/2, g} ≤ u`. -/
theorem min_g_le_uExp : min (1 / 2) (gExp n α) ≤ uExp n α :=
  min_le_min_left _ (le_max_left _ _)

/-- The chosen exponent is the grid point of index `chosenIdx n α`. -/
theorem chosenT_eq : chosenT n α = gridPt (chosenIdx n α) := rfl

/-- The chosen exponent is positive. -/
theorem chosenT_pos : 0 < chosenT n α := gridPt_pos _

/-- The chosen exponent is at most `1/2`. -/
theorem chosenT_le_half : chosenT n α ≤ 1 / 2 := gridPt_le_half _

/-- The chosen exponent is at most `u` (proof of Theorem 1: "so that `2u/3 < t ≤ u`"). -/
theorem chosenT_le_uExp (hn : 2 ≤ n) : chosenT n α ≤ uExp n α :=
  gridPt_gridIdx_le (uExp_pos hn)

/-- `2u/3 < t` for the chosen exponent `t` (proof of Theorem 1: "so that `2u/3 < t ≤ u`"). -/
theorem lt_chosenT (hn : 2 ≤ n) : 2 * uExp n α / 3 < chosenT n α :=
  lt_gridPt_gridIdx (uExp_pos hn) uExp_le_half

/-- **A valid call** (proof of Theorem 1: "For `n ≥ 4`, any `t ∈ grid` gives a valid call of
Proposition 14 with target `β = min{α, n^{1−t}} ≥ 2`. Its distortion is at most `α`"). -/
theorem beta_valid (hn : 4 ≤ n) {t : ℝ} (ht : t ≤ 1 / 2) (hα : 2 ≤ α) :
    2 ≤ min α ((n : ℝ) ^ (1 - t)) ∧ min α ((n : ℝ) ^ (1 - t)) ≤ (n : ℝ) ^ (1 - t) ∧
      min α ((n : ℝ) ^ (1 - t)) ≤ α := by
  refine ⟨le_min hα ?_, min_le_right _ _, min_le_left _ _⟩
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := h4.symm
    _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hn4 (by norm_num)
    _ ≤ (n : ℝ) ^ (1 - t) := rpow_mono_exp (by omega) (by linarith)

/-- **`eq:all`**: the cost `K n²/β` of the call with `β = min{α, n^{1−t}}` is
`K max{n²/α, n^{1+t}}`. -/
theorem sq_div_min_eq (hn : 1 ≤ n) {t : ℝ} (hα : 0 < α) :
    (n : ℝ) ^ 2 / min α ((n : ℝ) ^ (1 - t)) = max ((n : ℝ) ^ 2 / α) ((n : ℝ) ^ (1 + t)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hA : (0 : ℝ) < (n : ℝ) ^ (1 - t) := by positivity
  have e : (n : ℝ) ^ 2 / (n : ℝ) ^ (1 - t) = (n : ℝ) ^ (1 + t) := by
    rw [div_eq_iff hA.ne', ← Real.rpow_add hnpos, ← Real.rpow_natCast]; norm_num
  rcases le_total α ((n : ℝ) ^ (1 - t)) with h | h
  · rw [min_eq_left h, max_eq_left]
    rw [← e]; exact div_le_div_of_nonneg_left (by positivity) hα h
  · rw [min_eq_right h, e, max_eq_right]
    rw [← e]; exact div_le_div_of_nonneg_left (by positivity) hA h

/-- `max{n²/α, n^{1+t}} ≤ (n²/α) n^d` whenever `t ≤ g + d` and `d ≥ 0`. -/
theorem max_le_mul_rpow (hn : 2 ≤ n) {t d : ℝ} (hα : 0 < α) (hd : 0 ≤ d)
    (htd : t ≤ gExp n α + d) :
    max ((n : ℝ) ^ 2 / α) ((n : ℝ) ^ (1 + t)) ≤ (n : ℝ) ^ 2 / α * (n : ℝ) ^ d := by
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnd : (1 : ℝ) ≤ (n : ℝ) ^ d := one_le_rpow_nat hn1 hd
  have hsq : (0 : ℝ) ≤ (n : ℝ) ^ 2 / α := by positivity
  apply max_le (le_mul_of_one_le_right hsq hnd)
  calc (n : ℝ) ^ (1 + t) ≤ (n : ℝ) ^ (1 + gExp n α + d) := rpow_mono_exp hn1 (by linarith)
    _ = n * (n : ℝ) ^ gExp n α * (n : ℝ) ^ d := by
        rw [Real.rpow_add hnpos, Real.rpow_add hnpos, Real.rpow_one]
    _ = n * (n / α) * (n : ℝ) ^ d := by rw [rpow_gExp hn hα]
    _ = (n : ℝ) ^ 2 / α * (n : ℝ) ^ d := by ring

/-- **`f(t) = O((L² log₂ L)^{1/3})`** for the chosen exponent (proof of Theorem 1(ii)): from
`t > 2u/3 ≥ (2/3) min{1/2, τ}`. When `τ < 1/2` this gives `f(t) ≤ f(2τ/3) ≤ (9/2) log₂L/τ²`
and `log₂ L / τ² = (L² log₂ L)^{1/3}`; when `τ ≥ 1/2` (the paper's small case `L < 44`),
`t = 1/2 > 1/3` and `f(t) ≤ f(1/3) ≤ 18`. -/
theorem gridF_chosenT_le (hn : 2 ≤ n) (α : ℝ) : gridF (chosenT n α) ≤ 18 * logExp n := by
  have hX1 := one_le_logExp hn
  have ht := chosenT_le_half (n := n) (α := α)
  have hlt := lt_chosenT hn (α := α)
  have hu := min_tau_le_uExp (n := n) (α := α)
  have hτ := tauExp_pos hn
  rcases le_or_gt (1 / 2) (tauExp n) with hτ2 | hτ2
  · rw [min_eq_left hτ2] at hu
    have h13 : 1 / 3 ≤ chosenT n α := by linarith
    have hf := gridF_anti (by norm_num : (0 : ℝ) < 1 / 3) h13 (by linarith)
    have hf13 : gridF (1 / 3) ≤ 18 := by
      unfold gridF
      have hl6 : Real.log 6 ≤ 2 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have := Real.exp_one_gt_d9
        have e2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [e2]; nlinarith
      have e : Real.log (2 / (1 / 3)) / (1 / 3 : ℝ) ^ 2 = 9 * Real.log 6 := by norm_num; ring
      rw [e]; linarith
    linarith
  · rw [min_eq_right hτ2.le] at hu
    have h2τ : 2 * tauExp n / 3 ≤ chosenT n α := by linarith
    have hf := gridF_anti (by positivity) h2τ (by linarith)
    have heq : gridF (2 * tauExp n / 3) = 9 / 4 * Real.log (3 / tauExp n) / tauExp n ^ 2 := by
      unfold gridF
      have : 2 / (2 * tauExp n / 3) = 3 / tauExp n := by field_simp
      rw [this]; field_simp; ring
    -- `ln(3/τ) ≤ 2 log₂ L`
    have hL : (2 : ℝ) ≤ logLen n := by exact_mod_cast two_le_logLen hn
    have hlogb := one_le_logb_logLen hn
    have hlogL : Real.log (logLen n) ≤ Real.logb 2 (logLen n) := by
      have h2 := Real.log_two_lt_d9
      have hl0 : 0 ≤ Real.log (logLen n) := Real.log_nonneg (by linarith)
      rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
      nlinarith
    have hlogτ : -Real.log (tauExp n) ≤ Real.logb 2 (logLen n) / 3 := by
      have h3 : Real.log (tauExp n ^ 3) = 3 * Real.log (tauExp n) := by
        rw [Real.log_pow]; norm_num
      have h1L : 1 / (logLen n : ℝ) ≤ tauExp n ^ 3 := by
        rw [tauExp_pow_three hn]
        exact div_le_div_of_nonneg_right hlogb (by linarith)
      have := Real.log_le_log (by positivity) h1L
      rw [h3, one_div, Real.log_inv] at this
      linarith
    have hlog3 : Real.log 3 ≤ 2 * Real.log 2 := by
      have e : (2 : ℝ) * Real.log 2 = Real.log (2 ^ 2) := by rw [Real.log_pow]; norm_num
      rw [e]; exact Real.log_le_log (by norm_num) (by norm_num)
    have hlog : Real.log (3 / tauExp n) ≤ 2 * Real.logb 2 (logLen n) := by
      rw [Real.log_div (by norm_num) hτ.ne']
      have := Real.log_two_lt_d9
      linarith
    rw [logExp_eq_div hn]
    calc gridF (chosenT n α) ≤ gridF (2 * tauExp n / 3) := hf
      _ = 9 / 4 * Real.log (3 / tauExp n) / tauExp n ^ 2 := heq
      _ ≤ 9 / 4 * (2 * Real.logb 2 (logLen n)) / tauExp n ^ 2 := by gcongr
      _ ≤ 18 * (Real.logb 2 ↑(logLen n) / tauExp n ^ 2) := by
          rw [mul_div_assoc']
          apply div_le_div_of_nonneg_right _ (by positivity)
          linarith

/-- `L^8 ≤ 2^L` for `L ≥ 44`. -/
theorem pow_eight_le_two_pow {L : ℕ} (hL : 44 ≤ L) : L ^ 8 ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih =>
    have h1 : 44 ^ 8 * (L + 1) ^ 8 ≤ 45 ^ 8 * L ^ 8 := by
      rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left (by omega) 8
    have h3 : (L + 1) ^ 8 ≤ 2 * L ^ 8 := by
      have : 44 ^ 8 * (L + 1) ^ 8 ≤ 44 ^ 8 * (2 * L ^ 8) := by
        calc 44 ^ 8 * (L + 1) ^ 8 ≤ 45 ^ 8 * L ^ 8 := h1
          _ ≤ (2 * 44 ^ 8) * L ^ 8 := Nat.mul_le_mul_right _ (by norm_num)
          _ = 44 ^ 8 * (2 * L ^ 8) := by ring
      exact Nat.le_of_mul_le_mul_left this (by norm_num)
    rw [pow_succ 2 L]
    omega

/-- `2^L < L^8` for `2 ≤ L ≤ 43`. -/
theorem two_pow_lt_pow_eight {L : ℕ} (h2 : 2 ≤ L) (h43 : L ≤ 43) : 2 ^ L < L ^ 8 := by
  interval_cases L <;> norm_num

/-- The paper's case split in the proof of Theorem 1(ii): "`τ ≤ 1/2`, that is, `L ≥ 44`".
(`bound_ii` does not need it: for `L < 44` the rule gives `u = 1/2`, hence `t = 1/2`.) -/
theorem tauExp_le_half_iff (hn : 2 ≤ n) : tauExp n ≤ 1 / 2 ↔ 44 ≤ logLen n := by
  have hL2 := two_le_logLen hn
  have hL : (0 : ℝ) < logLen n := by
    have : (2 : ℝ) ≤ logLen n := by exact_mod_cast hL2
    linarith
  have hτ := tauExp_pos hn
  have h1 : tauExp n ≤ 1 / 2 ↔ tauExp n ^ 3 ≤ (1 / 2) ^ 3 :=
    (pow_le_pow_iff_left₀ hτ.le (by norm_num) (by norm_num)).symm
  have h2 : Real.logb 2 (logLen n) / logLen n ≤ (1 / 2) ^ 3 ↔
      ((logLen n : ℝ)) ^ 8 ≤ (2 : ℝ) ^ (logLen n : ℝ) := by
    rw [div_le_iff₀ hL, ← Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.logb_pow]
    push_cast
    constructor <;> intro h <;> linarith
  have h3 : ((logLen n : ℝ)) ^ 8 ≤ (2 : ℝ) ^ (logLen n : ℝ) ↔ logLen n ^ 8 ≤ 2 ^ logLen n := by
    rw [Real.rpow_natCast]; exact_mod_cast Iff.rfl
  rw [h1, tauExp_pow_three hn, h2, h3]
  constructor
  · intro h
    by_contra hlt
    have := two_pow_lt_pow_eight hL2 (by omega)
    omega
  · exact pow_eight_le_two_pow

/-- **Theorem 1(ii), numerical part** (proof of Theorem 1): for `n ≥ 2`, `2 ≤ α ≤ n` and the
chosen exponent `t`,
`exp(C f(t)) max{n²/α, n^{1+t}} ≤ (n²/α) exp(C' (L² log₂ L)^{1/3})` with `C' = 18C + 1`. The
paper splits at `L = 44` (where `τ = 1/2`); here both cases are covered at once. -/
theorem bound_ii {Cg : ℝ} (hCg : 0 ≤ Cg) (hn : 2 ≤ n) (hα : 2 ≤ α) (hαn : α ≤ n) :
    Real.exp (Cg * gridF (chosenT n α)) * max ((n : ℝ) ^ 2 / α) ((n : ℝ) ^ (1 + chosenT n α)) ≤
      (n : ℝ) ^ 2 / α * Real.exp ((18 * Cg + 1) * logExp n) := by
  have hα0 : 0 < α := by linarith
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hτ := tauExp_pos hn
  have hg := gExp_nonneg hn hα0 hαn
  have htu := chosenT_le_uExp hn (α := α)
  have hum := uExp_le_max (n := n) (α := α)
  have htd : chosenT n α ≤ gExp n α + tauExp n := by
    have : max (gExp n α) (tauExp n) ≤ gExp n α + tauExp n := max_le (by linarith) (by linarith)
    linarith
  have hmax := max_le_mul_rpow hn hα0 hτ.le htd
  have hX1 := one_le_logExp hn
  have hnτ : (n : ℝ) ^ tauExp n ≤ Real.exp (logExp n) := by
    rw [Real.rpow_def_of_pos hnpos]
    apply Real.exp_le_exp.mpr
    have hl2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogn : Real.log n ≤ (logLen n : ℝ) * Real.log 2 := by
      have := log_le_logLen_mul hn1; nlinarith
    have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    rw [← tauExp_mul_logLen hn]
    have hL0 : (0 : ℝ) ≤ logLen n := by positivity
    have : Real.log n ≤ logLen n := by nlinarith
    nlinarith
  have hf := gridF_chosenT_le hn α
  have hexp : Real.exp (Cg * gridF (chosenT n α)) ≤ Real.exp (18 * Cg * logExp n) := by
    apply Real.exp_le_exp.mpr; nlinarith
  calc Real.exp (Cg * gridF (chosenT n α)) * max ((n : ℝ) ^ 2 / α) ((n : ℝ) ^ (1 + chosenT n α))
      ≤ Real.exp (18 * Cg * logExp n) * ((n : ℝ) ^ 2 / α * Real.exp (logExp n)) :=
        mul_le_mul hexp (hmax.trans (mul_le_mul_of_nonneg_left hnτ (by positivity)))
          (by positivity) (by positivity)
    _ = (n : ℝ) ^ 2 / α * Real.exp ((18 * Cg + 1) * logExp n) := by
        rw [mul_left_comm, ← Real.exp_add]; ring_nf

/-- If `τ > ε` then `L < 9/ε⁶`: only finitely many `n` have `τ > ε` (proof of Theorem 1(i): "and
`τ ≤ ε` for sufficiently large `n`"). Uses `log₂ L < 3√L`. -/
theorem logLen_lt_of_lt_tauExp (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (h : ε < tauExp n) :
    (logLen n : ℝ) < 9 / ε ^ 6 := by
  have hL2 : (2 : ℝ) ≤ logLen n := by exact_mod_cast two_le_logLen hn
  set L : ℝ := (logLen n : ℝ) with hLdef
  have hτ3 : ε ^ 3 < Real.logb 2 L / L := by
    have := pow_lt_pow_left₀ h hε.le (by norm_num : (3 : ℕ) ≠ 0)
    rwa [tauExp_pow_three hn] at this
  have hs := Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < L)
  have hsL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (by linarith)
  have hsqrt : Real.logb 2 L < 3 * Real.sqrt L := by
    have h1 : Real.log (Real.sqrt L) ≤ Real.sqrt L - 1 := Real.log_le_sub_one_of_pos hs
    rw [Real.log_sqrt (by linarith)] at h1
    rw [Real.logb, div_lt_iff₀ (Real.log_pos (by norm_num))]
    have := Real.log_two_gt_d9
    nlinarith
  have h1 : ε ^ 3 * L < 3 * Real.sqrt L := by
    have := (lt_div_iff₀ (by linarith : (0 : ℝ) < L)).mp hτ3
    linarith
  have h2 : ε ^ 3 * Real.sqrt L < 3 := by
    by_contra hcon
    have h3 : 3 * Real.sqrt L ≤ ε ^ 3 * Real.sqrt L * Real.sqrt L :=
      mul_le_mul_of_nonneg_right (not_lt.mp hcon) hs.le
    rw [mul_assoc, hsL] at h3
    linarith
  have h3 : Real.sqrt L < 3 / ε ^ 3 := by rw [lt_div_iff₀ (by positivity)]; linarith
  calc L = Real.sqrt L * Real.sqrt L := hsL.symm
    _ < (3 / ε ^ 3) * (3 / ε ^ 3) := mul_lt_mul'' h3 h3 hs.le hs.le
    _ = 9 / ε ^ 6 := by field_simp; ring

/-- **Theorem 1(i), numerical part** (proof of Theorem 1): for fixed `0 < ε < 1` there is a
constant `C_ε`, namely `exp(C f(t_ε)) · 2^{9/ε⁶}` with `t_ε = (2/3) min{1/2, ε}`, such that
`exp(C f(t)) max{n²/α, n^{1+t}} ≤ C_ε n²/α` for all `n ≥ 2` and `2 ≤ α ≤ n^{1−ε}`, with `t` the
chosen exponent. For `τ ≤ g` the maximum is `n²/α` (`t ≤ g`, so `β = α`); the remaining `n`
(where `τ > ε`) satisfy `n < 2^{9/ε⁶}` ("the finitely many smaller `n`"). -/
theorem bound_i {Cg : ℝ} (hCg : 0 ≤ Cg) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, ∀ (n : ℕ) (α : ℝ), 2 ≤ n → 2 ≤ α → α ≤ (n : ℝ) ^ (1 - ε) →
      Real.exp (Cg * gridF (chosenT n α)) * max ((n : ℝ) ^ 2 / α) ((n : ℝ) ^ (1 + chosenT n α))
        ≤ C * (n : ℝ) ^ 2 / α := by
  set tε := 2 * min (1 / 2) ε / 3 with htε
  refine ⟨Real.exp (Cg * gridF tε) * (2 : ℝ) ^ (9 / ε ^ 6), ?_⟩
  intro n α hn hα hαε
  have hα0 : 0 < α := by linarith
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hαn : α ≤ n := by
    refine hαε.trans ?_
    have := rpow_mono_exp hn1 (show 1 - ε ≤ 1 by linarith)
    rwa [Real.rpow_one] at this
  have hg := le_gExp hn hα0 hαε
  have htε0 : 0 < tε := by
    rw [htε]; have : 0 < min (1 / 2 : ℝ) ε := lt_min (by norm_num) hε0
    linarith
  have hlt := lt_chosenT hn (α := α)
  have hu := min_g_le_uExp (n := n) (α := α)
  have hthalf := chosenT_le_half (n := n) (α := α)
  have htt : tε ≤ chosenT n α := by
    have : min (1 / 2) ε ≤ min (1 / 2) (gExp n α) := min_le_min_left _ hg
    rw [htε]; linarith
  have hf : gridF (chosenT n α) ≤ gridF tε := gridF_anti htε0 htt (by linarith)
  have hexp : Real.exp (Cg * gridF (chosenT n α)) ≤ Real.exp (Cg * gridF tε) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hf hCg)
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (9 / ε ^ 6) := Real.one_le_rpow (by norm_num) (by positivity)
  have hsq : (0 : ℝ) ≤ (n : ℝ) ^ 2 / α := by positivity
  have hmax : max ((n : ℝ) ^ 2 / α) ((n : ℝ) ^ (1 + chosenT n α)) ≤
      (n : ℝ) ^ 2 / α * (2 : ℝ) ^ (9 / ε ^ 6) := by
    rcases le_or_gt (tauExp n) (gExp n α) with hτg | hτg
    · have htg : chosenT n α ≤ gExp n α + 0 := by
        have h1 := chosenT_le_uExp hn (α := α)
        have h2 := uExp_le_max (n := n) (α := α)
        rw [max_eq_left hτg] at h2; linarith
      have := max_le_mul_rpow hn hα0 le_rfl htg
      rw [Real.rpow_zero, mul_one] at this
      exact this.trans (le_mul_of_one_le_right hsq h2)
    · have hτε : ε < tauExp n := lt_of_le_of_lt hg hτg
      have hL := logLen_lt_of_lt_tauExp hn hε0 hτε
      have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ (9 / ε ^ 6) := by
        have h1 : (n : ℝ) ≤ (2 : ℝ) ^ (logLen n) := by
          have h2n := two_mul_le_pow_logLen n
          have : n ≤ 2 ^ (logLen n) := by omega
          exact_mod_cast this
        rw [← Real.rpow_natCast] at h1
        exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hL.le)
      have htg : chosenT n α ≤ gExp n α + 1 := by
        have := gExp_nonneg hn hα0 hαn
        linarith
      have := max_le_mul_rpow hn hα0 zero_le_one htg
      rw [Real.rpow_one] at this
      exact this.trans (mul_le_mul_of_nonneg_left hn2 hsq)
  calc Real.exp (Cg * gridF (chosenT n α)) * max ((n : ℝ) ^ 2 / α) ((n : ℝ) ^ (1 + chosenT n α))
      ≤ Real.exp (Cg * gridF tε) * ((n : ℝ) ^ 2 / α * (2 : ℝ) ^ (9 / ε ^ 6)) :=
        mul_le_mul hexp hmax (by positivity) (by positivity)
    _ = Real.exp (Cg * gridF tε) * (2 : ℝ) ^ (9 / ε ^ 6) * (n : ℝ) ^ 2 / α := by ring

end choose

/-- `n ≤ n²/α` for `0 < α ≤ n`. -/
theorem le_sq_div {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hαn : α ≤ n) : (n : ℝ) ≤ (n : ℝ) ^ 2 / α := by
  rw [le_div_iff₀ hα0]
  have : (0 : ℝ) ≤ n := by positivity
  nlinarith

/-- **The numerical part of the proof of Theorem 1**: let `Q n α` bound the cost of the
algorithm, by a constant `c` for the bounded sizes `2 ≤ n < 4` (learned exactly) and, for
`n ≥ 4`, by the cost `exp(C f(t)) n²/β` of the call of Proposition 14 at the chosen exponent `t`
with target `β = min{α, n^{1−t}}` (`K_t ≤ exp(C f(t))`). Then `Q` obeys both bounds of
Theorem 1, in the form of the protected statement `deterministic_sparsifier`. -/
theorem theorem1_bounds {Cg c : ℝ} (hCg : 0 ≤ Cg) (Q : ℕ → ℝ → ℝ)
    (hsmall : ∀ (n : ℕ) (α : ℝ), 2 ≤ n → n < 4 → 2 ≤ α → α ≤ n → Q n α ≤ c)
    (hlarge : ∀ (n : ℕ) (α : ℝ), 4 ≤ n → 2 ≤ α → α ≤ n →
      Q n α ≤ Real.exp (Cg * gridF (chosenT n α)) *
        ((n : ℝ) ^ 2 / min α ((n : ℝ) ^ (1 - chosenT n α)))) :
    (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, ∀ (n : ℕ) (α : ℝ), 2 ≤ n → 2 ≤ α →
        α ≤ (n : ℝ) ^ (1 - ε) → Q n α ≤ C * (n : ℝ) ^ 2 / α) ∧
    (∃ C : ℝ, ∀ (n : ℕ) (α : ℝ), 2 ≤ n → 2 ≤ α → α ≤ n →
        Q n α ≤ (n : ℝ) ^ 2 / α *
          Real.exp (C * ((logLen n : ℝ) ^ 2 * Real.logb 2 (logLen n)) ^ (1 / 3 : ℝ))) := by
  have hsq1 : ∀ (n : ℕ) (α : ℝ), 2 ≤ n → 0 < α → α ≤ n → (1 : ℝ) ≤ (n : ℝ) ^ 2 / α := by
    intro n α hn hα0 hαn
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [le_sq_div hα0 hαn]
  constructor
  · intro ε hε0 hε1
    obtain ⟨C₀, hC₀⟩ := bound_i hCg hε0 hε1
    refine ⟨max C₀ (max c 0), ?_⟩
    intro n α hn hα hαε
    have hα0 : 0 < α := by linarith
    have hn1 : 1 ≤ n := by omega
    have hαn : α ≤ n := by
      refine hαε.trans ?_
      have := rpow_mono_exp hn1 (show 1 - ε ≤ 1 by linarith)
      rwa [Real.rpow_one] at this
    have hs1 := hsq1 n α hn hα0 hαn
    rcases lt_or_ge n 4 with h4 | h4
    · calc Q n α ≤ c := hsmall n α hn h4 hα hαn
        _ ≤ max c 0 := le_max_left _ _
        _ ≤ max c 0 * ((n : ℝ) ^ 2 / α) := le_mul_of_one_le_right (le_max_right _ _) hs1
        _ ≤ max C₀ (max c 0) * ((n : ℝ) ^ 2 / α) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
        _ = max C₀ (max c 0) * (n : ℝ) ^ 2 / α := by ring
    · calc Q n α ≤ Real.exp (Cg * gridF (chosenT n α)) *
            ((n : ℝ) ^ 2 / min α ((n : ℝ) ^ (1 - chosenT n α))) := hlarge n α h4 hα hαn
        _ = Real.exp (Cg * gridF (chosenT n α)) *
            max ((n : ℝ) ^ 2 / α) ((n : ℝ) ^ (1 + chosenT n α)) := by
            rw [sq_div_min_eq hn1 hα0]
        _ ≤ C₀ * (n : ℝ) ^ 2 / α := hC₀ n α hn hα hαε
        _ = C₀ * ((n : ℝ) ^ 2 / α) := by ring
        _ ≤ max C₀ (max c 0) * ((n : ℝ) ^ 2 / α) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
        _ = max C₀ (max c 0) * (n : ℝ) ^ 2 / α := by ring
  · refine ⟨18 * Cg + 1 + Real.log (max c 1), ?_⟩
    intro n α hn hα hαn
    have hα0 : 0 < α := by linarith
    have hn1 : 1 ≤ n := by omega
    have hs1 := hsq1 n α hn hα0 hαn
    have hX1 := one_le_logExp hn
    have hlogc : 0 ≤ Real.log (max c 1) := Real.log_nonneg (le_max_right _ _)
    have hX : ((logLen n : ℝ) ^ 2 * Real.logb 2 (logLen n)) ^ (1 / 3 : ℝ) = logExp n := rfl
    rw [hX]
    rcases lt_or_ge n 4 with h4 | h4
    · calc Q n α ≤ c := hsmall n α hn h4 hα hαn
        _ ≤ max c 1 := le_max_left _ _
        _ = Real.exp (Real.log (max c 1)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp ((18 * Cg + 1 + Real.log (max c 1)) * logExp n) := by
            apply Real.exp_le_exp.mpr
            nlinarith
        _ ≤ (n : ℝ) ^ 2 / α * Real.exp ((18 * Cg + 1 + Real.log (max c 1)) * logExp n) :=
            le_mul_of_one_le_left (by positivity) hs1
    · calc Q n α ≤ Real.exp (Cg * gridF (chosenT n α)) *
            ((n : ℝ) ^ 2 / min α ((n : ℝ) ^ (1 - chosenT n α))) := hlarge n α h4 hα hαn
        _ = Real.exp (Cg * gridF (chosenT n α)) *
            max ((n : ℝ) ^ 2 / α) ((n : ℝ) ^ (1 + chosenT n α)) := by
            rw [sq_div_min_eq hn1 hα0]
        _ ≤ (n : ℝ) ^ 2 / α * Real.exp ((18 * Cg + 1) * logExp n) := bound_ii hCg hn hα hαn
        _ ≤ (n : ℝ) ^ 2 / α * Real.exp ((18 * Cg + 1 + Real.log (max c 1)) * logExp n) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Real.exp_le_exp.mpr
            nlinarith

end

end CutQueryComplexity.DeterministicSparsifier.Params
