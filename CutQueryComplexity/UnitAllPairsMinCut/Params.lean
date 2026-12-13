import CutQueryComplexity.UnitAllPairsMinCut.FriendlyPartition

/-! # Round parameters and their arithmetic (plan milestone 5)

For `N` vertices: `B = ⌊√N⌋ + 1` (`sqB`, so `N < B²`), `K = N B` (`KK`), start level
`j₀ = ⌈log₂ B⌉` (`level0`). At level `j`: `h_j = ⌊√j⌋ + 1` (`hj`, so `j + 1 ≤ h_j²`), group size
`b = min(B h_j, N)` (`groupSize`) and rank step `s = 2^j h_j` (`rankStep`); the next level is
`⌊3j/4⌋` while `j > 80`.

* `groupSize_facts`: `1 ≤ b ≤ N`, `b ≤ B h_j` and `N ⌊N/b⌋ h_j ≤ K` (uses `h_j ≤ B` for
  `j ≤ j₀`, `hj_le_sqB`).
* `boundary_step`: for `j > 80`, `218 N t ≤ 2 K 2^⌊3j/4⌋`, with `t = passT N (1 + 2s)`: the
  plan's `M' ≤ 109 N t ≤ K 2^⌊3j/4⌋`.
-/

set_option autoImplicit false

namespace CutQueryComplexity.UnitAllPairsMinCut

/-- `B = ⌊√N⌋ + 1`. -/
def sqB (N : ℕ) : ℕ := Nat.sqrt N + 1

/-- `K = N B`. -/
def KK (N : ℕ) : ℕ := N * sqB N

/-- `h_j = ⌊√j⌋ + 1`. -/
def hj (j : ℕ) : ℕ := Nat.sqrt j + 1

/-- The group size `min(B h_j, N)`. -/
def groupSize (N j : ℕ) : ℕ := min (sqB N * hj j) N

/-- The rank step `2^j h_j`. -/
def rankStep (j : ℕ) : ℕ := 2 ^ j * hj j

/-- The start level `⌈log₂ B⌉`. -/
def level0 (N : ℕ) : ℕ := Nat.clog 2 (sqB N)

/-- The next level. -/
def nextLevel (j : ℕ) : ℕ := 3 * j / 4

theorem one_le_sqB (N : ℕ) : 1 ≤ sqB N := by unfold sqB; omega

theorem lt_sqB_sq (N : ℕ) : N < sqB N ^ 2 := by
  have := Nat.lt_succ_sqrt N; unfold sqB; nlinarith

theorem sqB_le (N : ℕ) (hN : 2 ≤ N) : sqB N ≤ N := by
  unfold sqB
  have h := Nat.sqrt_le' N
  have h2 : Nat.sqrt N < N := Nat.sqrt_lt_self (by omega)
  omega

theorem one_le_hj (j : ℕ) : 1 ≤ hj j := by unfold hj; omega

theorem succ_le_hj_sq (j : ℕ) : j + 1 ≤ hj j ^ 2 := by
  have := Nat.lt_succ_sqrt j; unfold hj; nlinarith

theorem hj_le_succ (j : ℕ) : hj j ≤ j + 1 := by
  unfold hj; have := Nat.sqrt_le_self j; omega

theorem one_le_rankStep (j : ℕ) : 1 ≤ rankStep j := by
  unfold rankStep; have := one_le_hj j; have := Nat.one_le_two_pow (n := j); nlinarith

theorem le_two_pow_pred (n : ℕ) (hn : 1 ≤ n) : n ≤ 2 ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · have := ih h
      have hn' : n + 1 - 1 = (n - 1) + 1 := by omega
      rw [hn', pow_succ]
      omega

theorem level0_lt (N : ℕ) : level0 N < sqB N := by
  unfold level0
  have hB := one_le_sqB N
  have : Nat.clog 2 (sqB N) ≤ sqB N - 1 :=
    Nat.clog_le_of_le_pow (le_two_pow_pred _ hB)
  omega

theorem hj_le_sqB {N j : ℕ} (hj0 : j ≤ level0 N) : hj j ≤ sqB N := by
  have := level0_lt N
  have := hj_le_succ j
  omega

theorem sqB_le_two_pow_level0 (N : ℕ) : sqB N ≤ 2 ^ level0 N :=
  Nat.le_pow_clog (by norm_num) _

/-- The group size facts. -/
theorem groupSize_facts {N j : ℕ} (hN : 1 ≤ N) (hj0 : j ≤ level0 N) :
    1 ≤ groupSize N j ∧ groupSize N j ≤ N ∧ groupSize N j ≤ sqB N * hj j ∧
      N * (N / groupSize N j) * hj j ≤ KK N := by
  have hB := one_le_sqB N
  have hh := one_le_hj j
  have hhB := hj_le_sqB hj0
  have hlt := lt_sqB_sq N
  refine ⟨le_min (by nlinarith) hN, min_le_right _ _, min_le_left _ _, ?_⟩
  unfold KK
  rcases le_total (sqB N * hj j) N with h | h
  · rw [groupSize, min_eq_left h]
    have h1 : N / (sqB N * hj j) * hj j ≤ N / sqB N := by
      apply (Nat.le_div_iff_mul_le (by omega)).mpr
      calc N / (sqB N * hj j) * hj j * sqB N = N / (sqB N * hj j) * (sqB N * hj j) := by ring
        _ ≤ N := Nat.div_mul_le_self _ _
    have h2 : N / sqB N ≤ sqB N := by
      apply (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr
      nlinarith
    calc N * (N / (sqB N * hj j)) * hj j = N * (N / (sqB N * hj j) * hj j) := by ring
      _ ≤ N * sqB N := Nat.mul_le_mul_left _ (h1.trans h2)
  · rw [groupSize, min_eq_right h, Nat.div_self (by omega), mul_one]
    exact Nat.mul_le_mul_left _ hhB

theorem log_rankStep_le (j : ℕ) : Nat.log 2 (rankStep j) ≤ j + hj j := by
  unfold rankStep
  have hh := one_le_hj j
  have h1 : 2 ^ j * hj j < 2 ^ (j + hj j) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by positivity)
  have := Nat.log_lt_of_lt_pow (by positivity) h1
  omega

theorem succ_le_two_pow_div_four {j : ℕ} (hj : 20 ≤ j) : j + 1 ≤ 2 ^ (j / 4) := by
  obtain ⟨q, hq⟩ : ∃ q, j / 4 = q + 5 := ⟨j / 4 - 5, by omega⟩
  have key : ∀ q : ℕ, 4 * (q + 5) + 4 ≤ 2 ^ (q + 5) := by
    intro q
    induction q with
    | zero => norm_num
    | succ q ih => rw [pow_succ]; omega
  have := key q
  rw [hq]
  omega

/-- **The boundary recurrence**: `218 N t ≤ 2 K 2^⌊3j/4⌋` for `j > 80`. -/
theorem boundary_step {N j : ℕ} (hN : 1 ≤ N) (hj80 : 80 < j) :
    218 * N * passT N (1 + 2 * rankStep j) ≤ 2 * KK N * 2 ^ nextLevel j := by
  set s := rankStep j
  set t := passT N (1 + 2 * s)
  set B := sqB N
  set X := Nat.sqrt (passTheta N (1 + 2 * s))
  have hs := one_le_rankStep j
  have hX : X ^ 2 ≤ 6 * s * N := by
    have hθ : passTheta N (1 + 2 * s) ≤ 6 * s * N := by unfold passTheta; nlinarith
    exact (Nat.sqrt_le' _).trans hθ
  have hB := lt_sqB_sq N
  have hhj : hj j ≤ 2 ^ (j / 4) :=
    (hj_le_succ j).trans (succ_le_two_pow_div_four (by omega))
  have hexp : 18 + j + j / 4 ≤ 2 * nextLevel j := by unfold nextLevel; omega
  have hpow : 2 ^ 18 * s ≤ 2 ^ (2 * nextLevel j) := by
    calc 2 ^ 18 * s = 2 ^ 18 * (2 ^ j * hj j) := rfl
      _ ≤ 2 ^ 18 * (2 ^ j * 2 ^ (j / 4)) := by gcongr
      _ = 2 ^ (18 + j + j / 4) := by rw [pow_add, pow_add]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hexp
  -- `109 t ≤ B 2^{j'}`, by squares
  have hsq : (109 * t) ^ 2 ≤ (B * 2 ^ nextLevel j) ^ 2 := by
    have ht : t = 1 + X := rfl
    have h2X : 2 * X ≤ 1 + X ^ 2 := by
      have : (2 * X : ℤ) ≤ 1 + (X : ℤ) ^ 2 := by nlinarith [sq_nonneg ((X : ℤ) - 1)]
      exact_mod_cast this
    have h1 : (109 * t) ^ 2 ≤ 23762 * (1 + X ^ 2) := by rw [ht]; nlinarith
    have h2 : 23762 * (1 + X ^ 2) ≤ 2 ^ 18 * s * N := by nlinarith
    have h3 : 2 ^ 18 * s * N ≤ 2 ^ 18 * s * B ^ 2 := Nat.mul_le_mul_left _ hB.le
    have h4 : 2 ^ 18 * s * B ^ 2 ≤ (B * 2 ^ nextLevel j) ^ 2 := by
      calc 2 ^ 18 * s * B ^ 2 ≤ 2 ^ (2 * nextLevel j) * B ^ 2 := Nat.mul_le_mul_right _ hpow
        _ = (B * 2 ^ nextLevel j) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm 2]; ring
    omega
  have hle : 109 * t ≤ B * 2 ^ nextLevel j := (Nat.pow_le_pow_iff_left (by norm_num)).mp hsq
  unfold KK
  calc 218 * N * t = 2 * N * (109 * t) := by ring
    _ ≤ 2 * N * (B * 2 ^ nextLevel j) := Nat.mul_le_mul_left _ hle
    _ = 2 * (N * B) * 2 ^ nextLevel j := by ring

theorem nextLevel_lt {j : ℕ} (hj : 0 < j) : nextLevel j < j := by unfold nextLevel; omega

end CutQueryComplexity.UnitAllPairsMinCut
