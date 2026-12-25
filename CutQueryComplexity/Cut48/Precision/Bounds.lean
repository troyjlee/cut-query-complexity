import CutQueryComplexity.Cut48.Precision.Quantum

/-!
# Explicit quantum precision lower bound for balanced directed all-pairs cut

This file converts the native finite counting inequality to the usual
quadratic-versus-bit-width lower bound, including uniform constants.
-/

namespace CutQueryComplexity.Cut48.Precision

open QuantumQueryComplexity

private theorem balanced_tag_log_le (k W : ℕ) (hk : 0 < k) :
    Real.log ((2 ^ (k + k) * (k * k * W + 1) + 1 : ℕ) : ℝ) ≤
      5 * (k : ℝ) * Real.log 2 + Real.log ((W + 1 : ℕ) : ℝ) := by
  let P : ℕ := 2 ^ (k + k)
  have hP : 0 < P := by dsimp [P]; positivity
  have hkP : k * k ≤ P := by
    simpa [P, pow_add] using Nat.mul_le_mul k.lt_two_pow_self.le k.lt_two_pow_self.le
  have hbox : k * k * W + 1 ≤ P * (W + 1) := by
    rw [Nat.mul_succ]
    exact Nat.add_le_add (Nat.mul_le_mul_right W hkP) hP
  have hh : P * (k * k * W + 1) + 1 ≤ 2 ^ (k + k + k + k + 1) * (W + 1) := calc
    _ ≤ P * (P * (W + 1)) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left P hbox) 1
    _ ≤ 2 * (P * (P * (W + 1))) := by
      have hp : 0 < P * (P * (W + 1)) := by positivity
      omega
    _ = _ := by dsimp [P]; simp only [pow_add, pow_one]; ring
  have hp : (0 : ℝ) < ((P * (k * k * W + 1) + 1 : ℕ) : ℝ) := by positivity
  have hc : (((P * (k * k * W + 1) + 1 : ℕ) : ℝ)) ≤
      ((2 ^ (k + k + k + k + 1) * (W + 1) : ℕ) : ℝ) := by exact_mod_cast hh
  refine (Real.log_le_log hp hc).trans ?_
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  push_cast
  have hm := mul_le_mul_of_nonneg_right (show (k : ℝ) + k + k + k + 1 ≤ 5 * k by linarith) hlog
  linarith only [hm]

/-- The numerical form of the native count: the balanced answer alphabet and
success probability 2/3 suffice for a uniform lower bound. -/
theorem balanced_min_le_of_quantum_count (k W q : ℕ) (ε : ℝ) (hk : 0 < k) (hW : 0 < W)
    (hε : ε ≤ 1 / 3)
    (hcount : (1 - ε) * ((W + 1 : ℕ) : ℝ) ^ (k * k) ≤
      ((2 ^ (k + k) * (k * k * W + 1) + 1 : ℕ) : ℝ) ^ q) :
    min ((k : ℝ) * (Real.log ((W + 1 : ℕ) : ℝ) / Real.log 2)) ((k : ℝ)^2) ≤
      24 * (q : ℝ) := by
  let L : ℝ := Real.log ((W + 1 : ℕ) : ℝ)
  let C : ℝ := Real.log 2
  have hC : 0 < C := Real.log_pos (by norm_num)
  have hL : C ≤ L := by
    apply Real.log_le_log (by norm_num)
    exact_mod_cast (show 2 ≤ W + 1 by omega)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0 : ℝ) < k := zero_lt_one.trans_le hk1
  have hCsmall : C ≤ (k : ℝ) ^ 2 * L := by
    calc C ≤ L := hL
         _ ≤ (k : ℝ)^2 * L := by nlinarith [mul_nonneg (sq_nonneg ((k : ℝ) - 1)) (hC.le.trans hL)]
  have hLpos : 0 < L := hC.trans_le hL
  have hεp : 0 < 1 - ε := by linarith
  have hlogerr : -3 * C ≤ 4 * Real.log (1 - ε) := by
    have hn : (1 / 2 : ℝ)^3 ≤ (2 / 3 : ℝ)^4 := by norm_num
    have hp : 0 < (1 / 2 : ℝ)^3 := by norm_num
    have h := Real.log_le_log hp hn
    rw [Real.log_pow, Real.log_pow, Real.log_div (by norm_num : (1 : ℝ) ≠ 0)
      (by norm_num : (2 : ℝ) ≠ 0), Real.log_one, zero_sub] at h
    have hm := Real.log_le_log (show (0 : ℝ) < 2 / 3 by norm_num)
      (show (2 / 3 : ℝ) ≤ 1 - ε by linarith)
    dsimp [C]
    norm_num at h
    linarith
  have hpw : (0 : ℝ) < ((W + 1 : ℕ) : ℝ) ^ (k * k) := by positivity
  have hh := Real.log_le_log (mul_pos hεp hpw) hcount
  rw [Real.log_mul hεp.ne' hpw.ne', Real.log_pow, Real.log_pow] at hh
  simp only [Nat.cast_mul] at hh
  change Real.log (1 - ε) + (k : ℝ) * (k : ℝ) * L ≤
      (q : ℝ) * Real.log ((2 ^ (k + k) * (k * k * W + 1) + 1 : ℕ) : ℝ) at hh
  have hlarge := mul_le_mul_of_nonneg_left (balanced_tag_log_le k W hk) (by positivity : 0 ≤ (q : ℝ))
  have hcombined : (k : ℝ)^2 * L ≤ 4 * (q : ℝ) * (5 * (k : ℝ) * C + L) := by
    dsimp [C, L] at *
    linarith only [hh, hlarge, hlogerr, hCsmall]
  by_cases hsmall : L ≤ (k : ℝ) * C
  · have hbound : (k : ℝ)^2 * L ≤ 24 * (q : ℝ) * (k * C) := calc
      _ ≤ 4 * (q : ℝ) * (5 * (k : ℝ) * C + L) := hcombined
      _ ≤ _ := by
        have hm := mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ 4 * (q : ℝ))
        linarith only [hm]
    refine min_le_left _ _ |>.trans ?_
    have hh : (k : ℝ) * L ≤ 24 * (q : ℝ) * C := by
      apply le_of_mul_le_mul_left _ hkp
      linarith only [hbound]
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hC).2 hh
  · have hbound : (k : ℝ)^2 * L ≤ 24 * (q : ℝ) * L := calc
      _ ≤ 4 * (q : ℝ) * (5 * (k : ℝ) * C + L) := hcombined
      _ ≤ _ := by
        have hm := mul_le_mul_of_nonneg_left (le_of_not_ge hsmall)
          (by positivity : 0 ≤ 20 * (q : ℝ))
        linarith only [hm]
    exact (min_le_right _ _).trans (le_of_mul_le_mul_right hbound hLpos)

/-- Sharp precision scaling up to a uniform constant for a balanced public
one-way bipartite promise on 2k vertices. -/
theorem quantum_balanced_precision_lower {k W : ℕ} (hk : 0 < k) (hW : 0 < W)
    {Work : Type} [Fintype Work] [DecidableEq Work] [DecidableEq (AllPairs k k)]
    (T : QAlg (Finset (Vert k k)) (Fin (k * k * W + 1)) (AllPairs k k) Work)
    (q : ℕ) (ε : ℝ) (hε : ε ≤ 1 / 3)
    (hT : ComputesWithErrorOn T q code exactPairs ε) :
    min ((k : ℝ) * (Real.log ((W + 1 : ℕ) : ℝ) / Real.log 2)) ((k : ℝ)^2) ≤
      24 * (q : ℝ) :=
  balanced_min_le_of_quantum_count k W q ε hk hW hε (quantum_allPairs_count T q ε hT)

#print axioms quantum_balanced_precision_lower

end CutQueryComplexity.Cut48.Precision
