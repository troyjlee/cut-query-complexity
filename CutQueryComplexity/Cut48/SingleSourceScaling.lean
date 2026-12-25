import CutQueryComplexity.Cut48.SingleSource.Serial
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Sqrt

set_option autoImplicit false

/-! # Size and exponent accounting for the balanced directed hard family -/
namespace CutQueryComplexity.Cut48.SingleSource.Serial

theorem balanced_vertex_card (k : ℕ) (hk : 1 ≤ k) :
    Fintype.card (Vertex k k) = 12 * k^2 + 2*k + 2 := by
  rw [card_vertex, supply]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
  ring

/-- Turn the exact finite counting inequality into an explicit
n^{3/2}/log(n) lower bound on the balanced family. -/
theorem balanced_lower_of_count (k q : ℕ) (hk : 1 ≤ k)
    (count : 2 ^ ((k + 1) * k ^ 2) ≤ (Fintype.card (Vertex k k) ^ 2 + 1) ^ q) :
    let n := Fintype.card (Vertex k k)
    (n : ℝ) * Real.sqrt n ≤ 64 * (q : ℝ) *
      (Real.log ((n ^ 2 + 1 : ℕ) : ℝ) / Real.log 2) := by
  let n := Fintype.card (Vertex k k)
  let e := (k + 1) * k ^ 2
  let B := n ^ 2 + 1
  have hnc := balanced_vertex_card k hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn : (n : ℝ) ≤ 16 * (k : ℝ)^2 := by
    change (Fintype.card (Vertex k k) : ℝ) ≤ _
    rw [hnc]
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hk1) (show (0 : ℝ) ≤ k by positivity)]
  have hsn : Real.sqrt (n : ℝ) ≤ 4 * k := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)
    nlinarith [Real.sqrt_nonneg (n : ℝ), sq_nonneg (Real.sqrt (n : ℝ) - 4*k)]
  have hcount : (2 : ℝ) ^ e ≤ (B : ℝ) ^ q := by exact_mod_cast count
  have hlog := Real.strictMonoOn_log.monotoneOn
    (Set.mem_Ioi.mpr (show 0 < (2 : ℝ) ^ e by positivity))
    (Set.mem_Ioi.mpr (show 0 < (B : ℝ) ^ q by positivity)) hcount
  rw [Real.log_pow, Real.log_pow] at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : (e : ℝ) ≤ (q : ℝ) * (Real.log B / Real.log 2) := by
    rw [← mul_div_assoc, le_div_iff₀ hlog2]
    exact hlog
  have hek : (k : ℝ)^3 ≤ e := by
    dsimp [e]
    push_cast
    nlinarith [sq_nonneg (k : ℝ)]
  change (n : ℝ) * Real.sqrt n ≤ 64 * (q : ℝ) * (Real.log B / Real.log 2)
  calc
    (n : ℝ) * Real.sqrt n ≤ (16 * (k : ℝ)^2) * (4 * k) :=
      mul_le_mul hn hsn (Real.sqrt_nonneg _) (by positivity)
    _ = 64 * (k : ℝ)^3 := by ring
    _ ≤ 64 * (e : ℝ) := by gcongr
    _ ≤ 64 * (q : ℝ) * (Real.log B / Real.log 2) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left he (by norm_num)


/-- For each n≥16 the balanced hard-family graph fits with k of order √n. -/
theorem exists_balanced_size (n : ℕ) (hn : 16 ≤ n) :
    ∃ k : ℕ, 1 ≤ k ∧ Fintype.card (Vertex k k) ≤ n ∧ n ≤ 64 * k^2 := by
  let k := Nat.sqrt (n / 16)
  have hk : 1 ≤ k := Nat.sqrt_pos.mpr (by omega)
  have hlo : k^2 ≤ n / 16 := Nat.sqrt_le' _
  have hhi : n / 16 < (k+1)^2 := Nat.sqrt_lt'.mp (by change k < k+1; omega)
  have h₁ : Fintype.card (Vertex k k) ≤ 16*k^2 := by
    rw [balanced_vertex_card k hk]
    nlinarith [Nat.mul_le_mul_left k hk]
  have h₂ : (k+1)^2 ≤ 4*k^2 := by
    have he : k+1 ≤ 2*k := by omega
    calc
      (k+1)^2 ≤ (2*k)^2 := Nat.pow_le_pow_left he _
      _ = 4*k^2 := by ring
  exact ⟨k, hk, h₁.trans (by omega), by omega⟩

/-- Size-64 variant useful after embedding the hard graph in any ambient n. -/
theorem ambient_lower_of_count (n k q : ℕ) (hn : n ≤ 64*k^2)
    (count : 2 ^ ((k+1)*k^2) ≤ (n^2+1)^q) :
    (n : ℝ) * Real.sqrt n ≤ 512 * (q : ℝ) *
      (Real.log ((n^2+1 : ℕ) : ℝ) / Real.log 2) := by
  let e := (k + 1) * k ^ 2
  let B := n ^ 2 + 1
  have hn' : (n : ℝ) ≤ 64*(k : ℝ)^2 := by exact_mod_cast hn
  have hsn : Real.sqrt (n : ℝ) ≤ 8*k := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)
    nlinarith [Real.sqrt_nonneg (n : ℝ), sq_nonneg (Real.sqrt (n : ℝ) - 8*k)]
  have hcount : (2 : ℝ)^e ≤ (B : ℝ)^q := by exact_mod_cast count
  have hlog := Real.strictMonoOn_log.monotoneOn
    (Set.mem_Ioi.mpr (show 0 < (2 : ℝ)^e by positivity))
    (Set.mem_Ioi.mpr (show 0 < (B : ℝ)^q by positivity)) hcount
  rw [Real.log_pow, Real.log_pow] at hlog
  have he : (e : ℝ) ≤ (q : ℝ) * (Real.log B / Real.log 2) := by
    rw [← mul_div_assoc, le_div_iff₀ (Real.log_pos (by norm_num))]
    exact hlog
  have hek : (k : ℝ)^3 ≤ e := by
    dsimp [e]
    push_cast
    nlinarith [sq_nonneg (k : ℝ)]
  change (n : ℝ) * Real.sqrt n ≤ 512 * (q : ℝ) * (Real.log B / Real.log 2)
  calc
    (n : ℝ) * Real.sqrt n ≤ (64 * (k : ℝ)^2) * (8 * k) :=
      mul_le_mul hn' hsn (Real.sqrt_nonneg _) (by positivity)
    _ = 512 * (k : ℝ)^3 := by ring
    _ ≤ 512 * (e : ℝ) := by gcongr
    _ ≤ 512 * (q : ℝ) * (Real.log B / Real.log 2) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left he (by norm_num)

#print axioms exists_balanced_size
#print axioms ambient_lower_of_count

#print axioms balanced_lower_of_count
end CutQueryComplexity.Cut48.SingleSource.Serial
