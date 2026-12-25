import CutQueryComplexity.Quantum.GraphLearning.Degree
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum

/-! # Numerical maximum-degree query bound

Writing s = min(2d,n), the budget is at most
18 (clog₂(n+1) + s (clog₂(n/s+1)+2)), for s>0, and zero for s=0.
This is O(d log(en/d)) for 1 ≤ d ≤ n; the expression uses only natural
numbers and remains valid even for d>n.
-/
set_option autoImplicit false
namespace CutQueryComplexity.Quantum.GraphLearning
noncomputable section
open Finset

theorem degreeTests_card_le (n d : ℕ) :
    (degreeTests n d).card ≤ n * ∑ j ∈ range (min (2 * d) n + 1), n.choose j := by
  classical
  let s := min (2 * d) n
  let F := (range (s + 1)).biUnion (fun j => (univ : Finset (Fin n)).powersetCard j)
  have hsub : degreeTests n d ⊆ (univ : Finset (Fin n)) ×ˢ F := by
    intro q hq
    have h := (mem_filter.mp hq).2
    have hs : q.2.card ≤ s := le_min h.2.2 (card_finset_fin_le _)
    refine mem_product.mpr ⟨mem_univ _, mem_biUnion.mpr ?_⟩
    exact ⟨q.2.card, mem_range.mpr (by omega), mem_powersetCard.mpr ⟨subset_univ _, rfl⟩⟩
  have hF : F.card ≤ ∑ j ∈ range (s + 1), n.choose j := by
    calc
      _ ≤ ∑ j ∈ range (s + 1), ((univ : Finset (Fin n)).powersetCard j).card := card_biUnion_le
      _ = _ := by simp [card_powersetCard]
  calc
    _ ≤ ((univ : Finset (Fin n)) ×ˢ F).card := card_le_card hsub
    _ = n * F.card := by simp
    _ ≤ _ := Nat.mul_le_mul_left _ hF

theorem small_binomial_sum_le (n s a : ℕ) (hs : s ≤ n) (ha : 0 < a)
    (hna : n ≤ a * s) :
    (∑ j ∈ range (s + 1), n.choose j) ≤ (4 * a) ^ s := by
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hnaR : (n : ℝ) ≤ (a : ℝ) * s := by exact_mod_cast hna
  have hbin : (∑ j ∈ range (n + 1), (n.choose j : ℝ) * (1 / (a : ℝ)) ^ j) =
      (1 / (a : ℝ) + 1) ^ n := by
    rw [add_pow]
    apply sum_congr rfl
    intro j _
    ring
  have hsum : (∑ j ∈ range (s + 1), (n.choose j : ℝ)) ≤
      (a : ℝ) ^ s * (1 / (a : ℝ) + 1) ^ n := by
    rw [← hbin, mul_sum]
    calc
      _ ≤ ∑ j ∈ range (s + 1), (a : ℝ) ^ s * ((n.choose j : ℝ) * (1 / (a : ℝ)) ^ j) := by
        apply sum_le_sum
        intro j hj
        have hjs : j ≤ s := by have := mem_range.mp hj; omega
        have hp := pow_le_pow_right₀ haR hjs
        have hmul := mul_le_mul_of_nonneg_right hp
          (show 0 ≤ (n.choose j : ℝ) * (1 / (a : ℝ)) ^ j by positivity)
        calc
          _ = (a : ℝ) ^ j * ((n.choose j : ℝ) * (1 / (a : ℝ)) ^ j) := by
            rw [div_pow, one_pow]
            field_simp
          _ ≤ _ := hmul
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (range_mono (Nat.add_le_add_right hs 1)) (fun _ _ _ => by positivity)
  have hexp : (1 / (a : ℝ) + 1) ^ n ≤ (4 : ℝ) ^ s := by
    calc
      _ ≤ Real.exp (1 / (a : ℝ)) ^ n :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
      _ = Real.exp ((n : ℝ) * (1 / (a : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (s : ℝ) := by
        apply Real.exp_le_exp.mpr
        rw [mul_one_div, div_le_iff₀ ha0]
        linarith
      _ = Real.exp 1 ^ s := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (Real.exp_one_lt_three.le.trans (by norm_num)) _
  have hfinal := hsum.trans (mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ (a : ℝ) ^ s))
  rw [← mul_pow, mul_comm (a : ℝ)] at hfinal
  exact_mod_cast hfinal

theorem degreeBudget_zero_of_min_eq_zero (n d : ℕ) (h : min (2 * d) n = 0) :
    degreeBudget n d = 0 := by
  have ht : degreeTests n d = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    have hh := (mem_filter.mp hq).2
    have hc := le_min hh.2.2 (card_finset_fin_le q.2)
    rw [h] at hc
    have := hh.1.card_pos
    omega
  simp [degreeBudget, ht]

theorem degreeBudget_le (n d : ℕ) (hs : 0 < min (2 * d) n) :
    degreeBudget n d ≤ 18 * (Nat.clog 2 (n + 1) +
      min (2 * d) n * (Nat.clog 2 (n / min (2 * d) n + 1) + 2)) := by
  let s := min (2 * d) n
  let a := n / s + 1
  have hs' : 0 < s := hs
  have hna : n ≤ a * s := by
    have hmod := Nat.mod_lt n hs'
    have hdiv := Nat.mod_add_div n s
    dsimp [a]
    nlinarith
  have ha : 0 < a := Nat.succ_pos _
  have hbin := small_binomial_sum_le n s a (min_le_right _ _) ha hna
  have hc : (degreeTests n d).card ≤ n * (4 * a) ^ s :=
    (degreeTests_card_le n d).trans (Nat.mul_le_mul_left _ hbin)
  have he : (degreeTests n d).card + 1 ≤ (n + 1) * (4 * a) ^ s := by
    have hp : 1 ≤ (4 * a) ^ s := one_le_pow₀ (Nat.succ_le_of_lt (Nat.mul_pos (by decide) ha))
    rw [Nat.add_mul, one_mul]
    omega
  have hpow : (4 * a) ^ s ≤ 2 ^ (s * (Nat.clog 2 a + 2)) := by
    have ha := Nat.le_pow_clog (by decide : 1 < 2) a
    rw [Nat.mul_comm s, pow_mul]
    apply Nat.pow_le_pow_left
    calc
      _ ≤ 4 * 2 ^ Nat.clog 2 a := Nat.mul_le_mul_left _ ha
      _ = _ := by rw [pow_add]; omega
  have hn := Nat.le_pow_clog (by decide : 1 < 2) (n + 1)
  have hfull := he.trans (Nat.mul_le_mul hn hpow)
  rw [← pow_add] at hfull
  have hb := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hfull
  unfold degreeBudget
  exact Nat.mul_le_mul_left _ hb

/-- The numerical upper and lower degree bounds use the same integer scale. -/
theorem degreeBudget_le_order (n d : ℕ) (hd : 0 < d) (hdn : d ≤ n) :
    degreeBudget n d ≤ 144 * (d * (Nat.log 2 (n/d)+1)) := by
  let s := min (2*d) n
  let b := n/d
  let L := Nat.log 2 b
  have hs : 0 < s := lt_min (by omega) (by omega)
  have hds : d ≤ s := le_min (by omega) hdn
  have hb : b+1 ≤ 2^(L+1) := Nat.lt_pow_succ_log_self (by decide) b
  have hns : n/s ≤ b := Nat.div_le_div_left hds hd
  have hclog : Nat.clog 2 (n/s+1) ≤ L+1 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr ((Nat.add_le_add_right hns 1).trans hb)
  have hnd : n+1 ≤ d*(b+1) := by
    have h := Nat.mod_add_div n d
    have hmod := Nat.mod_lt n hd
    change n%d+d*b=n at h
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hd2 : d ≤ 2^d := (Nat.lt_pow_self (by decide : 1 < 2)).le
  have hclog' : Nat.clog 2 (n+1) ≤ d+(L+1) := by
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    rw [pow_add]
    exact hnd.trans (Nat.mul_le_mul hd2 hb)
  have h0 := degreeBudget_le n d hs
  change degreeBudget n d ≤ 18 * (Nat.clog 2 (n+1)+s*(Nat.clog 2 (n/s+1)+2)) at h0
  have h1 := Nat.mul_le_mul (min_le_left (2*d) n) (Nat.add_le_add_right hclog 2)
  have h2 : d+(L+1)+2*d*(L+1+2) ≤ 8*(d*(L+1)) := by
    have hL : L+1 ≤ d*(L+1) := (Nat.one_mul _).symm.le.trans
      (Nat.mul_le_mul_right _ hd)
    nlinarith
  exact h0.trans ((Nat.mul_le_mul_left _ (Nat.add_le_add hclog' h1)).trans
    (by nlinarith [h2]))

#print axioms degreeBudget_le

end
end CutQueryComplexity.Quantum.GraphLearning
