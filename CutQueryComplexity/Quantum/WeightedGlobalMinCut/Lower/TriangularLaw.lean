import CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower.TorusFourier
import CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower.HardFamily

set_option autoImplicit false

/-! # The triangular input law of the linear-weight endpoint

The raw window `triZ` is `a_j = min(j+1, M+1-j)` on `0 ≤ j ≤ M`, extended by zero to the cyclic
group. It is `1`-Lipschitz with at most `M + 2` nonzero differences, and its squared norm `triNorm`
is at least `M³ / 64`. The amplitude of each nuisance variable is the normalized window `triAmp`,
of squared norm one, and the **unit shift** `x ↦ x + 1` moves it by at most `128 / M²` in squared
norm (`triAmp_step_le`). Larger shifts can move it much further.
-/

namespace CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower

noncomputable section

/-- The triangular window. -/
def tri (M j : ℕ) : ℕ := if j ≤ M then min (j + 1) (M + 1 - j) else 0

theorem tri_step (M j : ℕ) : tri M j ≤ tri M (j + 1) + 1 ∧ tri M (j + 1) ≤ tri M j + 1 := by
  unfold tri
  split_ifs <;> (try simp only [Nat.min_def]) <;> (try split_ifs) <;> omega

theorem tri_zero (M : ℕ) : tri M 0 = 1 := by
  simp [tri]

theorem tri_of_gt {M j : ℕ} (h : M < j) : tri M j = 0 := by
  simp [tri, not_le.mpr h]

theorem le_tri {M j t : ℕ} (ht : t = M / 4) (h₁ : t ≤ j) (h₂ : j ≤ 3 * t) : t + 1 ≤ tri M j := by
  have hj : j ≤ M := by omega
  simp only [tri, hj, ite_true, Nat.min_def]
  split_ifs <;> omega

variable {q : ℕ} [NeZero q]

/-- The window on the cyclic group. -/
def triZ (M : ℕ) (x : ZMod q) : ℝ := tri M x.val

/-- Its squared norm. -/
def triNorm (q : ℕ) [NeZero q] (M : ℕ) : ℝ := ∑ x : ZMod q, triZ M x ^ 2

/-- The normalized amplitude. -/
def triAmp (M : ℕ) (x : ZMod q) : ℝ := triZ M x / Real.sqrt (triNorm q M)

theorem triNorm_ge {M : ℕ} (hM : 1 ≤ M) (hq : M + 2 ≤ q) :
    (M : ℝ) ^ 3 / 64 ≤ triNorm q M := by
  set t := M / 4 with ht
  have hinj : Set.InjOn (fun j : ℕ => (j : ZMod q)) (Finset.Icc t (3 * t) : Finset ℕ) := by
    intro a ha b hb hab
    have ha' := Finset.mem_Icc.mp ha
    have hb' := Finset.mem_Icc.mp hb
    have := congrArg ZMod.val hab
    simp only at this
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
  have hsum : ∑ j ∈ Finset.Icc t (3 * t), ((t : ℝ) + 1) ^ 2 ≤ triNorm q M := by
    calc ∑ j ∈ Finset.Icc t (3 * t), ((t : ℝ) + 1) ^ 2
        ≤ ∑ j ∈ Finset.Icc t (3 * t), triZ M (j : ZMod q) ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' := Finset.mem_Icc.mp hj
          have hval : ((j : ZMod q)).val = j := ZMod.val_natCast_of_lt (by omega)
          have h := le_tri ht hj'.1 hj'.2
          have h' : (t : ℝ) + 1 ≤ tri M j := by exact_mod_cast h
          simp only [triZ, hval]
          exact pow_le_pow_left₀ (by positivity) h' 2
      _ = ∑ x ∈ (Finset.Icc t (3 * t)).image (fun j : ℕ => (j : ZMod q)), triZ M x ^ 2 :=
          (Finset.sum_image (f := fun x : ZMod q => triZ M x ^ 2) hinj).symm
      _ ≤ triNorm q M :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
  have hcard : ∑ j ∈ Finset.Icc t (3 * t), ((t : ℝ) + 1) ^ 2 =
      (2 * (t : ℝ) + 1) * ((t : ℝ) + 1) ^ 2 := by
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have : 3 * t + 1 - t = 2 * t + 1 := by omega
    rw [this]
    push_cast
    ring
  rw [hcard] at hsum
  have h₁ : (M : ℝ) / 4 ≤ (t : ℝ) + 1 := by
    have : M ≤ 4 * t + 4 := by omega
    have h' : (M : ℝ) ≤ 4 * t + 4 := by exact_mod_cast this
    linarith
  have h₂ : (M : ℝ) / 4 ≤ 2 * (t : ℝ) + 1 := by
    have : M ≤ 8 * t + 4 := by omega
    have h' : (M : ℝ) ≤ 8 * t + 4 := by exact_mod_cast this
    linarith
  have hM0 : (0 : ℝ) ≤ (M : ℝ) / 4 := by positivity
  have hsq : ((M : ℝ) / 4) ^ 2 ≤ ((t : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hM0 h₁ 2
  calc (M : ℝ) ^ 3 / 64 = (M / 4) * (M / 4) ^ 2 := by ring
    _ ≤ (2 * (t : ℝ) + 1) * ((t : ℝ) + 1) ^ 2 :=
        mul_le_mul h₂ hsq (by positivity) (by positivity)
    _ ≤ triNorm q M := hsum

theorem triZ_step_le {M : ℕ} (hq : M + 2 ≤ q) (x : ZMod q) :
    (triZ M x - triZ M (x + 1)) ^ 2 ≤ if x.val ≤ M ∨ x.val + 1 = q then 1 else 0 := by
  have hq1 : 1 < q := by omega
  have : Fact (1 < q) := ⟨hq1⟩
  have hlt : x.val < q := ZMod.val_lt x
  have hval : (x + 1).val = (x.val + 1) % q := by
    rw [ZMod.val_add, ZMod.val_one]
  by_cases hwrap : x.val + 1 = q
  · have h0 : (x + 1).val = 0 := by rw [hval, hwrap, Nat.mod_self]
    have hgt : M < x.val := by omega
    simp only [triZ, h0, tri_of_gt hgt, tri_zero, hwrap, or_true, ite_true]
    norm_num
  · have hsucc : (x + 1).val = x.val + 1 := by
      rw [hval, Nat.mod_eq_of_lt (by omega)]
    simp only [triZ, hsucc, hwrap, or_false]
    by_cases hle : x.val ≤ M
    · obtain ⟨h₁, h₂⟩ := tri_step M x.val
      have h₁' : (tri M x.val : ℝ) ≤ tri M (x.val + 1) + 1 := by exact_mod_cast h₁
      have h₂' : (tri M (x.val + 1) : ℝ) ≤ tri M x.val + 1 := by exact_mod_cast h₂
      simp only [hle, ite_true]
      nlinarith
    · have hgt : M < x.val := not_le.mp hle
      simp [tri_of_gt hgt, tri_of_gt (show M < x.val + 1 by omega), hle]

theorem sum_triZ_step_le {M : ℕ} (hq : M + 2 ≤ q) :
    ∑ x : ZMod q, (triZ M x - triZ M (x + 1)) ^ 2 ≤ (M : ℝ) + 2 := by
  have hcard : (Finset.univ.filter fun x : ZMod q => x.val ≤ M ∨ x.val + 1 = q).card ≤ M + 2 := by
    have hsub : (Finset.univ.filter fun x : ZMod q => x.val ≤ M ∨ x.val + 1 = q).card ≤
        (Finset.range (M + 1) ∪ {q - 1}).card := by
      refine Finset.card_le_card_of_injOn ZMod.val ?_ ?_
      · intro x hx
        have hx' := (Finset.mem_filter.mp hx).2
        simp only [Finset.coe_union, Finset.coe_range, Finset.coe_singleton, Set.mem_union,
          Set.mem_Iio, Set.mem_singleton_iff]
        omega
      · intro a _ b _ h
        exact ZMod.val_injective q h
    refine hsub.trans ((Finset.card_union_le _ _).trans ?_)
    simp
  calc ∑ x : ZMod q, (triZ M x - triZ M (x + 1)) ^ 2
      ≤ ∑ x : ZMod q, (if x.val ≤ M ∨ x.val + 1 = q then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun x _ => triZ_step_le hq x
    _ = ((Finset.univ.filter fun x : ZMod q => x.val ≤ M ∨ x.val + 1 = q).card : ℝ) := by
        simp
    _ ≤ (M : ℝ) + 2 := by exact_mod_cast hcard

theorem triNorm_pos {M : ℕ} (hM : 1 ≤ M) (hq : M + 2 ≤ q) : 0 < triNorm q M := by
  have h := triNorm_ge (q := q) hM hq
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have : (0 : ℝ) < (M : ℝ) ^ 3 / 64 := by positivity
  linarith

theorem sum_triAmp_sq {M : ℕ} (hM : 1 ≤ M) (hq : M + 2 ≤ q) :
    ∑ x : ZMod q, triAmp M x ^ 2 = 1 := by
  have hpos := triNorm_pos (q := q) hM hq
  simp only [triAmp, div_pow, Real.sq_sqrt hpos.le, ← Finset.sum_div]
  exact div_self hpos.ne'

/-- **The unit shift `x ↦ x + 1` moves the normalized amplitude by at most `128 / M²`** in squared
norm. -/
theorem triAmp_step_le {M : ℕ} (hM : 2 ≤ M) (hq : M + 2 ≤ q) :
    ∑ x : ZMod q, (triAmp M x - triAmp M (x + 1)) ^ 2 ≤ 128 / (M : ℝ) ^ 2 := by
  have hM1 : 1 ≤ M := by omega
  have hpos := triNorm_pos (q := q) hM1 hq
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have e : ∀ x : ZMod q, (triAmp M x - triAmp M (x + 1)) ^ 2 =
      (triZ M x - triZ M (x + 1)) ^ 2 / triNorm q M := by
    intro x
    simp only [triAmp]
    rw [← sub_div, div_pow, Real.sq_sqrt hpos.le]
  simp only [e, ← Finset.sum_div]
  rw [div_le_div_iff₀ hpos (by positivity)]
  have h₁ := sum_triZ_step_le (q := q) (M := M) hq
  have h₂ := triNorm_ge (q := q) hM1 hq
  have hS0 : 0 ≤ ∑ x : ZMod q, (triZ M x - triZ M (x + 1)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => by positivity
  calc (∑ x : ZMod q, (triZ M x - triZ M (x + 1)) ^ 2) * (M : ℝ) ^ 2
      ≤ ((M : ℝ) + 2) * (M : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ ≤ 2 * (M : ℝ) * (M : ℝ) ^ 2 := by
        apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 128 * ((M : ℝ) ^ 3 / 64) := by ring
    _ ≤ 128 * triNorm q M := by linarith

theorem triAmp_eq_zero {M : ℕ} {x : ZMod q} (h : M < x.val) : triAmp M x = 0 := by
  simp [triAmp, triZ, tri_of_gt h]

end

end CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower
