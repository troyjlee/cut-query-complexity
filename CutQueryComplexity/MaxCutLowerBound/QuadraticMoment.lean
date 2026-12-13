import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum

/-! # An even moment for quadratic polynomials on the sign cube

For independent uniform signs `σ(z₁), …, σ(zₙ)` and
`F = a + ∑ᵢ bᵢ σ(zᵢ) + ∑_{i<j} d_{ij} σ(zᵢ) σ(zⱼ)`, and every `k ≥ 1`,

  `∑_z F(z)^(2k) ≤ 2ⁿ (a² + (2k-1) ∑ᵢ bᵢ² + (2k-1)² ∑_{i<j} d_{ij}²)^k`

(`sum_quad_pow_le`). This is the degree-two case of the Bonami–Beckner inequality
`‖F‖_{2k} ≤ (2k-1) ‖F‖₂` (O'Donnell, *Analysis of Boolean Functions*, Lecture 16, Corollary 1.3),
proved here from scratch:

1. the two-point inequality `(x+y)^(2k) + (x-y)^(2k) ≤ 2 (x² + (2k-1) y²)^k`
   (`two_point`), from `C(2k, 2j) ≤ C(k, j) (2k-1)^j` (`choose_two_mul_le`);
2. induction on `n`: split off the first sign, `F = A + σ(z₀) B` with `A` quadratic and `B`
   affine, apply the two-point inequality pointwise and Minkowski's inequality in `L^k`
   (`sum_add_pow_le`) to `A²` and `(2k-1) B²`.

The sums are unnormalized: `2ⁿ` is the number of sign vectors.
-/

set_option autoImplicit false

namespace CutQueryComplexity.MaxCutLowerBound

open Finset

/-- The sign of a bit: `true ↦ 1`, `false ↦ -1`. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem sgn_true : sgn true = 1 := rfl
@[simp] theorem sgn_false : sgn false = -1 := rfl

theorem sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> norm_num [sgn]

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> norm_num [sgn]

/-- A polynomial of degree at most two in the signs: `a + ∑ bᵢ σᵢ + ∑_{i<j} d_{ij} σᵢ σⱼ`. -/
def quad {n : ℕ} (a : ℝ) (b : Fin n → ℝ) (d : Fin n → Fin n → ℝ) (z : Fin n → Bool) : ℝ :=
  a + ∑ i, b i * sgn (z i) + ∑ i, ∑ j, if i < j then d i j * (sgn (z i) * sgn (z j)) else 0

/-- The weighted coefficient mass `a² + (2k-1) ∑ bᵢ² + (2k-1)² ∑_{i<j} d_{ij}²`. -/
def coeffMass {n : ℕ} (k : ℕ) (a : ℝ) (b : Fin n → ℝ) (d : Fin n → Fin n → ℝ) : ℝ :=
  a ^ 2 + (2 * k - 1) * ∑ i, b i ^ 2 +
    (2 * k - 1) ^ 2 * ∑ i, ∑ j, if i < j then d i j ^ 2 else 0

theorem coeffMass_nonneg {n : ℕ} {k : ℕ} (hk : 1 ≤ k) (a : ℝ) (b : Fin n → ℝ)
    (d : Fin n → Fin n → ℝ) : 0 ≤ coeffMass k a b d := by
  have hc : (0 : ℝ) ≤ 2 * k - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  unfold coeffMass
  have h1 : 0 ≤ ∑ i, b i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have h2 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, if i < j then d i j ^ 2 else 0 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => by split_ifs <;> positivity
  positivity

/-! ## The two-point inequality -/

/-- `C(2k, 2j) ≤ C(k, j) (2k-1)^j` for `j ≤ k`. -/
theorem choose_two_mul_le (k : ℕ) :
    ∀ j, j ≤ k → ((2 * k).choose (2 * j) : ℝ) ≤ (k.choose j : ℝ) * (2 * k - 1) ^ j
  | 0, _ => by simp
  | j + 1, hj => by
    have ih := choose_two_mul_le k j (by omega)
    obtain ⟨m, rfl⟩ : ∃ m, k = j + 1 + m := ⟨k - (j + 1), by omega⟩
    have e1 := Nat.choose_succ_right_eq (2 * (j + 1 + m)) (2 * j + 1)
    have e2 := Nat.choose_succ_right_eq (2 * (j + 1 + m)) (2 * j)
    have e3 := Nat.choose_succ_right_eq (j + 1 + m) j
    rw [show 2 * (j + 1 + m) - (2 * j + 1) = 2 * m + 1 by omega] at e1
    rw [show 2 * (j + 1 + m) - 2 * j = 2 * m + 2 by omega] at e2
    rw [show j + 1 + m - j = m + 1 by omega] at e3
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
    set A : ℝ := ((2 * (j + 1 + m)).choose (2 * j + 1 + 1) : ℝ)
    set B : ℝ := ((2 * (j + 1 + m)).choose (2 * j + 1) : ℝ)
    set C0 : ℝ := ((2 * (j + 1 + m)).choose (2 * j) : ℝ)
    set D : ℝ := ((j + 1 + m).choose (j + 1) : ℝ)
    set E : ℝ := ((j + 1 + m).choose j : ℝ)
    have e1' : A * (2 * j + 2) = B * (2 * m + 1) := by
      have := congrArg (fun t : ℕ => (t : ℝ)) e1
      push_cast at this
      simp only [A, B]; linarith
    have e2' : B * (2 * j + 1) = C0 * (2 * m + 2) := by
      have := congrArg (fun t : ℕ => (t : ℝ)) e2
      push_cast at this
      simp only [B, C0]; linarith
    have e3' : D * (j + 1) = E * (m + 1) := by
      have := congrArg (fun t : ℕ => (t : ℝ)) e3
      push_cast at this
      simp only [D, E]; linarith
    have hc : ((2 : ℝ) * ((j + 1 + m : ℕ) : ℝ) - 1) = 2 * j + 2 * m + 1 := by push_cast; ring
    rw [hc] at ih ⊢
    set c : ℝ := 2 * j + 2 * m + 1
    have hE : 0 ≤ E := by positivity
    have hcj : 0 ≤ c ^ j := by positivity
    have hcpos : 0 < c := by positivity
    have hpos : (0 : ℝ) < (2 * j + 1) * (2 * j + 2) := by positivity
    -- `A (2j+1)(2j+2) = C0 (2m+2)(2m+1) ≤ E c^j (2m+2)(2m+1) ≤ D c^(j+1) (2j+1)(2j+2)`.
    have hA : A * ((2 * j + 1) * (2 * j + 2)) = C0 * (2 * m + 2) * (2 * m + 1) := by
      calc A * ((2 * j + 1) * (2 * j + 2)) = (A * (2 * j + 2)) * (2 * j + 1) := by ring
        _ = (B * (2 * j + 1)) * (2 * m + 1) := by rw [e1']; ring
        _ = C0 * (2 * m + 2) * (2 * m + 1) := by rw [e2']
    have hD : D * c ^ (j + 1) * ((2 * j + 1) * (2 * j + 2)) =
        E * c ^ j * (2 * (m + 1) * ((2 * j + 1) * c)) := by
      calc D * c ^ (j + 1) * ((2 * j + 1) * (2 * j + 2))
          = (D * (j + 1)) * (2 * (2 * j + 1) * c ^ (j + 1)) := by ring
        _ = E * c ^ j * (2 * (m + 1) * ((2 * j + 1) * c)) := by rw [e3']; ring
    have hkey : (2 * (m : ℝ) + 1) ≤ (2 * j + 1) * c := by
      have : (0 : ℝ) ≤ j := by positivity
      simp only [c]; nlinarith
    have hstep : A * ((2 * j + 1) * (2 * j + 2)) ≤
        D * c ^ (j + 1) * ((2 * j + 1) * (2 * j + 2)) := by
      rw [hA, hD]
      have hm : (0 : ℝ) ≤ 2 * m + 2 := by positivity
      have hm1 : (0 : ℝ) ≤ 2 * m + 1 := by positivity
      calc C0 * (2 * m + 2) * (2 * m + 1) ≤ E * c ^ j * (2 * m + 2) * (2 * m + 1) := by
            gcongr
        _ = E * c ^ j * (2 * (m + 1) * (2 * m + 1)) := by ring
        _ ≤ E * c ^ j * (2 * (m + 1) * ((2 * j + 1) * c)) := by
            gcongr
    exact le_of_mul_le_mul_right hstep hpos

/-- Split a sum over `range (2k+1)` into its even and odd terms. -/
theorem sum_range_even_odd (g : ℕ → ℝ) (k : ℕ) :
    ∑ m ∈ range (2 * k + 1), g m =
      ∑ j ∈ range (k + 1), g (2 * j) + ∑ j ∈ range k, g (2 * j + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, sum_range_succ g (2 * k + 1 + 1),
      sum_range_succ g (2 * k + 1), ih, sum_range_succ (fun j => g (2 * j)) (k + 1),
      sum_range_succ (fun j => g (2 * j + 1)) k, show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
    ring

/-- **Two-point inequality.** `(x+y)^(2k) + (x-y)^(2k) ≤ 2 (x² + (2k-1) y²)^k` for `k ≥ 1`. -/
theorem two_point {k : ℕ} (hk : 1 ≤ k) (x y : ℝ) :
    (x + y) ^ (2 * k) + (x - y) ^ (2 * k) ≤ 2 * (x ^ 2 + (2 * k - 1) * y ^ 2) ^ k := by
  have hc : (0 : ℝ) ≤ 2 * k - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  -- Expand both sides by the binomial theorem in powers of `y`.
  have hL : (x + y) ^ (2 * k) + (x - y) ^ (2 * k) =
      ∑ m ∈ range (2 * k + 1), (y ^ m + (-y) ^ m) * x ^ (2 * k - m) * ((2 * k).choose m : ℝ) := by
    rw [show x + y = y + x by ring, show x - y = -y + x by ring, add_pow, add_pow,
      ← sum_add_distrib]
    exact sum_congr rfl fun m _ => by ring
  have hR : (x ^ 2 + (2 * k - 1) * y ^ 2) ^ k =
      ∑ j ∈ range (k + 1), ((2 * k - 1) * y ^ 2) ^ j * (x ^ 2) ^ (k - j) * (k.choose j : ℝ) := by
    rw [add_comm, add_pow]
  rw [hL, hR, sum_range_even_odd, mul_sum]
  have hodd : ∑ j ∈ range k, (y ^ (2 * j + 1) + (-y) ^ (2 * j + 1)) * x ^ (2 * k - (2 * j + 1)) *
      ((2 * k).choose (2 * j + 1) : ℝ) = 0 :=
    sum_eq_zero fun j _ => by rw [Odd.neg_pow ⟨j, rfl⟩]; ring
  rw [hodd, add_zero]
  apply sum_le_sum
  intro j hj
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [Even.neg_pow ⟨j, by ring⟩, show 2 * k - 2 * j = 2 * (k - j) by omega]
  have hxy : 0 ≤ (y ^ 2) ^ j * (x ^ 2) ^ (k - j) := by positivity
  have hb := choose_two_mul_le k j hjk
  calc (y ^ (2 * j) + y ^ (2 * j)) * x ^ (2 * (k - j)) * ((2 * k).choose (2 * j) : ℝ)
      = 2 * ((y ^ 2) ^ j * (x ^ 2) ^ (k - j)) * ((2 * k).choose (2 * j) : ℝ) := by
        rw [pow_mul, pow_mul]; ring
    _ ≤ 2 * ((y ^ 2) ^ j * (x ^ 2) ^ (k - j)) * ((k.choose j : ℝ) * (2 * k - 1) ^ j) := by
        gcongr
    _ = 2 * (((2 * k - 1) * y ^ 2) ^ j * (x ^ 2) ^ (k - j) * (k.choose j : ℝ)) := by
        rw [mul_pow]; ring

/-! ## Minkowski in `L^k` -/

/-- Minkowski's inequality for `k`-th powers of nonnegative functions. -/
theorem sum_add_pow_le {ι : Type*} (s : Finset ι) (X Y : ι → ℝ) (hX : ∀ i ∈ s, 0 ≤ X i)
    (hY : ∀ i ∈ s, 0 ≤ Y i) {k : ℕ} (hk : 1 ≤ k) {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hXU : ∑ i ∈ s, X i ^ k ≤ U ^ k) (hYV : ∑ i ∈ s, Y i ^ k ≤ V ^ k) :
    ∑ i ∈ s, (X i + Y i) ^ k ≤ (U + V) ^ k := by
  have hk0 : k ≠ 0 := by omega
  have hp : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hm := Real.Lp_add_le_of_nonneg (s := s) (f := X) (g := Y) hp hX hY
  simp only [Real.rpow_natCast, one_div] at hm
  have hpow : ∀ (Z : ι → ℝ) (W : ℝ), (∀ i ∈ s, 0 ≤ Z i) → 0 ≤ W → ∑ i ∈ s, Z i ^ k ≤ W ^ k →
      (∑ i ∈ s, Z i ^ k) ^ ((k : ℝ)⁻¹) ≤ W := by
    intro Z W hZ hW h
    calc (∑ i ∈ s, Z i ^ k) ^ ((k : ℝ)⁻¹) ≤ (W ^ k) ^ ((k : ℝ)⁻¹) :=
          Real.rpow_le_rpow (sum_nonneg fun i hi => pow_nonneg (hZ i hi) k) h (by positivity)
      _ = W := Real.pow_rpow_inv_natCast hW hk0
  have hsum : (∑ i ∈ s, (X i + Y i) ^ k) ^ ((k : ℝ)⁻¹) ≤ U + V :=
    hm.trans (add_le_add (hpow X U hX hU hXU) (hpow Y V hY hV hYV))
  have hS : 0 ≤ ∑ i ∈ s, (X i + Y i) ^ k :=
    sum_nonneg fun i hi => pow_nonneg (add_nonneg (hX i hi) (hY i hi)) k
  calc ∑ i ∈ s, (X i + Y i) ^ k
      = ((∑ i ∈ s, (X i + Y i) ^ k) ^ ((k : ℝ)⁻¹)) ^ k :=
        (Real.rpow_inv_natCast_pow hS hk0).symm
    _ ≤ (U + V) ^ k := pow_le_pow_left₀ (by positivity) hsum k

/-! ## Splitting off the first sign -/

theorem sum_cons_bool {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    ∑ z, f z = ∑ z' : Fin n → Bool, (f (Fin.cons true z') + f (Fin.cons false z')) := by
  rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    ← sum_add_distrib]
  rfl

theorem quad_cons {n : ℕ} (a : ℝ) (b : Fin (n + 1) → ℝ) (d : Fin (n + 1) → Fin (n + 1) → ℝ)
    (t : Bool) (z' : Fin n → Bool) :
    quad a b d (Fin.cons t z') =
      quad a (fun i => b i.succ) (fun i j => d i.succ j.succ) z' +
        sgn t * quad (b 0) (fun j => d 0 j.succ) (fun _ _ => 0) z' := by
  simp only [quad, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.succ_pos, Fin.succ_lt_succ_iff, Fin.not_lt_zero, ite_true, ite_false, zero_add,
    zero_mul, ite_self, sum_const_zero, add_zero]
  rw [mul_add, mul_sum]
  have : ∑ j : Fin n, d 0 j.succ * (sgn t * sgn (z' j)) =
      ∑ j : Fin n, sgn t * (d 0 j.succ * sgn (z' j)) := sum_congr rfl fun j _ => by ring
  rw [this]
  ring

theorem coeffMass_succ {n : ℕ} (k : ℕ) (a : ℝ) (b : Fin (n + 1) → ℝ)
    (d : Fin (n + 1) → Fin (n + 1) → ℝ) :
    coeffMass k a b d =
      coeffMass k a (fun i => b i.succ) (fun i j => d i.succ j.succ) +
        (2 * k - 1) * coeffMass k (b 0) (fun j => d 0 j.succ) (fun _ _ => 0) := by
  simp only [coeffMass, Fin.sum_univ_succ, Fin.succ_pos,
    Fin.succ_lt_succ_iff, Fin.not_lt_zero, ite_true, ite_false, zero_add, ite_self,
    sum_const_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero]
  ring

/-! ## The even-moment inequality -/

/-- **Even-moment inequality** for degree-two sign polynomials:
`∑_z F(z)^(2k) ≤ 2ⁿ (a² + (2k-1) ∑ bᵢ² + (2k-1)² ∑_{i<j} d_{ij}²)^k` for `k ≥ 1`. -/
theorem sum_quad_pow_le {k : ℕ} (hk : 1 ≤ k) :
    ∀ (n : ℕ) (a : ℝ) (b : Fin n → ℝ) (d : Fin n → Fin n → ℝ),
      ∑ z : Fin n → Bool, quad a b d z ^ (2 * k) ≤ (2 : ℝ) ^ n * coeffMass k a b d ^ k
  | 0, a, b, d => by
    simp [quad, coeffMass, pow_mul]
  | n + 1, a, b, d => by
    have hk0 : k ≠ 0 := by omega
    set b' : Fin n → ℝ := fun i => b i.succ
    set d' : Fin n → Fin n → ℝ := fun i j => d i.succ j.succ
    set b0 : Fin n → ℝ := fun j => d 0 j.succ
    set A : (Fin n → Bool) → ℝ := quad a b' d'
    set B : (Fin n → Bool) → ℝ := quad (b 0) b0 (fun _ _ => 0)
    have hc : (1 : ℝ) ≤ 2 * k - 1 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hMA := coeffMass_nonneg hk a b' d'
    have hMB := coeffMass_nonneg hk (b 0) b0 (fun _ _ => 0)
    set MA := coeffMass k a b' d'
    set MB := coeffMass k (b 0) b0 (fun _ _ => 0)
    -- `α = (2ⁿ)^(1/k)`, so that `αᵏ = 2ⁿ`.
    set α : ℝ := ((2 : ℝ) ^ n) ^ ((k : ℝ)⁻¹)
    have hα0 : 0 ≤ α := by positivity
    have hαk : α ^ k = (2 : ℝ) ^ n := Real.rpow_inv_natCast_pow (by positivity) hk0
    -- The two-point inequality, pointwise.
    have h1 : ∑ z : Fin (n + 1) → Bool, quad a b d z ^ (2 * k) ≤
        2 * ∑ z' : Fin n → Bool, (A z' ^ 2 + (2 * k - 1) * B z' ^ 2) ^ k := by
      rw [sum_cons_bool, mul_sum]
      apply sum_le_sum
      intro z' _
      rw [quad_cons, quad_cons, sgn_true, sgn_false, one_mul, neg_one_mul, ← sub_eq_add_neg]
      exact two_point hk _ _
    -- Minkowski, with the induction hypotheses for `A` and `B`.
    have h2 : ∑ z' : Fin n → Bool, (A z' ^ 2 + (2 * k - 1) * B z' ^ 2) ^ k ≤
        (α * MA + α * ((2 * k - 1) * MB)) ^ k := by
      apply sum_add_pow_le _ _ _ (fun z _ => sq_nonneg _)
        (fun z _ => mul_nonneg (by linarith) (sq_nonneg _)) hk (by positivity) (by positivity)
      · calc ∑ z' : Fin n → Bool, (A z' ^ 2) ^ k = ∑ z' : Fin n → Bool, A z' ^ (2 * k) :=
              sum_congr rfl fun z _ => by rw [pow_mul]
          _ ≤ (2 : ℝ) ^ n * MA ^ k := sum_quad_pow_le hk n a b' d'
          _ = (α * MA) ^ k := by rw [mul_pow, hαk]
      · calc ∑ z' : Fin n → Bool, ((2 * k - 1) * B z' ^ 2) ^ k
            = (2 * k - 1) ^ k * ∑ z' : Fin n → Bool, B z' ^ (2 * k) := by
              rw [mul_sum]; exact sum_congr rfl fun z _ => by rw [mul_pow, pow_mul]
          _ ≤ (2 * k - 1) ^ k * ((2 : ℝ) ^ n * MB ^ k) :=
              mul_le_mul_of_nonneg_left (sum_quad_pow_le hk n (b 0) b0 (fun _ _ => 0))
                (by positivity)
          _ = (α * ((2 * k - 1) * MB)) ^ k := by rw [mul_pow, hαk, mul_pow]; ring
    calc ∑ z : Fin (n + 1) → Bool, quad a b d z ^ (2 * k)
        ≤ 2 * (α * MA + α * ((2 * k - 1) * MB)) ^ k := h1.trans (by linarith)
      _ = (2 : ℝ) ^ (n + 1) * coeffMass k a b d ^ k := by
        rw [coeffMass_succ k a b d, ← mul_add, mul_pow, hαk, pow_succ]
        ring

/-- The homogeneous quadratic case: `∑_z (∑_{i<j} d_{ij} σᵢσⱼ)^(2k) ≤ 2ⁿ ((2k-1)² ∑ d²)^k`. -/
theorem sum_chaos_pow_le {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (d : Fin n → Fin n → ℝ) :
    ∑ z : Fin n → Bool,
        (∑ i, ∑ j, if i < j then d i j * (sgn (z i) * sgn (z j)) else 0) ^ (2 * k) ≤
      (2 : ℝ) ^ n * ((2 * k - 1) ^ 2 * ∑ i, ∑ j, if i < j then d i j ^ 2 else 0) ^ k := by
  have h := sum_quad_pow_le hk n 0 (fun _ => 0) d
  simpa [quad, coeffMass] using h

/-- The second moment of the sign sum: `∑_z (∑ᵢ σᵢ)² ≤ 2ⁿ n`. -/
theorem sum_sign_sum_sq_le (n : ℕ) :
    ∑ z : Fin n → Bool, (∑ i, sgn (z i)) ^ 2 ≤ (2 : ℝ) ^ n * n := by
  have h := sum_quad_pow_le (le_refl 1) n 0 (fun _ => 1) (fun _ _ => 0)
  norm_num [quad, coeffMass] at h
  exact h

end CutQueryComplexity.MaxCutLowerBound
