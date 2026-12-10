import CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower.PairLaw
import CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower.PhaseOracle

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The Fourier law of one uniform copy

The nuisance weight of a pair is a **sum of `k` independent uniform values on `{0, …, L - 1}`**. This
file treats one summand. Its amplitude `uAmp L` is uniform on `{0, …, L - 1} ⊆ ℤ/q`, with transform
`gHat (uAmp L)` and `uF L = |gHat (uAmp L)|`.

The law `uF²` has the moments `E χ(r e) = Σ_x g(x) g(x + r)`, which are at least `1/2` for `2 r ≤ L`.
Comparing the moment at a well-chosen `r` for the law and its translate by `d` gives

  `Σ_e uF(e) uF(e - d) ≤ exp(-min(1, L² |1 - χ(d)|²) / 1152)`   (`uF_affinity`).

The choice of `r` is `exists_pow_ge`: for a unit `z` and `L ≥ 2` there is `1 ≤ r ≤ L / 2` with
`min(1, L² |1 - z|²) ≤ 36 |1 - z^r|²`.
-/

open scoped Matrix
open QuantumQueryComplexity
open CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower

namespace CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower

noncomputable section

/-! ### Powers of a unit -/

/-- For `r |1 - z| ≤ 1` the powers grow linearly: `|1 - z^r| ≥ r |1 - z| / 2`. -/
theorem norm_one_sub_pow_ge {z : ℂ} (hz : ‖z‖ = 1) {r : ℕ} (hr : (r : ℝ) * ‖1 - z‖ ≤ 1) :
    (r : ℝ) * ‖1 - z‖ / 2 ≤ ‖1 - z ^ r‖ := by
  have hfac : 1 - z ^ r = (1 - z) * ∑ j ∈ Finset.range r, z ^ j := by
    have := mul_neg_geom_sum z r
    rw [this]
  have hw0 := norm_nonneg (1 - z)
  have hre : ∀ j ∈ Finset.range r, (1 / 2 : ℝ) ≤ (z ^ j).re := by
    intro j hj
    have hjr : (j : ℝ) ≤ r := by exact_mod_cast (Finset.mem_range.mp hj).le
    have hn : ‖z ^ j‖ = 1 := by rw [norm_pow, hz, one_pow]
    have h₁ : ‖1 - z ^ j‖ ≤ 1 :=
      (norm_one_sub_pow_le hz j).trans ((mul_le_mul_of_nonneg_right hjr hw0).trans hr)
    have h₂ := sq_norm_one_sub hn
    have h₃ := norm_nonneg (1 - z ^ j)
    nlinarith
  have hsum : (r : ℝ) / 2 ≤ ‖∑ j ∈ Finset.range r, z ^ j‖ := by
    calc (r : ℝ) / 2 = ∑ _j ∈ Finset.range r, (1 / 2 : ℝ) := by
          simp
          ring
      _ ≤ ∑ j ∈ Finset.range r, (z ^ j).re := Finset.sum_le_sum hre
      _ = (∑ j ∈ Finset.range r, z ^ j).re := (Complex.re_sum _ _).symm
      _ ≤ ‖∑ j ∈ Finset.range r, z ^ j‖ := Complex.re_le_norm _
  rw [hfac, norm_mul]
  calc (r : ℝ) * ‖1 - z‖ / 2 = ‖1 - z‖ * ((r : ℝ) / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum hw0

/-- **The choice of the moment.** For a unit `z` and `L ≥ 2` there is `1 ≤ r ≤ L / 2` with
`min(1, L² |1 - z|²) ≤ 36 |1 - z^r|²`. -/
theorem exists_pow_ge {z : ℂ} (hz : ‖z‖ = 1) {L : ℕ} (hL : 2 ≤ L) :
    ∃ r : ℕ, 1 ≤ r ∧ 2 * r ≤ L ∧ min 1 ((L : ℝ) ^ 2 * ‖1 - z‖ ^ 2) ≤ 36 * ‖1 - z ^ r‖ ^ 2 := by
  set w := ‖1 - z‖ with hw
  have hw0 : 0 ≤ w := norm_nonneg _
  by_cases hw1 : 1 ≤ w
  · refine ⟨1, le_rfl, by omega, ?_⟩
    rw [pow_one, ← hw]
    calc min 1 ((L : ℝ) ^ 2 * w ^ 2) ≤ 1 := min_le_left _ _
      _ ≤ 36 * w ^ 2 := by nlinarith
  push Not at hw1
  by_cases hwz : w = 0
  · refine ⟨1, le_rfl, by omega, ?_⟩
    rw [hwz]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    calc min (1 : ℝ) 0 ≤ 0 := min_le_right _ _
      _ ≤ _ := by positivity
  have hwp : 0 < w := lt_of_le_of_ne hw0 (Ne.symm hwz)
  have hinv : 1 < 1 / w := by
    rw [lt_div_iff₀ hwp]
    linarith
  set F : ℕ := ⌊1 / w⌋₊ with hF
  have hF1 : 1 ≤ F := Nat.le_floor (by simpa using hinv.le)
  have hFle : (F : ℝ) ≤ 1 / w := Nat.floor_le (by positivity)
  have hFlow : 1 / w < F + 1 := Nat.lt_floor_add_one _
  set r : ℕ := min (L / 2) F with hr
  have hr1 : 1 ≤ r := le_min (by omega) hF1
  have hr2 : 2 * r ≤ L := by
    have : r ≤ L / 2 := min_le_left _ _
    omega
  have hrF : (r : ℝ) ≤ F := by exact_mod_cast min_le_right _ _
  have hrw : (r : ℝ) * w ≤ 1 := by
    calc (r : ℝ) * w ≤ (1 / w) * w := mul_le_mul_of_nonneg_right (hrF.trans hFle) hw0
      _ = 1 := by field_simp
  have hge := norm_one_sub_pow_ge hz (r := r) (by rw [← hw]; exact hrw)
  rw [← hw] at hge
  refine ⟨r, hr1, hr2, ?_⟩
  have hn0 := norm_nonneg (1 - z ^ r)
  have hsq : ((r : ℝ) * w / 2) ^ 2 ≤ ‖1 - z ^ r‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hge 2
  rcases le_total (L / 2) F with hcase | hcase
  · -- `r = ⌊L / 2⌋ ≥ L / 3`
    have hre : r = L / 2 := min_eq_left hcase
    have h3 : L ≤ 3 * r := by omega
    have h3R : (L : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast h3
    have hLw : (L : ℝ) * w ≤ 3 * ((r : ℝ) * w) := by nlinarith
    have hLw0 : 0 ≤ (L : ℝ) * w := by positivity
    have hsq' : ((L : ℝ) * w) ^ 2 ≤ (3 * ((r : ℝ) * w)) ^ 2 := pow_le_pow_left₀ hLw0 hLw 2
    calc min 1 ((L : ℝ) ^ 2 * w ^ 2) ≤ (L : ℝ) ^ 2 * w ^ 2 := min_le_right _ _
      _ = ((L : ℝ) * w) ^ 2 := by ring
      _ ≤ (3 * ((r : ℝ) * w)) ^ 2 := hsq'
      _ = 36 * ((r : ℝ) * w / 2) ^ 2 := by ring
      _ ≤ 36 * ‖1 - z ^ r‖ ^ 2 := by linarith
  · -- `r = ⌊1 / w⌋ ≥ 1 / (2 w)`
    have hre : r = F := min_eq_right hcase
    have hF2 : 1 / w ≤ 2 * (F : ℝ) := by
      have : (1 : ℝ) ≤ F := by exact_mod_cast hF1
      linarith
    have hrw2 : 1 ≤ 2 * ((r : ℝ) * w) := by
      rw [hre]
      calc (1 : ℝ) = (1 / w) * w := by field_simp
        _ ≤ (2 * (F : ℝ)) * w := mul_le_mul_of_nonneg_right hF2 hw0
        _ = 2 * ((F : ℝ) * w) := by ring
    have hq4 : (1 / 4 : ℝ) ≤ (r : ℝ) * w / 2 := by linarith
    have hq16 : (1 / 4 : ℝ) ^ 2 ≤ ((r : ℝ) * w / 2) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hq4 2
    calc min 1 ((L : ℝ) ^ 2 * w ^ 2) ≤ 1 := min_le_left _ _
      _ ≤ 36 * ‖1 - z ^ r‖ ^ 2 := by nlinarith

/-! ### The transform of a one-coordinate amplitude -/

section Hat

variable {q : ℕ} [NeZero q]

/-- The normalized Fourier transform of a real amplitude on `ℤ/q`. -/
def gHat (g : ZMod q → ℝ) (e : ZMod q) : ℂ :=
  (((Real.sqrt q)⁻¹ : ℝ) : ℂ) * ∑ x, (ZMod.stdAddChar (-(e * x)) : ℂ) * (g x : ℂ)

theorem sqrt_inv_mul_self_C : (((Real.sqrt q)⁻¹ : ℝ) : ℂ) * (((Real.sqrt q)⁻¹ : ℝ) : ℂ) =
    (q : ℂ)⁻¹ := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hq]
  push_cast
  rfl

/-- **The moments of the law of the transform.** -/
theorem sum_normSq_gHat_chi (g : ZMod q → ℝ) (r : ZMod q) :
    ∑ e : ZMod q, ((Complex.normSq (gHat g e) : ℝ) : ℂ) * (ZMod.stdAddChar (r * e) : ℂ) =
      ((∑ x, g x * g (x + r) : ℝ) : ℂ) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hpt : ∀ e : ZMod q, ((Complex.normSq (gHat g e) : ℝ) : ℂ) * (ZMod.stdAddChar (r * e) : ℂ) =
      (q : ℂ)⁻¹ * ∑ x, ∑ y, (ZMod.stdAddChar (e * (x - y + r)) : ℂ) * ((g x * g y : ℝ) : ℂ) := by
    intro e
    rw [Complex.normSq_eq_conj_mul_self]
    have hstar : (starRingEnd ℂ) (gHat g e) =
        (((Real.sqrt q)⁻¹ : ℝ) : ℂ) * ∑ x, (ZMod.stdAddChar (e * x) : ℂ) * (g x : ℂ) := by
      simp only [gHat, map_mul, map_sum, Complex.conj_ofReal]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1
      have := star_stdAddChar (-(e * x))
      simpa using this
    rw [hstar]
    simp only [gHat]
    calc _ = ((((Real.sqrt q)⁻¹ : ℝ) : ℂ) * (((Real.sqrt q)⁻¹ : ℝ) : ℂ)) *
          ((∑ x, (ZMod.stdAddChar (e * x) : ℂ) * (g x : ℂ)) *
            (∑ y, (ZMod.stdAddChar (-(e * y)) : ℂ) * (g y : ℂ))) *
              (ZMod.stdAddChar (r * e) : ℂ) := by ring
      _ = _ := by
          rw [sqrt_inv_mul_self_C, Finset.sum_mul_sum, mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          have e₁ : (ZMod.stdAddChar (e * (x - y + r)) : ℂ) =
              ZMod.stdAddChar (e * x) * ZMod.stdAddChar (-(e * y)) * ZMod.stdAddChar (r * e) := by
            rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
            congr 1
            ring
          rw [e₁]
          push_cast
          ring
  simp only [hpt]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ x : ZMod q, ∑ e : ZMod q, ∑ y,
      (ZMod.stdAddChar (e * (x - y + r)) : ℂ) * ((g x * g y : ℝ) : ℂ) =
        (q : ℂ) * ((g x * g (x + r) : ℝ) : ℂ) := by
    intro x
    rw [Finset.sum_comm]
    have horth : ∀ y : ZMod q, ∑ e : ZMod q,
        (ZMod.stdAddChar (e * (x - y + r)) : ℂ) * ((g x * g y : ℝ) : ℂ) =
          if y = x + r then (q : ℂ) * ((g x * g y : ℝ) : ℂ) else 0 := by
      intro y
      rw [← Finset.sum_mul]
      have h := AddChar.sum_mulShift (R := ZMod q) (ψ := (ZMod.stdAddChar : AddChar (ZMod q) ℂ))
        (x - y + r) (ZMod.isPrimitive_stdAddChar q)
      rw [ZMod.card] at h
      rw [h]
      by_cases hy : y = x + r
      · have : x - y + r = 0 := by rw [hy]; ring
        simp [this, hy]
      · have : x - y + r ≠ 0 := by
          intro h0
          apply hy
          linear_combination -h0
        simp [this, hy]
    simp only [horth]
    rw [Finset.sum_ite_eq' Finset.univ (x + r)]
    simp
  simp only [hinner]
  rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hq0, one_mul]
  push_cast
  rfl

/-- **Parseval** for one coordinate. -/
theorem sum_normSq_gHat (g : ZMod q → ℝ) :
    ∑ e : ZMod q, Complex.normSq (gHat g e) = ∑ x, g x ^ 2 := by
  have h := sum_normSq_gHat_chi g 0
  simp only [zero_mul, AddChar.map_zero_eq_one, mul_one, add_zero] at h
  have h' : ((∑ e : ZMod q, Complex.normSq (gHat g e) : ℝ) : ℂ) = ((∑ x, g x * g x : ℝ) : ℂ) := by
    push_cast
    push_cast at h
    exact h
  have := Complex.ofReal_injective h'
  rw [this]
  exact Finset.sum_congr rfl fun x _ => (sq (g x)).symm

/-- The transform of a product amplitude is the product of the transforms. -/
theorem torusF_prodAmp {κ : Type} [Fintype κ] [DecidableEq κ] (g : ZMod q → ℝ)
    (η : κ → ZMod q) :
    torusF (fun U => (prodAmp g U : ℂ)) η = ∏ k, gHat g (η k) := by
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hcard : ((Fintype.card (κ → ZMod q) : ℕ) : ℝ) = (q : ℝ) ^ Fintype.card κ := by
    simp [ZMod.card]
  have hsqrt : Real.sqrt ((Fintype.card (κ → ZMod q) : ℕ) : ℝ) =
      Real.sqrt q ^ Fintype.card κ := by
    rw [hcard, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
      Real.mul_self_sqrt hq0]
  simp only [gHat, torusF, hsqrt]
  rw [Finset.prod_mul_distrib]
  congr 1
  · simp [Finset.card_univ]
  · have hprod := Finset.prod_univ_sum (fun _ : κ => (Finset.univ : Finset (ZMod q)))
      (fun k x => (ZMod.stdAddChar (-(η k * x)) : ℂ) * (g x : ℂ))
    rw [Fintype.piFinset_univ] at hprod
    rw [hprod]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    · simp only [pair]
      rw [← Finset.sum_neg_distrib, stdAddChar_sum]
    · simp only [prodAmp]
      push_cast
      rfl

end Hat

/-! ### One uniform copy -/

section Uniform

variable {q : ℕ} [NeZero q]

/-- The uniform amplitude on `{0, …, L - 1} ⊆ ℤ/q`. -/
def uAmp (L : ℕ) (x : ZMod q) : ℝ := if x.val < L then (Real.sqrt L)⁻¹ else 0

/-- The modulus of its transform: the square root of the law of one torus coordinate. -/
def uF (L : ℕ) (e : ZMod q) : ℝ := ‖gHat (uAmp L) e‖

theorem uAmp_nonneg (L : ℕ) (x : ZMod q) : 0 ≤ uAmp L x := by
  unfold uAmp
  split_ifs
  · positivity
  · exact le_rfl

theorem uF_nonneg (L : ℕ) (e : ZMod q) : 0 ≤ uF L e := norm_nonneg _

theorem uF_sq (L : ℕ) (e : ZMod q) : uF L e ^ 2 = Complex.normSq (gHat (uAmp L) e) :=
  (Complex.normSq_eq_norm_sq _).symm

/-- A sum over `ℤ/q` of a function of the value is a sum over the range. -/
theorem sum_zmod_val (f : ℕ → ℝ) : ∑ x : ZMod q, f x.val = ∑ i ∈ Finset.range q, f i := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact (Equiv.sum_comp (finZ (q := q)) (fun x => f x.val)).symm.trans
    (Finset.sum_congr rfl fun a _ => by simp [finZ, toZ, ZMod.val_natCast_of_lt a.isLt])

/-- The number of residues of value below `m ≤ q`, as a sum. -/
theorem sum_val_lt {m : ℕ} (hm : m ≤ q) (c : ℝ) :
    ∑ x : ZMod q, (if x.val < m then c else 0) = m * c := by
  rw [sum_zmod_val (fun i => if i < m then c else 0), ← Finset.sum_filter]
  have : (Finset.range q).filter (fun i => i < m) = Finset.range m := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this]
  simp

theorem sum_uAmp_sq {L : ℕ} (hL : 1 ≤ L) (hLq : L ≤ q) : ∑ x : ZMod q, uAmp L x ^ 2 = 1 := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hpt : ∀ x : ZMod q, uAmp L x ^ 2 = if x.val < L then (L : ℝ)⁻¹ else 0 := by
    intro x
    unfold uAmp
    split_ifs
    · rw [inv_pow, Real.sq_sqrt hL0.le]
    · simp
  simp only [hpt]
  rw [sum_val_lt hLq]
  field_simp

theorem sum_uF_sq {L : ℕ} (hL : 1 ≤ L) (hLq : L ≤ q) : ∑ e : ZMod q, uF L e ^ 2 = 1 := by
  simp only [uF_sq]
  rw [sum_normSq_gHat, sum_uAmp_sq hL hLq]

/-- The autocorrelation of the uniform amplitude at a lag `r ≤ L / 2` is at least `1/2`. -/
theorem autocorr_ge {L r : ℕ} (hL : 2 ≤ L) (hLq : L ≤ q) (hr : 2 * r ≤ L) :
    (1 / 2 : ℝ) ≤ ∑ x : ZMod q, uAmp L x * uAmp L (x + (r : ZMod q)) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hsq : (Real.sqrt L)⁻¹ * (Real.sqrt L)⁻¹ = (L : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hL0.le]
  have hpt : ∀ x : ZMod q, (if x.val < L - r then (L : ℝ)⁻¹ else 0) ≤
      uAmp L x * uAmp L (x + (r : ZMod q)) := by
    intro x
    split_ifs with hx
    · have hrq : r < q := by omega
      have hval : (x + (r : ZMod q)).val = x.val + r := by
        rw [ZMod.val_add, ZMod.val_natCast_of_lt hrq]
        exact Nat.mod_eq_of_lt (by omega)
      have h₁ : x.val < L := by omega
      have h₂ : (x + (r : ZMod q)).val < L := by omega
      simp only [uAmp, h₁, h₂, ite_true]
      exact hsq.ge
    · exact mul_nonneg (uAmp_nonneg _ _) (uAmp_nonneg _ _)
  have hsum : ∑ x : ZMod q, (if x.val < L - r then (L : ℝ)⁻¹ else 0) =
      ((L - r : ℕ) : ℝ) * (L : ℝ)⁻¹ := sum_val_lt (by omega) _
  have hLr : (L : ℝ) / 2 ≤ ((L - r : ℕ) : ℝ) := by
    have : L ≤ 2 * (L - r) := by omega
    have hc : (L : ℝ) ≤ 2 * ((L - r : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  calc (1 / 2 : ℝ) = (L : ℝ) / 2 * (L : ℝ)⁻¹ := by field_simp
    _ ≤ ((L - r : ℕ) : ℝ) * (L : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right hLr (by positivity)
    _ = _ := hsum.symm
    _ ≤ _ := Finset.sum_le_sum fun x _ => hpt x

/-- **The overlap of the law of one copy with its translate.** For `2 ≤ L ≤ q`:
`Σ_e uF(e) uF(e - d) ≤ exp(-min(1, L² |1 - χ(d)|²) / 1152)`. -/
theorem uF_affinity {L : ℕ} (hL : 2 ≤ L) (hLq : L ≤ q) (d : ZMod q) :
    ∑ e : ZMod q, uF L e * uF L (e - d) ≤
      Real.exp (-min 1 ((L : ℝ) ^ 2 * ‖1 - (ZMod.stdAddChar d : ℂ)‖ ^ 2) / 1152) := by
  obtain ⟨r, -, hr2, hr⟩ := exists_pow_ge (z := (ZMod.stdAddChar d : ℂ)) (norm_stdAddChar d) hL
  have hpow : (ZMod.stdAddChar d : ℂ) ^ r = ZMod.stdAddChar ((r : ZMod q) * d) := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  rw [hpow] at hr
  set s : ZMod q := (r : ZMod q) * d with hs
  have hf := sum_uF_sq (q := q) (by omega : 1 ≤ L) hLq
  have hshift : ∑ e : ZMod q, uF L (e - d) ^ 2 = 1 := by
    rw [← hf]
    exact Equiv.sum_comp (Equiv.subRight d) (fun e => uF L e ^ 2)
  -- the two moments
  set m : ℝ := ∑ x : ZMod q, uAmp L x * uAmp L (x + (r : ZMod q)) with hm
  have hm12 : (1 / 2 : ℝ) ≤ m := autocorr_ge hL hLq hr2
  have hmom₁ : ∑ e : ZMod q, ((uF L e ^ 2 : ℝ) : ℂ) * (ZMod.stdAddChar ((r : ZMod q) * e) : ℂ) =
      (m : ℂ) := by
    simp only [uF_sq]
    exact sum_normSq_gHat_chi _ _
  have hmom₂ : ∑ e : ZMod q, ((uF L (e - d) ^ 2 : ℝ) : ℂ) *
      (ZMod.stdAddChar ((r : ZMod q) * e) : ℂ) = (ZMod.stdAddChar s : ℂ) * (m : ℂ) := by
    rw [← hmom₁, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight d) _ _ fun e => ?_
    simp only [Equiv.subRight_apply]
    have e₁ : (ZMod.stdAddChar ((r : ZMod q) * e) : ℂ) =
        ZMod.stdAddChar s * ZMod.stdAddChar ((r : ZMod q) * (e - d)) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      rw [hs]
      ring
    rw [e₁]
    ring
  have hle := moment_le (fun e : ZMod q => uF L e ^ 2) (fun e => uF L (e - d) ^ 2)
    (fun e => ZMod.stdAddChar ((r : ZMod q) * e)) (fun e => norm_stdAddChar _)
  rw [hmom₁, hmom₂] at hle
  have hnorm : ‖(m : ℂ) - (ZMod.stdAddChar s : ℂ) * (m : ℂ)‖ =
      m * ‖1 - (ZMod.stdAddChar s : ℂ)‖ := by
    have e₂ : (m : ℂ) - (ZMod.stdAddChar s : ℂ) * (m : ℂ) =
        (m : ℂ) * (1 - (ZMod.stdAddChar s : ℂ)) := by ring
    rw [e₂, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [hnorm] at hle
  have htv := tv_sq_le (fun e : ZMod q => uF L e) (fun e => uF L (e - d)) (fun e => uF_nonneg _ _)
    (fun e => uF_nonneg _ _) hf hshift
  set A : ℝ := ∑ e : ZMod q, uF L e * uF L (e - d) with hA
  set D : ℝ := ∑ e : ZMod q, |uF L e ^ 2 - uF L (e - d) ^ 2| with hD
  set W : ℝ := ‖1 - (ZMod.stdAddChar s : ℂ)‖ with hW
  have hW0 : 0 ≤ W := norm_nonneg _
  have hhalf : W / 2 ≤ D := by nlinarith
  have hsq : (W / 2) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by positivity) hhalf 2
  set b : ℝ := min 1 ((L : ℝ) ^ 2 * ‖1 - (ZMod.stdAddChar d : ℂ)‖ ^ 2) with hb
  have hlin : A ≤ 1 - b / 1152 := by nlinarith
  calc A ≤ 1 - b / 1152 := hlin
    _ = -b / 1152 + 1 := by ring
    _ ≤ Real.exp (-b / 1152) := Real.add_one_le_exp _

end Uniform

end

end CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower
