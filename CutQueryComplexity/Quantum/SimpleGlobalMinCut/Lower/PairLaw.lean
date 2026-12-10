import CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower.TorusFourier

set_option autoImplicit false

/-! # The Fourier law of one pair

Each unordered pair `i < j` carries one of three symbols, encoded in `(ℤ/q)²` as `(0,0)`, `(1,0)`,
`(0,1)`, in uniform superposition (`pairAmp`). Its Fourier transform has the law

  `p(a, b) = |1 + χ(-a) + χ(-b)|² / (3 q²)`   (`pairF_sq`),

with total mass one and `E χ(a) = E χ(b) = 1/3` for `q ≥ 3` (`sum_pairF_sq`, `pair_moment`).
Comparing the first moments of `p` and of its translate by `u` gives the affinity bound

  `Σ_x √p(x) √p(x - u) ≤ exp(-(|1 - χ(u₁)|² + |1 - χ(u₂)|²) / 144)`   (`pair_affinity_le`).

`inputAmp` is the product of the pair amplitudes over all unordered pairs, and its transform is the
product of the pair transforms (`torusF_inputAmp`).
-/

open scoped Matrix
open QuantumQueryComplexity
open CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower

namespace CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower

noncomputable section
open scoped Classical

section Inner

variable {κ : Type} [Fintype κ] [DecidableEq κ] {q : ℕ} [NeZero q]

/-- **Plancherel** on the torus. -/
theorem torusF_inner (f h : (κ → ZMod q) → ℂ) :
    ∑ η, star (torusF f η) * torusF h η = ∑ U, star (f U) * h U := by
  have hN : (0 : ℝ) < ((Fintype.card (κ → ZMod q) : ℕ) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  set N : ℝ := ((Fintype.card (κ → ZMod q) : ℕ) : ℝ) with hNdef
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hscale : (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * (((Real.sqrt N)⁻¹ : ℝ) : ℂ) = (N : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hN.le]
    push_cast
    rfl
  have hpt : ∀ η, star (torusF f η) * torusF h η =
      (N : ℂ)⁻¹ * ∑ U, ∑ V, (ZMod.stdAddChar (pair η (U - V)) : ℂ) * (star (f U) * h V) := by
    intro η
    simp only [torusF, star_mul', star_sum, Complex.star_def, Complex.conj_ofReal]
    calc _ = ((((Real.sqrt N)⁻¹ : ℝ) : ℂ) * (((Real.sqrt N)⁻¹ : ℝ) : ℂ)) *
          ((∑ U, (starRingEnd ℂ) (ZMod.stdAddChar (-pair η U) : ℂ) * (starRingEnd ℂ) (f U)) *
            ∑ V, (ZMod.stdAddChar (-pair η V) : ℂ) * h V) := by
          simp only [hNdef]
          ring
      _ = _ := by
          rw [hscale, Finset.sum_mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun V _ => ?_
          have hc : (starRingEnd ℂ) (ZMod.stdAddChar (-pair η U) : ℂ) =
              ZMod.stdAddChar (pair η U) := by
            have := star_stdAddChar (q := q) (-pair η U)
            rw [neg_neg] at this
            exact this
          have hadd : (ZMod.stdAddChar (pair η (U - V)) : ℂ) =
              ZMod.stdAddChar (pair η U) * ZMod.stdAddChar (-pair η V) := by
            rw [← AddChar.map_add_eq_mul, pair_sub_right]
            congr 1
            ring
          rw [hc, hadd]
          ring
  simp only [hpt]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hin : ∀ U, ∑ η : κ → ZMod q, ∑ V, (ZMod.stdAddChar (pair η (U - V)) : ℂ) *
      (star (f U) * h V) = (N : ℂ) * (star (f U) * h U) := by
    intro U
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, sum_chi_pair]
    rw [Finset.sum_eq_single U]
    · simp [hNdef]
    · intro V _ hV
      have : U - V ≠ 0 := sub_ne_zero.mpr (Ne.symm hV)
      simp [this]
    · simp
  simp only [hin, ← Finset.mul_sum]
  rw [← mul_assoc, inv_mul_cancel₀ hNC, one_mul]

end Inner

section FiniteOverlap

variable {α : Type} [Fintype α]

/-- A difference of moments of two laws is at most their `ℓ¹` distance. -/
theorem moment_le (p r : α → ℝ) (z : α → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    ‖(∑ i, (p i : ℂ) * z i) - ∑ i, (r i : ℂ) * z i‖ ≤ ∑ i, |p i - r i| := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, hz, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

/-- The squared `ℓ¹` distance of two laws is at most `8 (1 - affinity)`. -/
theorem tv_sq_le (f g : α → ℝ) (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ i, 0 ≤ g i)
    (hf : ∑ i, (f i) ^ 2 = 1) (hg : ∑ i, (g i) ^ 2 = 1) :
    (∑ i, |(f i) ^ 2 - (g i) ^ 2|) ^ 2 ≤ 8 * (1 - ∑ i, f i * g i) := by
  have hv (i : α) : |(f i) ^ 2 - (g i) ^ 2| = |f i - g i| * (f i + g i) := by
    rw [show (f i) ^ 2 - (g i) ^ 2 = (f i - g i) * (f i + g i) by ring,
      abs_mul, abs_of_nonneg (add_nonneg (hf0 i) (hg0 i))]
  simp_rw [hv]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |f i - g i|)
    (fun i => f i + g i)
  have hm : (∑ i, |f i - g i| ^ 2) = 2 * (1 - ∑ i, f i * g i) := by
    simp_rw [sq_abs, show ∀ i, (f i - g i) ^ 2 = (f i) ^ 2 + (g i) ^ 2 - 2 * (f i * g i) by
      intro i; ring]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hf, hg]
    ring
  have hp : (∑ i, (f i + g i) ^ 2) ≤ 4 := by
    calc
      _ ≤ ∑ i, (2 * (f i) ^ 2 + 2 * (g i) ^ 2) := by
        apply Finset.sum_le_sum
        intro i _
        nlinarith [sq_nonneg (f i - g i)]
      _ = 4 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hf, hg]
        norm_num
  calc
    _ ≤ _ := hCS
    _ ≤ (∑ i, |f i - g i| ^ 2) * 4 :=
      mul_le_mul_of_nonneg_left hp (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by rw [hm]; ring

theorem pair_affinity_aux (a e₁ e₂ d : ℝ) (h₁ : 0 ≤ e₁) (h₂ : 0 ≤ e₂)
    (h₁' : e₁ ≤ 3 * d) (h₂' : e₂ ≤ 3 * d) (htv : d ^ 2 ≤ 8 * (1 - a)) :
    a ≤ Real.exp (-(e₁ ^ 2 + e₂ ^ 2) / 144) := by
  have hs₁ : e₁ ^ 2 ≤ (3 * d) ^ 2 := by gcongr
  have hs₂ : e₂ ^ 2 ≤ (3 * d) ^ 2 := by gcongr
  have hlin : a ≤ 1 - (e₁ ^ 2 + e₂ ^ 2) / 144 := by nlinarith
  exact hlin.trans (by linarith [Real.add_one_le_exp (-(e₁ ^ 2 + e₂ ^ 2) / 144)])

/-- The affinity from the moments of two coordinates. -/
theorem pair_affinity_of_moments (f g : α → ℝ) (z : Bool → α → ℂ) (u : Bool → ℂ)
    (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ i, 0 ≤ g i)
    (hf : ∑ i, (f i) ^ 2 = 1) (hg : ∑ i, (g i) ^ 2 = 1)
    (hz : ∀ b i, ‖z b i‖ = 1)
    (hm : ∀ b, (∑ i, (((f i) ^ 2 : ℝ) : ℂ) * z b i) -
          (∑ i, (((g i) ^ 2 : ℝ) : ℂ) * z b i) = (1 - u b) / 3) :
    (∑ i, f i * g i) ≤ Real.exp (-(‖1 - u false‖ ^ 2 + ‖1 - u true‖ ^ 2) / 144) := by
  let d := ∑ i, |(f i) ^ 2 - (g i) ^ 2|
  have h (b : Bool) : ‖1 - u b‖ ≤ 3 * d := by
    have h' := moment_le (fun i => (f i) ^ 2) (fun i => (g i) ^ 2) (z b) (hz b)
    rw [hm b, norm_div] at h'
    norm_num at h'
    dsimp [d]
    linarith
  exact pair_affinity_aux _ _ _ d (norm_nonneg _) (norm_nonneg _) (h false) (h true)
    (tv_sq_le f g hf0 hg0 hf hg)

/-- On the event `f ≤ g`, the mass `f²` is at most the affinity. -/
theorem ambiguous_mass_le (f g : α → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    (∑ i, if f i ≤ g i then (f i) ^ 2 else 0) ≤ ∑ i, f i * g i := by
  apply Finset.sum_le_sum
  intro i _
  split_ifs with h
  · simpa [pow_two] using mul_le_mul_of_nonneg_left h (hf i)
  · exact mul_nonneg (hf i) (hg i)

end FiniteOverlap

section Pair

variable {q : ℕ} [NeZero q]

/-- The encoding of a symbol: `0 ↦ (0,0)`, `1 ↦ (1,0)`, `2 ↦ (0,1)`, with the coordinates indexed
by `false`, `true`. -/
def symVec (s : Fin 3) : Bool → ZMod q :=
  fun b => if (s = 1 ∧ b = false) ∨ (s = 2 ∧ b = true) then 1 else 0

omit [NeZero q] in
theorem one_ne_zero_of_two_le (hq : 2 ≤ q) : (1 : ZMod q) ≠ 0 := by
  intro h
  have := congrArg ZMod.val h
  have h1 : (1 : ZMod q) = ((1 : ℕ) : ZMod q) := by simp
  rw [h1, ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this
  omega

omit [NeZero q] in
theorem two_ne_zero_of_three_le (hq : 3 ≤ q) : (2 : ZMod q) ≠ 0 := by
  intro h
  have := congrArg ZMod.val h
  have h2 : (2 : ZMod q) = ((2 : ℕ) : ZMod q) := by simp
  rw [h2, ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this
  omega

omit [NeZero q] in
theorem two_ne_one_of_three_le (hq : 3 ≤ q) : (2 : ZMod q) ≠ 1 := by
  intro h
  have h' : (1 : ZMod q) = 0 := by linear_combination h
  exact one_ne_zero_of_two_le (by omega) h'

omit [NeZero q] in
theorem symVec_injective (hq : 2 ≤ q) : Function.Injective (symVec (q := q)) := by
  have h10 := one_ne_zero_of_two_le hq
  intro s s' h
  have hf := congrFun h false
  have ht := congrFun h true
  fin_cases s <;> fin_cases s' <;> simp_all [symVec]

/-- The uniform superposition of the three symbols on one pair. -/
def pairAmp (x : Bool → ZMod q) : ℝ :=
  ∑ s : Fin 3, if x = symVec s then (Real.sqrt 3)⁻¹ else 0

omit [NeZero q] in
theorem pairAmp_symVec (hq : 2 ≤ q) (s : Fin 3) :
    pairAmp (symVec (q := q) s) = (Real.sqrt 3)⁻¹ := by
  simp only [pairAmp, (symVec_injective hq).eq_iff]
  simp

omit [NeZero q] in
theorem pairAmp_of_forall_ne {x : Bool → ZMod q} (h : ∀ s, x ≠ symVec s) : pairAmp x = 0 := by
  simp [pairAmp, h]

theorem sum_pairAmp_mul (F : (Bool → ZMod q) → ℂ) :
    ∑ x, (pairAmp x : ℂ) * F x = ((Real.sqrt 3)⁻¹ : ℝ) * ∑ s : Fin 3, F (symVec s) := by
  have h : ∀ x, (pairAmp x : ℂ) * F x =
      ∑ s : Fin 3, if x = symVec s then (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) * F (symVec s) else 0 := by
    intro x
    simp only [pairAmp]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : x = symVec s
    · simp [hs]
    · simp [hs]
  simp only [h]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp

theorem sqrt3_inv_sq : ((Real.sqrt 3)⁻¹ : ℝ) * (Real.sqrt 3)⁻¹ = 1 / 3 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem sum_pairAmp_sq (hq : 2 ≤ q) :
    ∑ x : Bool → ZMod q, Complex.normSq (pairAmp x : ℂ) = 1 := by
  have h := sum_pairAmp_mul (q := q) (fun x => (pairAmp x : ℂ))
  simp only [pairAmp_symVec hq, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h
  have e : ∀ x : Bool → ZMod q, ((Complex.normSq (pairAmp x : ℂ) : ℝ) : ℂ) =
      (pairAmp x : ℂ) * (pairAmp x : ℂ) := by
    intro x
    rw [Complex.normSq_ofReal]
    push_cast
    rfl
  have hC : ((∑ x : Bool → ZMod q, Complex.normSq (pairAmp x : ℂ) : ℝ) : ℂ) = 1 := by
    push_cast
    simp only [e, h]
    have h3 := sqrt3_inv_sq
    have h3C : (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) = 1 / 3 := by
      rw [← Complex.ofReal_mul, h3]
      push_cast
      rfl
    have hn : ((3 : ℕ) : ℂ) = 3 := by norm_num
    simp only [nsmul_eq_mul, hn]
    calc (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) * (3 * (((Real.sqrt 3)⁻¹ : ℝ) : ℂ))
        = 3 * ((((Real.sqrt 3)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 3)⁻¹ : ℝ) : ℂ)) := by ring
      _ = 1 := by rw [h3C]; norm_num
  exact_mod_cast hC

omit [NeZero q] in
/-- A unit step in coordinate `b` from a symbol lands on a symbol only from the symbol `0`. -/
theorem pairAmp_add_single (hq : 3 ≤ q) (s : Fin 3) (b : Bool) :
    pairAmp (symVec (q := q) s + Pi.single b 1) = if s = 0 then (Real.sqrt 3)⁻¹ else 0 := by
  have h10 := one_ne_zero_of_two_le (q := q) (by omega)
  have h20 := two_ne_zero_of_three_le (q := q) hq
  have h21 := two_ne_one_of_three_le (q := q) hq
  by_cases hs : s = 0
  · subst hs
    have e : symVec (q := q) 0 + Pi.single b 1 = symVec (if b then 2 else 1) := by
      funext b'
      cases b <;> cases b' <;> simp [symVec]
    rw [e, pairAmp_symVec (by omega)]
    simp
  · rw [ite_eq_right hs]
    refine pairAmp_of_forall_ne fun s' h => ?_
    have hf := congrFun h false
    have ht := congrFun h true
    have h11 : (1 : ZMod q) + 1 = 2 := by norm_num
    fin_cases s <;> fin_cases s' <;> cases b <;>
      simp_all [symVec]

/-- The Fourier transform of the amplitude of one pair. -/
def pairHat (y : Bool → ZMod q) : ℂ := torusF (fun x => (pairAmp x : ℂ)) y

/-- Its modulus: the square root of the law of the pair. -/
def pairF (y : Bool → ZMod q) : ℝ := ‖pairHat y‖

theorem pairF_nonneg (y : Bool → ZMod q) : 0 ≤ pairF y := norm_nonneg _

theorem pairF_sq_eq (y : Bool → ZMod q) : pairF y ^ 2 = Complex.normSq (pairHat y) :=
  (Complex.normSq_eq_norm_sq _).symm

theorem sum_pairF_sq (hq : 2 ≤ q) : ∑ y : Bool → ZMod q, pairF y ^ 2 = 1 := by
  simp only [pairF_sq_eq, pairHat]
  rw [torusF_parseval, sum_pairAmp_sq hq]

/-- The closed form of the law of a pair. -/
theorem pairF_sq (hq : 2 ≤ q) (y : Bool → ZMod q) :
    pairF y ^ 2 = Complex.normSq (1 + (ZMod.stdAddChar (-y false) : ℂ) +
      ZMod.stdAddChar (-y true)) / (3 * (q : ℝ) ^ 2) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hcard : ((Fintype.card (Bool → ZMod q) : ℕ) : ℝ) = (q : ℝ) ^ 2 := by
    simp [ZMod.card]
  have hsqrt : Real.sqrt ((Fintype.card (Bool → ZMod q) : ℕ) : ℝ) = q := by
    rw [hcard, Real.sqrt_sq hq0.le]
  have hsum := sum_pairAmp_mul (q := q) (fun x => (ZMod.stdAddChar (-pair y x) : ℂ))
  have hterms : ∑ s : Fin 3, (ZMod.stdAddChar (-pair y (symVec (q := q) s)) : ℂ) =
      1 + ZMod.stdAddChar (-y false) + ZMod.stdAddChar (-y true) := by
    simp [Fin.sum_univ_three, pair, symVec]
  have hhat : pairHat y = ((((q : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt 3)⁻¹ : ℝ) *
      (1 + ZMod.stdAddChar (-y false) + ZMod.stdAddChar (-y true))) := by
    simp only [pairHat, torusF, hsqrt]
    congr 1
    calc ∑ U : Bool → ZMod q, (ZMod.stdAddChar (-pair y U) : ℂ) * (pairAmp U : ℂ)
        = ∑ U : Bool → ZMod q, (pairAmp U : ℂ) * ZMod.stdAddChar (-pair y U) :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = _ := by rw [hsum, hterms]
  rw [pairF_sq_eq, hhat, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
    Complex.normSq_ofReal, sqrt3_inv_sq]
  field_simp

/-- The first moments of the law of a pair: `E χ(y_b) = 1/3`. -/
theorem pair_moment (hq : 3 ≤ q) (b : Bool) :
    ∑ y : Bool → ZMod q, ((pairF y ^ 2 : ℝ) : ℂ) * ZMod.stdAddChar (y b) = 1 / 3 := by
  have h₁ : ∀ y : Bool → ZMod q, ((pairF y ^ 2 : ℝ) : ℂ) * ZMod.stdAddChar (y b) =
      star (pairHat y) * torusF (fun U => (pairAmp (U + Pi.single b 1) : ℂ)) y := by
    intro y
    have ht := torusF_translate (fun x : Bool → ZMod q => (pairAmp x : ℂ)) b y
    rw [show torusF (fun U : Bool → ZMod q => (pairAmp (U + Pi.single b 1) : ℂ)) y =
      (ZMod.stdAddChar (y b) : ℂ) * pairHat y from ht, pairF_sq_eq,
      Complex.normSq_eq_conj_mul_self]
    simp only [Complex.star_def]
    ring
  simp only [h₁, pairHat]
  rw [torusF_inner]
  have h₂ : ∀ U : Bool → ZMod q, star ((pairAmp U : ℝ) : ℂ) * (pairAmp (U + Pi.single b 1) : ℂ) =
      (pairAmp U : ℂ) * (pairAmp (U + Pi.single b 1) : ℂ) := by
    intro U
    simp
  simp only [h₂]
  refine (sum_pairAmp_mul (fun U => (pairAmp (U + Pi.single b 1) : ℂ))).trans ?_
  simp only [pairAmp_add_single hq]
  have h3C : (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) = 1 / 3 := by
    rw [← Complex.ofReal_mul, sqrt3_inv_sq]
    push_cast
    rfl
  rw [Fin.sum_univ_three]
  have h0 : ((if (0 : Fin 3) = 0 then (Real.sqrt 3)⁻¹ else 0 : ℝ) : ℂ) =
      (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) := by simp
  have h1 : ((if (1 : Fin 3) = 0 then (Real.sqrt 3)⁻¹ else 0 : ℝ) : ℂ) = 0 := by simp
  have h2 : ((if (2 : Fin 3) = 0 then (Real.sqrt 3)⁻¹ else 0 : ℝ) : ℂ) = 0 := by simp
  rw [h0, h1, h2, add_zero, add_zero]
  exact h3C

/-- **The affinity of the law of a pair with its translate.** For `q ≥ 3`. -/
theorem pair_affinity_le (hq : 3 ≤ q) (u : Bool → ZMod q) :
    ∑ y : Bool → ZMod q, pairF y * pairF (y - u) ≤
      Real.exp (-(‖1 - (ZMod.stdAddChar (u false) : ℂ)‖ ^ 2 +
        ‖1 - (ZMod.stdAddChar (u true) : ℂ)‖ ^ 2) / 144) := by
  have hq2 : 2 ≤ q := by omega
  have hshift : ∑ y : Bool → ZMod q, pairF (y - u) ^ 2 = 1 := by
    rw [← sum_pairF_sq hq2]
    exact Equiv.sum_comp (Equiv.subRight u) (fun y => pairF y ^ 2)
  refine pair_affinity_of_moments pairF (fun y => pairF (y - u))
    (fun b y => ZMod.stdAddChar (y b)) (fun b => ZMod.stdAddChar (u b))
    pairF_nonneg (fun y => pairF_nonneg _) (sum_pairF_sq hq2) hshift
    (fun b y => norm_stdAddChar _) ?_
  intro b
  have hmom := pair_moment hq b
  have htr : ∑ y : Bool → ZMod q, ((pairF (y - u) ^ 2 : ℝ) : ℂ) * ZMod.stdAddChar (y b) =
      (ZMod.stdAddChar (u b) : ℂ) * (1 / 3) := by
    rw [← hmom, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight u) _ _ fun y => ?_
    simp only [Equiv.subRight_apply]
    have e : (ZMod.stdAddChar (y b) : ℂ) =
        ZMod.stdAddChar (u b) * ZMod.stdAddChar ((y - u) b) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      simp
    rw [e]
    ring
  rw [hmom, htr]
  ring

end Pair

section Product

variable {P : Type} [Fintype P] [DecidableEq P] {q : ℕ} [NeZero q]

/-- The product of the pair amplitudes, on the torus of coordinates `pair × orientation`. -/
def inputAmp (U : P × Bool → ZMod q) : ℝ := ∏ x, pairAmp (fun b => U (x, b))

/-- **The transform of the product amplitude is the product of the pair transforms.** -/
theorem torusF_inputAmp (η : P × Bool → ZMod q) :
    torusF (fun U => (inputAmp U : ℂ)) η = ∏ x, pairHat (fun b => η (x, b)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  -- normalization
  have hcard : ((Fintype.card (P × Bool → ZMod q) : ℕ) : ℝ) =
      (((q : ℝ) ^ Fintype.card P)) ^ 2 := by
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_prod, Fintype.card_bool]
    push_cast
    ring
  have hcard₂ : ((Fintype.card (Bool → ZMod q) : ℕ) : ℝ) = (q : ℝ) ^ 2 := by
    simp [ZMod.card]
  have hsqrt : Real.sqrt ((Fintype.card (P × Bool → ZMod q) : ℕ) : ℝ) = (q : ℝ) ^ Fintype.card P := by
    rw [hcard, Real.sqrt_sq (by positivity)]
  have hsqrt₂ : Real.sqrt ((Fintype.card (Bool → ZMod q) : ℕ) : ℝ) = q := by
    rw [hcard₂, Real.sqrt_sq hq0.le]
  simp only [pairHat, torusF, hsqrt, hsqrt₂]
  rw [Finset.prod_mul_distrib]
  congr 1
  · simp [Finset.card_univ]
  · -- the sum over the torus factors over the pairs
    have hprod := Finset.prod_univ_sum (fun _ : P => (Finset.univ : Finset (Bool → ZMod q)))
      (fun x (v : Bool → ZMod q) =>
        (ZMod.stdAddChar (-pair (fun b => η (x, b)) v) : ℂ) * (pairAmp v : ℂ))
    rw [Fintype.piFinset_univ] at hprod
    rw [hprod, ← Equiv.sum_comp (Equiv.curry P Bool (ZMod q)).symm]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    · have hpair : pair η ((Equiv.curry P Bool (ZMod q)).symm V) =
          ∑ x, pair (fun b => η (x, b)) (V x) := by
        simp only [pair, Fintype.sum_prod_type]
        rfl
      rw [hpair, ← Finset.sum_neg_distrib, stdAddChar_sum]
    · simp only [inputAmp]
      push_cast
      rfl

end Product

end

end CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower
