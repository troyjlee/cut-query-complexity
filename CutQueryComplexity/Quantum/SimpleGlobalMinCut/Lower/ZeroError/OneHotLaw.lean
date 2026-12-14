import QuantumQueryComplexity.Quantum.LowerBound.PhaseSupport
import QuantumQueryComplexity.Quantum.LowerBound.ProductOverlap

set_option autoImplicit false

/-! # The Fourier law of uniform symbols in a relative one-hot encoding

A symbol of a finite alphabet `β` with a distinguished symbol `b₀` is encoded in `(ℤ/q)^β` by its
unit vector, and `b₀` by `0` (`encO`). Its purification `symAmp` is the uniform superposition of the
encodings.

* `sym_moment`: for `q ≥ 3`, under the law of the Fourier transform of `symAmp` the character of
  the coordinate of any `b ≠ b₀` has mean `1 / |β|`;
* `prodAmpO`: the product amplitude of independent symbols indexed by `P`; its squared modulus is
  the uniform law (`sum_normSq_prodAmpO_mul`), and its transform is a product
  (`normSq_torusFourier_prodAmpO`);
* `mass_likeli_le`: the mass of the event that the likelihood does not drop under a translation `u`
  is at most `exp(-E / (16 |β|²))`, where `E` is the energy of `u` on the coordinates of two chosen
  symbols `b₁, b₂ ≠ b₀`.
-/

open QuantumQueryComplexity QuantumQueryComplexity.CyclicCharacter

namespace CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower.ZeroError

noncomputable section

section Symbol

variable {β : Type} [Fintype β] [DecidableEq β] {b₀ : β} {q : ℕ}

/-- The relative one-hot encoding of a symbol: its unit vector, and `0` for `b₀`. -/
def encO (b₀ B : β) : β → ZMod q := fun B' => if B = B' ∧ B ≠ b₀ then 1 else 0

omit [Fintype β] in
theorem encO_zero_or_one (B B' : β) : encO (q := q) b₀ B B' = 0 ∨ encO (q := q) b₀ B B' = 1 := by
  unfold encO
  split_ifs <;> simp

omit [Fintype β] in
theorem encO_base : encO (q := q) b₀ b₀ = 0 := by
  funext B'
  simp [encO]

omit [Fintype β] in
theorem encO_self {B : β} (hB : B ≠ b₀) : encO (q := q) b₀ B B = 1 := by
  simp [encO, hB]

theorem one_ne_zero_zmod (hq : 2 ≤ q) : (1 : ZMod q) ≠ 0 := by
  intro h
  have : NeZero q := ⟨by omega⟩
  have h' := congrArg ZMod.val h
  rw [ZMod.val_zero, ← Nat.cast_one (R := ZMod q), ZMod.val_natCast_of_lt (by omega)] at h'
  omega

theorem two_ne_zero_zmod (hq : 3 ≤ q) : (1 : ZMod q) + 1 ≠ 0 := by
  intro h
  have : NeZero q := ⟨by omega⟩
  have e : (1 : ZMod q) + 1 = ((2 : ℕ) : ZMod q) := by norm_num
  rw [e] at h
  have h' := congrArg ZMod.val h
  rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega)] at h'
  omega

omit [Fintype β] in
theorem eq_base_of_encO (hq : 2 ≤ q) {B : β} (h : encO (q := q) b₀ B = 0) : B = b₀ := by
  by_contra hB
  have := congrFun h B
  rw [encO_self hB] at this
  exact one_ne_zero_zmod hq this

omit [Fintype β] in
theorem eq_of_encO_apply (hq : 2 ≤ q) {B B' : β} (h : encO (q := q) b₀ B B' = 1) : B = B' := by
  by_contra hB
  have : encO (q := q) b₀ B B' = 0 := by simp [encO, hB]
  rw [this] at h
  exact one_ne_zero_zmod hq h.symm

omit [Fintype β] in
theorem encO_injective (hq : 2 ≤ q) : Function.Injective (encO (q := q) b₀) := by
  intro B B' h
  by_cases hB : B = b₀
  · subst hB
    rw [encO_base] at h
    exact (eq_base_of_encO hq h.symm).symm
  · have h₁ := congrFun h B
    rw [encO_self hB] at h₁
    exact (eq_of_encO_apply hq h₁.symm).symm

omit [Fintype β] in
theorem encO_eq_single {B : β} (hB : B ≠ b₀) : encO (q := q) b₀ B = Pi.single B 1 := by
  funext B''
  by_cases hBB : B'' = B
  · subst hBB
    rw [encO_self hB, Pi.single_eq_same]
  · have : ¬ B = B'' := fun e => hBB e.symm
    rw [Pi.single_eq_of_ne hBB]
    simp [encO, this]

omit [Fintype β] in
/-- A unit step in the coordinate of `b ≠ b₀` leads from an encoding to an encoding only from `b₀`
to `b`. -/
theorem encO_step (hq : 3 ≤ q) {b : β} (hb : b ≠ b₀) (B B' : β) :
    encO (q := q) b₀ B = encO b₀ B' + Pi.single b 1 ↔ B = b ∧ B' = b₀ := by
  have hq2 : 2 ≤ q := by omega
  constructor
  · intro h
    have hat := congrFun h b
    rw [Pi.add_apply, Pi.single_eq_same] at hat
    have hB' : encO (q := q) b₀ B' b = 0 := by
      rcases encO_zero_or_one (q := q) (b₀ := b₀) B' b with h₀ | h₁
      · exact h₀
      · rw [h₁] at hat
        rcases encO_zero_or_one (q := q) (b₀ := b₀) B b with e | e
        · rw [e] at hat
          exact absurd hat.symm (two_ne_zero_zmod hq)
        · rw [e] at hat
          have : (1 : ZMod q) = 0 := (left_eq_add.mp hat)
          exact absurd this (one_ne_zero_zmod hq2)
    rw [hB', zero_add] at hat
    obtain rfl := eq_of_encO_apply hq2 hat
    refine ⟨rfl, eq_base_of_encO hq2 ?_⟩
    rw [encO_eq_single hb] at h
    exact right_eq_add.mp h
  · rintro ⟨rfl, rfl⟩
    rw [encO_base, zero_add, encO_eq_single hb]

/-- The number of symbols, as a real number. -/
def cardR (β : Type) [Fintype β] : ℝ := (Fintype.card β : ℝ)

omit [DecidableEq β] in
theorem cardR_pos (b₀ : β) : 0 < cardR β := by
  have : Nonempty β := ⟨b₀⟩
  unfold cardR
  exact_mod_cast Fintype.card_pos

omit [DecidableEq β] in
theorem sqrt_cardR_inv_sq (b₀ : β) :
    ((Real.sqrt (cardR β))⁻¹ : ℝ) * (Real.sqrt (cardR β))⁻¹ = 1 / cardR β := by
  rw [← mul_inv, Real.mul_self_sqrt (cardR_pos b₀).le, one_div]

variable (b₀) in
/-- The uniform superposition of the encoded symbols. -/
def symAmp (x : β → ZMod q) : ℂ :=
  ∑ B : β, if x = encO b₀ B then (((Real.sqrt (cardR β))⁻¹ : ℝ) : ℂ) else 0

theorem symAmp_encO (hq : 2 ≤ q) (B : β) :
    symAmp (q := q) b₀ (encO b₀ B) = (((Real.sqrt (cardR β))⁻¹ : ℝ) : ℂ) := by
  simp only [symAmp, (encO_injective hq).eq_iff]
  rw [Finset.sum_ite_eq Finset.univ B, ite_eq_left (Finset.mem_univ _)]

theorem normSq_symAmp_encO (hq : 2 ≤ q) (B : β) :
    Complex.normSq (symAmp (q := q) b₀ (encO b₀ B)) = 1 / cardR β := by
  rw [symAmp_encO hq, Complex.normSq_ofReal, sqrt_cardR_inv_sq b₀]

theorem symAmp_eq_zero {x : β → ZMod q} (h : ∀ B, x ≠ encO b₀ B) : symAmp b₀ x = 0 := by
  simp [symAmp, h]

variable [NeZero q]

theorem sum_symAmp_mul (F : (β → ZMod q) → ℂ) :
    ∑ x, symAmp b₀ x * F x =
      (((Real.sqrt (cardR β))⁻¹ : ℝ) : ℂ) * ∑ B : β, F (encO b₀ B) := by
  have h : ∀ x, symAmp b₀ x * F x = ∑ B : β, if x = encO b₀ B then
      (((Real.sqrt (cardR β))⁻¹ : ℝ) : ℂ) * F (encO b₀ B) else 0 := by
    intro x
    rw [symAmp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun B _ => ?_
    by_cases hB : x = encO b₀ B
    · simp [hB]
    · simp [hB]
  simp only [h]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Finset.sum_ite_eq' Finset.univ (encO b₀ B), ite_eq_left (Finset.mem_univ _)]

theorem sum_normSq_symAmp (hq : 2 ≤ q) :
    ∑ x : β → ZMod q, Complex.normSq (symAmp b₀ x) = 1 := by
  calc ∑ x : β → ZMod q, Complex.normSq (symAmp b₀ x)
      = ∑ x ∈ Finset.univ.image (encO (q := q) b₀), Complex.normSq (symAmp b₀ x) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
        have hne : ∀ B, x ≠ encO b₀ B := by
          rintro B rfl
          exact hx (Finset.mem_image_of_mem _ (Finset.mem_univ B))
        rw [symAmp_eq_zero hne, Complex.normSq_zero]
    _ = ∑ B : β, Complex.normSq (symAmp (q := q) b₀ (encO b₀ B)) :=
        Finset.sum_image (encO_injective hq).injOn
    _ = 1 := by
        simp only [normSq_symAmp_encO hq]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_one_div_cancel (cardR_pos b₀).ne'

variable (b₀) in
/-- The square root of the law of the Fourier transform of one symbol. -/
def symF (y : β → ZMod q) : ℝ := ‖torusFourier (symAmp b₀) y‖

theorem symF_nonneg (y : β → ZMod q) : 0 ≤ symF b₀ y := norm_nonneg _

theorem symF_sq (y : β → ZMod q) :
    symF b₀ y ^ 2 = Complex.normSq (torusFourier (symAmp b₀) y) :=
  (Complex.normSq_eq_norm_sq _).symm

theorem sum_symF_sq (hq : 2 ≤ q) : ∑ y : β → ZMod q, symF b₀ y ^ 2 = 1 := by
  simp only [symF_sq]
  rw [torusFourier_parseval, sum_normSq_symAmp hq]

/-- The law of one symbol, expanded. -/
theorem symF_sq_expand (y : β → ZMod q) :
    ((symF b₀ y ^ 2 : ℝ) : ℂ) = ((q : ℂ) ^ Fintype.card β)⁻¹ * ((1 / cardR β : ℝ) : ℂ) *
      ∑ B : β, ∑ B' : β, torusChar (encO b₀ B' - encO b₀ B) y := by
  have hc : torusCoeff (symAmp (q := q) b₀) y =
      (((Real.sqrt (cardR β))⁻¹ : ℝ) : ℂ) * ∑ B : β, torusChar (-y) (encO b₀ B) :=
    sum_symAmp_mul fun x => torusChar (-y) x
  have hs : (((Real.sqrt (cardR β))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (cardR β))⁻¹ : ℝ) : ℂ) =
      ((1 / cardR β : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, sqrt_cardR_inv_sq b₀]
  rw [symF_sq, ← Complex.mul_conj, torusFourier, hc]
  simp only [map_mul, Complex.conj_ofReal, map_sum]
  have hterm : ∀ B B' : β, torusChar (-y) (encO b₀ B) *
      (starRingEnd ℂ) (torusChar (-y) (encO (q := q) b₀ B')) =
      torusChar (encO b₀ B' - encO b₀ B) y := by
    intro B B'
    have h₁ : (starRingEnd ℂ) (torusChar (-y) (encO (q := q) b₀ B')) =
        torusChar y (encO b₀ B') := by
      have := star_torusChar (-y) (encO (q := q) b₀ B')
      rwa [neg_neg] at this
    have h₂ : torusChar (-y) (encO (q := q) b₀ B) = torusChar (-encO b₀ B) y := by
      rw [← star_torusChar, torusChar_comm, star_torusChar]
    rw [h₁, h₂, torusChar_comm y, ← torusChar_add_left, sub_eq_add_neg, add_comm]
  calc _ = ((((Real.sqrt ((q : ℝ) ^ Fintype.card β))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt ((q : ℝ) ^ Fintype.card β))⁻¹ : ℝ) : ℂ)) *
        ((((Real.sqrt (cardR β))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (cardR β))⁻¹ : ℝ) : ℂ)) *
        ((∑ B : β, torusChar (-y) (encO b₀ B)) *
          ∑ B' : β, (starRingEnd ℂ) (torusChar (-y) (encO (q := q) b₀ B'))) := by ring
    _ = _ := by
        rw [torusScale_mul_self, hs, Finset.sum_mul_sum]
        simp only [hterm]

/-- **The first moments of the law of a symbol**: the character of the coordinate of any `b ≠ b₀`
has mean `1 / |β|`, for `q ≥ 3`. -/
theorem sym_moment (hq : 3 ≤ q) {b : β} (hb : b ≠ b₀) :
    ∑ y : β → ZMod q, ((symF b₀ y ^ 2 : ℝ) : ℂ) * ZMod.stdAddChar (y b) =
      1 / (cardR β : ℂ) := by
  have hsingle : ∀ y : β → ZMod q,
      (ZMod.stdAddChar (y b) : ℂ) = torusChar (Pi.single b 1) y := by
    intro y
    rw [torusChar]
    congr 1
    rw [Finset.sum_eq_single b]
    · rw [Pi.single_eq_same, one_mul]
    · intro B _ hB
      rw [Pi.single_eq_of_ne hB, zero_mul]
    · simp
  have hpt : ∀ y : β → ZMod q, ((symF b₀ y ^ 2 : ℝ) : ℂ) * ZMod.stdAddChar (y b) =
      ((q : ℂ) ^ Fintype.card β)⁻¹ * ((1 / cardR β : ℝ) : ℂ) *
        ∑ B : β, ∑ B' : β, torusChar (encO b₀ B' - encO b₀ B + Pi.single b 1) y := by
    intro y
    rw [symF_sq_expand, hsingle, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun B' _ => (torusChar_add_left _ _ _).symm
  simp only [hpt]
  rw [← Finset.mul_sum]
  have hsum : ∑ y : β → ZMod q, ∑ B : β, ∑ B' : β,
      torusChar (encO b₀ B' - encO b₀ B + Pi.single b 1) y = (q : ℂ) ^ Fintype.card β := by
    rw [Finset.sum_comm]
    have hB : ∀ B : β, ∑ y : β → ZMod q, ∑ B' : β,
        torusChar (encO b₀ B' - encO b₀ B + Pi.single b 1) y =
        if B = b then (q : ℂ) ^ Fintype.card β else 0 := by
      intro B
      rw [Finset.sum_comm]
      have hB' : ∀ B' : β, ∑ y : β → ZMod q,
          torusChar (encO b₀ B' - encO b₀ B + Pi.single b 1) y =
          if B = b ∧ B' = b₀ then (q : ℂ) ^ Fintype.card β else 0 := by
        intro B'
        rw [sum_torusChar]
        have hiff : encO (q := q) b₀ B' - encO b₀ B + Pi.single b 1 = 0 ↔ B = b ∧ B' = b₀ := by
          rw [← encO_step hq hb B B', sub_add_eq_add_sub, sub_eq_zero, eq_comm]
        simp only [hiff]
      simp only [hB']
      by_cases hBb : B = b
      · simp [hBb]
      · simp [hBb]
    simp only [hB]
    rw [Finset.sum_ite_eq' Finset.univ b, ite_eq_left (Finset.mem_univ b)]
  rw [hsum, mul_right_comm, inv_mul_cancel₀ torusCard_ne_zero, one_mul]
  push_cast
  rfl

end Symbol

/-! ### Independent symbols -/

section Product

variable {P β : Type} [Fintype P] [DecidableEq P] [Fintype β] [DecidableEq β] {b₀ : β} {q : ℕ}

/-- The coordinates of one symbol. -/
def slc (ξ : P × β → ZMod q) (e : P) : β → ZMod q := fun B => ξ (e, B)

/-- The encoding of a family of symbols. -/
def encF (b₀ : β) (h : P → β) : P × β → ZMod q := fun x => encO b₀ (h x.1) x.2

variable (b₀) in
/-- **The amplitude of uniform independent symbols.** -/
def prodAmpO (U : P × β → ZMod q) : ℂ := ∏ e, symAmp b₀ (slc U e)

omit [DecidableEq P] in
theorem exists_encF {U : P × β → ZMod q} (hU : prodAmpO b₀ U ≠ 0) :
    ∃ h : P → β, U = encF b₀ h := by
  have hne : ∀ e, ∃ B, slc U e = encO b₀ B := by
    intro e
    by_contra he
    push Not at he
    exact hU (Finset.prod_eq_zero (Finset.mem_univ e) (symAmp_eq_zero he))
  choose h hh using hne
  exact ⟨h, funext fun x => congrFun (hh x.1) x.2⟩

omit [Fintype P] [DecidableEq P] [Fintype β] in
theorem encF_injective (hq : 2 ≤ q) : Function.Injective (encF (P := P) (q := q) b₀) := by
  intro h h' heq
  funext e
  exact encO_injective hq (funext fun B => congrFun heq (e, B))

theorem normSq_prodAmpO_encF (hq : 2 ≤ q) (h : P → β) :
    Complex.normSq (prodAmpO b₀ (encF (q := q) b₀ h)) = ((Fintype.card (P → β) : ℝ))⁻¹ := by
  rw [prodAmpO, map_prod]
  have e : ∀ x, Complex.normSq (symAmp b₀ (slc (encF (q := q) b₀ h) x)) = 1 / cardR β := fun x =>
    normSq_symAmp_encO hq (h x)
  simp only [e]
  rw [Finset.prod_const, Finset.card_univ, one_div, inv_pow, Fintype.card_fun, cardR]
  push_cast
  rfl

variable [NeZero q]

variable (b₀) in
/-- The square root of the likelihood. -/
def likeli (ξ : P × β → ZMod q) : ℝ := ∏ e, symF b₀ (slc ξ e)

/-- **The transform of the product amplitude is the product of the transforms.** -/
theorem torusFourier_prodAmpO (ξ : P × β → ZMod q) :
    torusFourier (prodAmpO b₀) ξ = ∏ e, torusFourier (symAmp b₀) (slc ξ e) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  simp only [torusFourier]
  rw [Finset.prod_mul_distrib]
  congr 1
  · have hs : Real.sqrt ((q : ℝ) ^ Fintype.card (P × β)) =
        Real.sqrt ((q : ℝ) ^ Fintype.card β) ^ Fintype.card P := by
      rw [Fintype.card_prod, mul_comm, pow_mul]
      exact (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).mpr
        (by rw [← mul_pow, Real.mul_self_sqrt (by positivity)])
    rw [Finset.prod_const, Finset.card_univ, hs, ← Complex.ofReal_pow, inv_pow]
  · simp only [torusCoeff]
    rw [Fintype.prod_sum (fun (e : P) (v : β → ZMod q) =>
      symAmp b₀ v * torusChar (-slc ξ e) v),
      ← Equiv.sum_comp (Equiv.curry P β (ZMod q)).symm]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    simp only [torusChar]
    rw [Fintype.sum_prod_type, stdAddChar_sum]
    rfl

theorem normSq_torusFourier_prodAmpO (ξ : P × β → ZMod q) :
    Complex.normSq (torusFourier (prodAmpO b₀) ξ) = likeli b₀ ξ ^ 2 := by
  rw [torusFourier_prodAmpO, map_prod, likeli, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun e _ => (symF_sq _).symm

/-- **The squared amplitude is the uniform law on the families of symbols.** -/
theorem sum_normSq_prodAmpO_mul (hq : 2 ≤ q) (F : (P × β → ZMod q) → ℝ) :
    ∑ U, Complex.normSq (prodAmpO b₀ U) * F U =
      (∑ h : P → β, F (encF b₀ h)) / (Fintype.card (P → β) : ℝ) := by
  calc ∑ U, Complex.normSq (prodAmpO b₀ U) * F U
      = ∑ U ∈ Finset.univ.image (encF (P := P) (q := q) b₀),
          Complex.normSq (prodAmpO b₀ U) * F U := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun U _ hU => ?_
        have hz : prodAmpO b₀ U = 0 := by
          by_contra hne
          obtain ⟨h, rfl⟩ := exists_encF hne
          exact hU (Finset.mem_image_of_mem _ (Finset.mem_univ h))
        rw [hz, Complex.normSq_zero, zero_mul]
    _ = ∑ h : P → β, Complex.normSq (prodAmpO b₀ (encF (q := q) b₀ h)) * F (encF b₀ h) :=
        Finset.sum_image (encF_injective hq).injOn
    _ = _ := by
        simp only [normSq_prodAmpO_encF hq]
        rw [← Finset.mul_sum, div_eq_inv_mul]

theorem sum_normSq_prodAmpO (hq : 2 ≤ q) :
    ∑ U : P × β → ZMod q, Complex.normSq (prodAmpO b₀ U) = 1 := by
  have h := sum_normSq_prodAmpO_mul (P := P) (b₀ := b₀) hq fun _ => 1
  simp only [mul_one] at h
  have : Nonempty (P → β) := ⟨fun _ => b₀⟩
  rw [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact div_self (by exact_mod_cast Fintype.card_ne_zero)

/-- **The mass of one comparison.** For two symbols `b₁, b₂ ≠ b₀`, the event that the likelihood
does not drop under the translation `u` has mass at most `exp(-E / (16 |β|²))`, where `E` is the
energy of `u` on the coordinates of `b₁` and `b₂`. -/
theorem mass_likeli_le (hq : 3 ≤ q) {b₁ b₂ : β} (h₁ : b₁ ≠ b₀) (h₂ : b₂ ≠ b₀)
    (u : P × β → ZMod q) :
    ∑ ξ : P × β → ZMod q, (if likeli b₀ ξ ≤ likeli b₀ (ξ - u) then
      Complex.normSq (torusFourier (prodAmpO b₀) ξ) else 0) ≤
      Real.exp (-(∑ e, (‖1 - (ZMod.stdAddChar (u (e, b₁)) : ℂ)‖ ^ 2 +
        ‖1 - (ZMod.stdAddChar (u (e, b₂)) : ℂ)‖ ^ 2)) / (16 * cardR β ^ 2)) := by
  set χ : Bool → AddChar (β → ZMod q) ℂ := fun b =>
    (ZMod.stdAddChar : AddChar (ZMod q) ℂ).compAddMonoidHom
      (Pi.evalAddMonoidHom (fun _ => ZMod q) (if b = true then b₂ else b₁)) with hχ
  have hb : ∀ b : Bool, (if b = true then b₂ else b₁) ≠ b₀ := by
    intro b
    cases b
    · exact h₁
    · exact h₂
  have h := ProductOverlap.product_overlap_test (P := P) (cardR_pos b₀) (symF (q := q) b₀) χ
    symF_nonneg (sum_symF_sq (by omega)) (fun b y => norm_stdAddChar _)
    (fun b => sym_moment hq (hb b)) (fun e => slc u e)
  have hl : ∑ ξ : P × β → ZMod q, (if likeli b₀ ξ ≤ likeli b₀ (ξ - u) then
      Complex.normSq (torusFourier (prodAmpO b₀) ξ) else 0) =
      ∑ ξ : P → β → ZMod q,
        (if ∏ e, symF b₀ (ξ e) ≤ ∏ e, symF b₀ (ξ e - slc u e) then (∏ e, symF b₀ (ξ e)) ^ 2
          else 0) := by
    rw [← Equiv.sum_comp (Equiv.curry P β (ZMod q)).symm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [normSq_torusFourier_prodAmpO]
    rfl
  rw [hl]
  exact h

end Product

end

end CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower.ZeroError
