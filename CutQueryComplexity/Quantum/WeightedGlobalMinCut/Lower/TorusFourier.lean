import CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower.PhaseDiameter
import CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower.ConvexHybrid
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

set_option autoImplicit false

/-! # The Fourier transform on the torus of nuisance variables

`torusF` is the normalized Fourier transform on `𝕋 = κ → ℤ/q`, with `torusF_parseval`. Multiplying
by a character translates the transform (`torusF_chi_mul`), so a phase oracle on an input in `𝕋`
is a translation on the Fourier side. `physRun` is the circuit run on one input of `𝕋`.
`torus_transfer`: the transform of the input-weighted runs is exactly the run of the abstract
`PhaseModel` from the transformed amplitude.
-/

open scoped Matrix
open QuantumQueryComplexity

namespace CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower

noncomputable section

variable {κ : Type} [Fintype κ] [DecidableEq κ] {q : ℕ} [NeZero q]

/-- The pairing of two points of the torus. -/
def pair (η U : κ → ZMod q) : ZMod q := ∑ k, η k * U k

omit [DecidableEq κ] [NeZero q] in
theorem pair_sub_left (η t U : κ → ZMod q) : pair (η - t) U = pair η U - pair t U := by
  simp only [pair, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

omit [DecidableEq κ] [NeZero q] in
theorem pair_sub_right (η U V : κ → ZMod q) : pair η (U - V) = pair η U - pair η V := by
  simp only [pair, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

omit [DecidableEq κ] [NeZero q] in
theorem pair_add_right (η U V : κ → ZMod q) : pair η (U + V) = pair η U + pair η V := by
  simp only [pair, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Orthogonality on the torus. -/
theorem sum_chi_pair (V : κ → ZMod q) :
    ∑ η : κ → ZMod q, (ZMod.stdAddChar (pair η V) : ℂ) =
      if V = 0 then (Fintype.card (κ → ZMod q) : ℂ) else 0 := by
  have h := Finset.prod_univ_sum (fun _ : κ => (Finset.univ : Finset (ZMod q)))
    (fun k x => (ZMod.stdAddChar (x * V k) : ℂ))
  rw [Fintype.piFinset_univ] at h
  have hl : ∑ η : κ → ZMod q, (ZMod.stdAddChar (pair η V) : ℂ) =
      ∏ k, ∑ x : ZMod q, (ZMod.stdAddChar (x * V k) : ℂ) := by
    rw [h]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [pair, stdAddChar_sum]
  rw [hl]
  have hone : ∀ b : ZMod q, ∑ x : ZMod q, (ZMod.stdAddChar (x * b) : ℂ) =
      if b = 0 then (q : ℂ) else 0 := by
    intro b
    have h' := AddChar.sum_mulShift (R := ZMod q) (ψ := (ZMod.stdAddChar : AddChar (ZMod q) ℂ)) b
      (ZMod.isPrimitive_stdAddChar q)
    rw [ZMod.card] at h'
    rw [h']
    split_ifs <;> simp
  simp only [hone]
  by_cases hV : V = 0
  · subst hV
    simp [ZMod.card]
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp hV
    have hk' : V k ≠ 0 := hk
    simp only [hV, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk'])

/-- The normalized Fourier transform on the torus. -/
def torusF (f : (κ → ZMod q) → ℂ) (η : κ → ZMod q) : ℂ :=
  ((Real.sqrt (Fintype.card (κ → ZMod q)))⁻¹ : ℝ) *
    ∑ U, (ZMod.stdAddChar (-pair η U) : ℂ) * f U

theorem star_stdAddChar (x : ZMod q) : star (ZMod.stdAddChar x : ℂ) = ZMod.stdAddChar (-x) := by
  rw [AddChar.map_neg_eq_inv, Complex.star_def, Complex.inv_def]
  have h := norm_stdAddChar x
  simp [Complex.normSq_eq_norm_sq, h]

/-- **Parseval** on the torus. -/
theorem torusF_parseval (f : (κ → ZMod q) → ℂ) :
    ∑ η, Complex.normSq (torusF f η) = ∑ U, Complex.normSq (f U) := by
  have hN : (0 : ℝ) < Fintype.card (κ → ZMod q) := by
    exact_mod_cast Fintype.card_pos
  set N : ℝ := ((Fintype.card (κ → ZMod q) : ℕ) : ℝ) with hNdef
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hscale : (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * (((Real.sqrt N)⁻¹ : ℝ) : ℂ) = (N : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hN.le]
    push_cast
    rfl
  have hpt : ∀ η, ((Complex.normSq (torusF f η) : ℝ) : ℂ) =
      (N : ℂ)⁻¹ * ∑ U, ∑ V, (ZMod.stdAddChar (pair η (V - U)) : ℂ) * (f U * star (f V)) := by
    intro η
    rw [Complex.normSq_eq_conj_mul_self, mul_comm]
    simp only [torusF, map_mul, Complex.conj_ofReal, map_sum]
    calc _ = ((((Real.sqrt N)⁻¹ : ℝ) : ℂ) * (((Real.sqrt N)⁻¹ : ℝ) : ℂ)) *
          ((∑ U, (ZMod.stdAddChar (-pair η U) : ℂ) * f U) *
            ∑ V, (starRingEnd ℂ) (ZMod.stdAddChar (-pair η V) : ℂ) * (starRingEnd ℂ) (f V)) := by
          simp only [hNdef]
          ring
      _ = _ := by
          rw [hscale, Finset.sum_mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun V _ => ?_
          have hc : (starRingEnd ℂ) (ZMod.stdAddChar (-pair η V) : ℂ) =
              ZMod.stdAddChar (pair η V) := by
            have := star_stdAddChar (q := q) (-pair η V)
            rw [neg_neg] at this
            exact this
          have hadd : (ZMod.stdAddChar (pair η (V - U)) : ℂ) =
              ZMod.stdAddChar (-pair η U) * ZMod.stdAddChar (pair η V) := by
            rw [← AddChar.map_add_eq_mul, pair_sub_right]
            congr 1
            ring
          rw [hc, hadd]
          simp only [Complex.star_def]
          ring
  have hsum : ((∑ η, Complex.normSq (torusF f η) : ℝ) : ℂ) =
      ((∑ U, Complex.normSq (f U) : ℝ) : ℂ) := by
    push_cast
    simp only [hpt]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hin : ∀ U, ∑ η : κ → ZMod q, ∑ V, (ZMod.stdAddChar (pair η (V - U)) : ℂ) *
        (f U * star (f V)) = (N : ℂ) * ((Complex.normSq (f U) : ℝ) : ℂ) := by
      intro U
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, sum_chi_pair]
      rw [Finset.sum_eq_single U]
      · simp only [sub_self, ite_true, hNdef]
        rw [Complex.normSq_eq_conj_mul_self]
        simp only [Complex.star_def]
        push_cast
        ring
      · intro V _ hV
        simp [sub_ne_zero.mpr hV]
      · simp
    simp only [hin, ← Finset.mul_sum]
    rw [← mul_assoc, inv_mul_cancel₀ hNC, one_mul]
  exact_mod_cast hsum

/-- **A character translates the transform.** -/
theorem torusF_chi_mul (t : κ → ZMod q) (f : (κ → ZMod q) → ℂ) (η : κ → ZMod q) :
    torusF (fun U => (ZMod.stdAddChar (pair t U) : ℂ) * f U) η = torusF f (η - t) := by
  simp only [torusF]
  congr 1
  refine Finset.sum_congr rfl fun U _ => ?_
  have e : (ZMod.stdAddChar (-pair (η - t) U) : ℂ) =
      ZMod.stdAddChar (-pair η U) * ZMod.stdAddChar (pair t U) := by
    rw [← AddChar.map_add_eq_mul, pair_sub_left]
    congr 1
    ring
  rw [e]
  ring

theorem torusF_const_mul (a : ℂ) (f : (κ → ZMod q) → ℂ) (η : κ → ZMod q) :
    torusF (fun U => a * f U) η = a * torusF f η := by
  simp only [torusF]
  rw [mul_left_comm, Finset.mul_sum (a := a)]
  congr 1
  exact Finset.sum_congr rfl fun U _ => by ring

theorem torusF_mul_const (a : ℂ) (f : (κ → ZMod q) → ℂ) (η : κ → ZMod q) :
    torusF (fun U => f U * a) η = torusF f η * a := by
  simp only [torusF, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun U _ => ?_
  ring

theorem torusF_sum {α : Type} (s : Finset α) (f : α → (κ → ZMod q) → ℂ) (η : κ → ZMod q) :
    torusF (fun U => ∑ a ∈ s, f a U) η = ∑ a ∈ s, torusF (f a) η := by
  simp only [torusF, Finset.mul_sum]
  rw [Finset.sum_comm]

section Transfer

variable {Lab ι X : Type} [Fintype Lab] [Fintype ι] [Fintype X] [DecidableEq X]
  (D : PhaseModel (κ → ZMod q) Lab ι) (gate : ℕ → Matrix X X ℂ) (lab : ℕ → X → Lab)

/-- The phase of a label on the input `U` of the torus. -/
def inPhase (U : κ → ZMod q) (c : Option ι) (l : Lab) : ℂ :=
  D.phase l c * ZMod.stdAddChar (pair (D.shift l) U)

/-- The circuit run on one input of the torus: phase queries, no translation. -/
def physRun (φ₀ : X → ℂ) (U : κ → ZMod q) (c : Option ι) : ℕ → X → ℂ
  | 0 => φ₀
  | k + 1 => gate k *ᵥ fun p => inPhase D U c (lab k p) * physRun φ₀ U c k p

omit [Fintype Lab] [Fintype ι] [DecidableEq X] in
/-- **Transfer.** The transform of the input-weighted runs is the run of the phase model from the
transformed amplitude. -/
theorem torus_transfer (φ₀ : X → ℂ) (g : (κ → ZMod q) → ℂ) (c : Option ι) (k : ℕ)
    (η : κ → ZMod q) (p : X) :
    torusF (fun U => g U * physRun D gate lab φ₀ U c k p) η =
      D.run gate lab c (fun ξ x => torusF g ξ * φ₀ x) k η p := by
  induction k generalizing η p with
  | zero => exact torusF_mul_const _ _ _
  | succ k ih =>
      simp only [physRun, PhaseModel.run, Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [torusF_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have e : (fun U => g U * (gate k p r * (inPhase D U c (lab k r) *
          physRun D gate lab φ₀ U c k r))) =
          fun U => gate k p r * (D.phase (lab k r) c *
            ((ZMod.stdAddChar (pair (D.shift (lab k r)) U) : ℂ) *
              (g U * physRun D gate lab φ₀ U c k r))) := by
        funext U
        simp only [inPhase]
        ring
      rw [e, torusF_const_mul, torusF_const_mul, torusF_chi_mul, ih]
      rfl

end Transfer

section MulVec

variable {X : Type} [Fintype X]

/-- A gate on `X` commutes with the transform on the torus. -/
theorem torusF_mulVec (G : Matrix X X ℂ) (f : (κ → ZMod q) → X → ℂ) (η : κ → ZMod q) (p : X) :
    (G *ᵥ fun r => torusF (fun U => f U r) η) p = torusF (fun U => (G *ᵥ f U) p) η := by
  simp only [Matrix.mulVec, dotProduct]
  rw [torusF_sum]
  exact Finset.sum_congr rfl fun r _ => (torusF_const_mul _ _ _).symm

end MulVec

section Energy

/-- The product amplitude of a one-coordinate profile. -/
def prodAmp (g₀ : ZMod q → ℝ) (U : κ → ZMod q) : ℝ := ∏ k, g₀ (U k)

theorem sum_prod_coord (f : κ → ZMod q → ℝ) :
    ∑ U : κ → ZMod q, ∏ k, f k (U k) = ∏ k, ∑ x, f k x := by
  have h := Finset.prod_univ_sum (fun _ : κ => (Finset.univ : Finset (ZMod q))) f
  rw [Fintype.piFinset_univ] at h
  exact h.symm

theorem sum_prodAmp_sq (g₀ : ZMod q → ℝ) (hg : ∑ x, g₀ x ^ 2 = 1) :
    ∑ U : κ → ZMod q, prodAmp g₀ U ^ 2 = 1 := by
  simp only [prodAmp, ← Finset.prod_pow]
  rw [sum_prod_coord (fun _ x => g₀ x ^ 2)]
  simp [hg]

omit [NeZero q] in
theorem pair_single (η : κ → ZMod q) (k₀ : κ) : pair η (Pi.single k₀ 1) = η k₀ := by
  simp [pair, Pi.single_apply]

/-- Translating the input by a unit vector multiplies the transform by a character. -/
theorem torusF_translate (f : (κ → ZMod q) → ℂ) (k₀ : κ) (η : κ → ZMod q) :
    torusF (fun U => f (U + Pi.single k₀ 1)) η =
      (ZMod.stdAddChar (η k₀) : ℂ) * torusF f η := by
  simp only [torusF]
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight (Pi.single k₀ 1)) _ _ fun U => ?_
  have e : (ZMod.stdAddChar (-pair η U) : ℂ) =
      ZMod.stdAddChar (η k₀) * ZMod.stdAddChar (-pair η (U + Pi.single k₀ 1)) := by
    rw [← AddChar.map_add_eq_mul, pair_add_right, pair_single]
    congr 1
    ring
  simp only [Equiv.coe_addRight]
  rw [e]
  ring

theorem torusF_sub (f h : (κ → ZMod q) → ℂ) (η : κ → ZMod q) :
    torusF (fun U => f U - h U) η = torusF f η - torusF h η := by
  simp only [torusF, mul_sub, Finset.sum_sub_distrib]

/-- **The energy of one coordinate** under the squared transform of a product amplitude. -/
theorem energy_coord (g₀ : ZMod q → ℝ) (hg : ∑ x, g₀ x ^ 2 = 1) (k₀ : κ) :
    ∑ η : κ → ZMod q, Complex.normSq (torusF (fun U => (prodAmp g₀ U : ℂ)) η) *
        ‖1 - (ZMod.stdAddChar (η k₀) : ℂ)‖ ^ 2 =
      ∑ x, (g₀ x - g₀ (x + 1)) ^ 2 := by
  set G : (κ → ZMod q) → ℝ := prodAmp g₀ with hG
  have hpt : ∀ η : κ → ZMod q, Complex.normSq (torusF (fun U => (G U : ℂ)) η) *
      ‖1 - (ZMod.stdAddChar (η k₀) : ℂ)‖ ^ 2 =
      Complex.normSq (torusF (fun U => (G U : ℂ) - (G (U + Pi.single k₀ 1) : ℂ)) η) := by
    intro η
    rw [torusF_sub, torusF_translate (fun U => (G U : ℂ)) k₀ η]
    have e : torusF (fun U => (G U : ℂ)) η -
        (ZMod.stdAddChar (η k₀) : ℂ) * torusF (fun U => (G U : ℂ)) η =
        (1 - (ZMod.stdAddChar (η k₀) : ℂ)) * torusF (fun U => (G U : ℂ)) η := by ring
    rw [e, Complex.normSq_mul, Complex.normSq_eq_norm_sq (1 - _)]
    ring
  simp only [hpt]
  rw [torusF_parseval]
  have hreal : ∀ U, Complex.normSq ((G U : ℂ) - (G (U + Pi.single k₀ 1) : ℂ)) =
      (G U - G (U + Pi.single k₀ 1)) ^ 2 := by
    intro U
    rw [← Complex.ofReal_sub, Complex.normSq_ofReal]
    ring
  simp only [hreal, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h₁ : ∑ U : κ → ZMod q, G U ^ 2 = 1 := sum_prodAmp_sq g₀ hg
  have h₂ : ∑ U : κ → ZMod q, G (U + Pi.single k₀ 1) ^ 2 = 1 := by
    rw [← h₁]
    exact Equiv.sum_comp (Equiv.addRight (Pi.single k₀ 1 : κ → ZMod q)) (fun U => G U ^ 2)
  have h₃ : ∑ U : κ → ZMod q, 2 * G U * G (U + Pi.single k₀ 1) =
      2 * ∑ x, g₀ x * g₀ (x + 1) := by
    have hprod : ∀ U : κ → ZMod q, G U * G (U + Pi.single k₀ 1) =
        ∏ k, (fun k x => g₀ x * g₀ (x + (Pi.single k₀ 1 : κ → ZMod q) k)) k (U k) := by
      intro U
      simp only [hG, prodAmp, Pi.add_apply, Finset.prod_mul_distrib]
    simp only [mul_assoc, ← Finset.mul_sum, hprod]
    rw [sum_prod_coord (fun k x => g₀ x * g₀ (x + (Pi.single k₀ 1 : κ → ZMod q) k))]
    congr 1
    rw [Finset.prod_eq_single k₀]
    · simp
    · intro k _ hk
      simp [hk, ← sq, hg]
    · simp
  have h₄ : ∑ x, g₀ (x + 1) ^ 2 = 1 := by
    rw [← hg]
    exact Equiv.sum_comp (Equiv.addRight (1 : ZMod q)) (fun x => g₀ x ^ 2)
  have h₅ : ∑ x, 2 * g₀ x * g₀ (x + 1) = 2 * ∑ x, g₀ x * g₀ (x + 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h₁, h₂, h₃, hg, h₄, h₅]

/-- The total energy of a point of the torus. -/
def energy (η : κ → ZMod q) : ℝ := ∑ k, ‖1 - (ZMod.stdAddChar (η k) : ℂ)‖ ^ 2

/-- **Markov.** The squared transform of a product amplitude puts little mass on high energy. -/
theorem mass_high_energy_le (g₀ : ZMod q → ℝ) (hg : ∑ x, g₀ x ^ 2 = 1) {R B : ℝ}
    (hR : ∑ x, (g₀ x - g₀ (x + 1)) ^ 2 ≤ R) (hB : 0 < B) :
    ∑ η ∈ Finset.univ.filter (fun η : κ → ZMod q => ¬ energy η ≤ B),
        Complex.normSq (torusF (fun U => (prodAmp g₀ U : ℂ)) η) ≤
      Fintype.card κ * R / B := by
  set A : (κ → ZMod q) → ℝ := fun η => Complex.normSq (torusF (fun U => (prodAmp g₀ U : ℂ)) η)
    with hA
  have hA0 : ∀ η, 0 ≤ A η := fun η => Complex.normSq_nonneg _
  have hE0 : ∀ η : κ → ZMod q, 0 ≤ energy η := fun η =>
    Finset.sum_nonneg fun _ _ => by positivity
  have htotal : ∑ η, A η * energy η ≤ Fintype.card κ * R := by
    simp only [energy, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ k, ∑ η, A η * ‖1 - (ZMod.stdAddChar (η k) : ℂ)‖ ^ 2
        = ∑ k : κ, ∑ x, (g₀ x - g₀ (x + 1)) ^ 2 :=
          Finset.sum_congr rfl fun k _ => energy_coord g₀ hg k
      _ ≤ ∑ _k : κ, R := Finset.sum_le_sum fun _ _ => hR
      _ = Fintype.card κ * R := by simp [Finset.card_univ]
  have hle : B * ∑ η ∈ Finset.univ.filter (fun η : κ → ZMod q => ¬ energy η ≤ B), A η ≤
      ∑ η, A η * energy η := by
    rw [Finset.mul_sum]
    calc ∑ η ∈ Finset.univ.filter (fun η : κ → ZMod q => ¬ energy η ≤ B), B * A η
        ≤ ∑ η ∈ Finset.univ.filter (fun η : κ → ZMod q => ¬ energy η ≤ B), A η * energy η := by
          refine Finset.sum_le_sum fun η hη => ?_
          have h := not_le.mp (Finset.mem_filter.mp hη).2
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left h.le (hA0 η)
      _ ≤ ∑ η, A η * energy η :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun η _ _ => mul_nonneg (hA0 η) (hE0 η)
  rw [le_div_iff₀ hB, mul_comm]
  exact hle.trans htotal

end Energy

end

end CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower
