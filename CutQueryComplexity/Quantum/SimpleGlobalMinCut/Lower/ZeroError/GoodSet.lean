import CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower.ZeroError.Basic
import CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower.ZeroError.MinCut
import QuantumQueryComplexity.Quantum.LowerBound.PhaseMatrix

set_option autoImplicit false

/-! # The block oracle and the good set

`blockFam N q` is the affine family of `QuantumQueryComplexity` (`PhaseSupport.lean`) for the regular
hard family: its nuisance coordinates are the block symbols of the unprotected pairs, its parameters
are the switches. At the encoding of an input `h` and a switch set `S`, its oracle input is the cut
table of the hard graph in `ℤ/q` (`blockFam_input`).

A label with shore `A` and answer frequency `c` has the exponent matrix `D_ij = 2 c u_i v_j`
(`dE`). It translates the coordinates of `B₊` and `B₋` of the unprotected pair `i < j` by `D_ij`
and `D_ji`, and its frequency at the switch `i` is `-D_ii`.

The good set `goodSet L θ` keeps the points at which every comparison of large observed energy, over
**all** pairs of length-`L` histories, goes the right way. It is a single global test.

* `mass_not_good`: it misses mass at most `|labels|^{2L} exp(-θ / (16 |Block|²))`;
* `obsEnergy_le_of_good`: two histories that start in the good set and end at the same point have
  observed energy at most `θ`;
* `offdiag_le`: with the protected pairs, the total off-diagonal energy is at most `θ + 36 m`.
-/

open CutQueryComplexity QuantumQueryComplexity QuantumQueryComplexity.CyclicCharacter

namespace CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower.ZeroError

noncomputable section
open scoped Classical

section Oracle

variable (N q : ℕ)

/-- **The block oracle** as an affine family of inputs over `ℤ/q`. -/
def blockFam : AffineFamily (Finset (Fin N)) (UPairs (N / 8) × Block) (Fin (2 * (N / 8))) q where
  base A := ((zbase (zInd A) : ℤ) : ZMod q)
  nuis A x := ((pairCoef (zInd A) x.1.1.1 x.1.1.2 x.2 : ℤ) : ZMod q)
  param A i := ((-2 * uC (zInd A) i * vC (zInd A) i : ℤ) : ZMod q)

/-- The cut table of a graph in `ℤ/q`. -/
def cutZ (G : _root_.SimpleGraph (Fin N)) (A : Finset (Fin N)) : ZMod q :=
  ((CutQueryComplexity.SimpleGraph.toCapacity G).cut A : ZMod q)

variable {N q}

/-- **The legal inputs**: at the encoding of `h` and the Boolean point of `S` the oracle input is
the cut table of the hard graph. -/
theorem blockFam_input (h : Noise (N / 8)) (S : Finset (Fin (2 * (N / 8)))) :
    (blockFam N q).input (encF B₀ h) (boolPt S) = cutZ N q (hardGraph N h S) := by
  funext A
  rw [cutZ, hardGraph_cut h S A]
  rfl

/-- A label: an address and an answer frequency, or an idle or blank query. -/
abbrev BLab (N q : ℕ) := Option (Finset (Fin N) × ZMod q)

/-- The row factor `2 c u_i` of a label. -/
def rowF (l : BLab N q) (i : Fin (2 * (N / 8))) : ZMod q :=
  match l with
  | none => 0
  | some (A, c) => 2 * c * ((uC (zInd A) i : ℤ) : ZMod q)

/-- The column factor `v_j` of a label. -/
def colF (l : BLab N q) (j : Fin (2 * (N / 8))) : ZMod q :=
  match l with
  | none => 0
  | some (A, _) => ((vC (zInd A) j : ℤ) : ZMod q)

/-- The exponent matrix `D_ij = 2 c u_i v_j` of a label. -/
def dE (l : BLab N q) (i j : Fin (2 * (N / 8))) : ZMod q := rowF l i * colF l j

theorem shift_Bp (l : BLab N q) (e : UPairs (N / 8)) :
    (blockFam N q).shift l (e, Bp) = dE l e.1.1 e.1.2 := by
  rcases l with _ | ⟨A, c⟩
  · simp [AffineFamily.shift, dE, rowF]
  · simp only [AffineFamily.shift, blockFam, dE, rowF, colF, pairCoef_Bp]
    push_cast
    ring

theorem shift_Bm (l : BLab N q) (e : UPairs (N / 8)) :
    (blockFam N q).shift l (e, Bm) = dE l e.1.2 e.1.1 := by
  rcases l with _ | ⟨A, c⟩
  · simp [AffineFamily.shift, dE, rowF]
  · simp only [AffineFamily.shift, blockFam, dE, rowF, colF, pairCoef_Bm]
    push_cast
    ring

theorem freq_eq (l : BLab N q) (i : Fin (2 * (N / 8))) :
    (blockFam N q).freq l i = -dE l i i := by
  rcases l with _ | ⟨A, c⟩
  · simp [AffineFamily.freq, dE, rowF]
  · simp only [AffineFamily.freq, blockFam, dE, rowF, colF]
    push_cast
    ring

/-- The exponent matrix of a history. -/
def tE {L : ℕ} (h : Fin L → BLab N q) (i j : Fin (2 * (N / 8))) : ZMod q := ∑ r, dE (h r) i j

/-- The translation of a history. -/
def sE {L : ℕ} (h : Fin L → BLab N q) : UPairs (N / 8) × Block → ZMod q :=
  ∑ r, (blockFam N q).shift (h r)

theorem sE_Bp {L : ℕ} (h : Fin L → BLab N q) (e : UPairs (N / 8)) :
    sE h (e, Bp) = tE h e.1.1 e.1.2 := by
  simp only [sE, Finset.sum_apply, shift_Bp, tE]

theorem sE_Bm {L : ℕ} (h : Fin L → BLab N q) (e : UPairs (N / 8)) :
    sE h (e, Bm) = tE h e.1.2 e.1.1 := by
  simp only [sE, Finset.sum_apply, shift_Bm, tE]

theorem sum_freq {L : ℕ} (h : Fin L → BLab N q) (i : Fin (2 * (N / 8))) :
    (∑ r, (blockFam N q).freq (h r)) i = -tE h i i := by
  simp only [Finset.sum_apply, freq_eq, tE, Finset.sum_neg_distrib]

end Oracle

section Good

variable {N q : ℕ} [NeZero q]

/-- The energy of a translation on the observed coordinates `B₊` and `B₋`. -/
def obsEnergy (u : UPairs (N / 8) × Block → ZMod q) : ℝ :=
  ∑ e, (‖1 - (ZMod.stdAddChar (u (e, Bp)) : ℂ)‖ ^ 2 +
    ‖1 - (ZMod.stdAddChar (u (e, Bm)) : ℂ)‖ ^ 2)

theorem norm_chord_neg (x : ZMod q) :
    ‖1 - (ZMod.stdAddChar (-x) : ℂ)‖ = ‖1 - (ZMod.stdAddChar x : ℂ)‖ := by
  rw [← star_stdAddChar x]
  have : (1 : ℂ) - star (ZMod.stdAddChar x : ℂ) = star (1 - (ZMod.stdAddChar x : ℂ)) := by simp
  rw [this, norm_star]

theorem obsEnergy_neg (u : UPairs (N / 8) × Block → ZMod q) : obsEnergy (-u) = obsEnergy u := by
  simp only [obsEnergy, Pi.neg_apply, norm_chord_neg]

/-- **The good set**: for all pairs of length-`L` histories whose translations differ by observed
energy above `θ`, the likelihood strictly drops. -/
def goodSet (N q : ℕ) [NeZero q] (L : ℕ) (θ : ℝ) : Set (UPairs (N / 8) × Block → ZMod q) :=
  {ξ | ∀ h h' : Fin L → BLab N q, θ < obsEnergy (sE h' - sE h) →
    likeli B₀ (ξ - (sE h' - sE h)) < likeli B₀ ξ}

/-- **The good set has almost all the mass.** -/
theorem mass_not_good (hq : 3 ≤ q) (L : ℕ) (θ : ℝ) :
    ∑ ξ ∈ Finset.univ.filter (fun ξ => ξ ∉ goodSet N q L θ),
      Complex.normSq (torusFourier (prodAmpO B₀) ξ) ≤
      (Fintype.card (BLab N q) : ℝ) ^ (2 * L) *
        Real.exp (-θ / (16 * cardR Block ^ 2)) := by
  set m : (UPairs (N / 8) × Block → ZMod q) → ℝ := fun ξ =>
    Complex.normSq (torusFourier (prodAmpO B₀) ξ) with hm
  have hm0 : ∀ ξ, 0 ≤ m ξ := fun ξ => Complex.normSq_nonneg _
  set Bd : (Fin L → BLab N q) → (Fin L → BLab N q) → (UPairs (N / 8) × Block → ZMod q) → ℝ :=
    fun h h' ξ => if θ < obsEnergy (sE h' - sE h) ∧
      likeli B₀ ξ ≤ likeli B₀ (ξ - (sE h' - sE h)) then m ξ else 0 with hBd
  have hBd0 : ∀ h h' ξ, 0 ≤ Bd h h' ξ := fun h h' ξ => by
    simp only [hBd]
    split_ifs
    · exact hm0 ξ
    · exact le_rfl
  have hcover : ∀ ξ ∈ Finset.univ.filter (fun ξ => ξ ∉ goodSet N q L θ),
      m ξ ≤ ∑ h, ∑ h', Bd h h' ξ := by
    intro ξ hξ
    have hnot : ξ ∉ goodSet N q L θ := (Finset.mem_filter.mp hξ).2
    simp only [goodSet, Set.mem_ofPred_eq, not_forall, not_lt] at hnot
    obtain ⟨h, h', hθ, hcmp⟩ := hnot
    have h₁ : Bd h h' ξ = m ξ := ite_eq_left ⟨hθ, hcmp⟩
    calc m ξ = Bd h h' ξ := h₁.symm
      _ ≤ ∑ h'', Bd h h'' ξ := Finset.single_le_sum (f := fun h'' => Bd h h'' ξ)
          (fun h'' _ => hBd0 h h'' ξ) (Finset.mem_univ h')
      _ ≤ ∑ h₂, ∑ h'', Bd h₂ h'' ξ := Finset.single_le_sum (f := fun h₂ => ∑ h'', Bd h₂ h'' ξ)
          (fun h₂ _ => Finset.sum_nonneg fun h'' _ => hBd0 h₂ h'' ξ) (Finset.mem_univ h)
  have hone : ∀ h h' : Fin L → BLab N q,
      ∑ ξ, Bd h h' ξ ≤ Real.exp (-θ / (16 * cardR Block ^ 2)) := by
    intro h h'
    have hb : 0 < 16 * cardR Block ^ 2 := by
      have := cardR_pos B₀
      positivity
    by_cases hθ : θ < obsEnergy (sE h' - sE h)
    · have h₁ := mass_likeli_le (P := UPairs (N / 8)) hq Bp_ne Bm_ne (sE h' - sE h)
      refine le_trans (le_of_eq ?_) (h₁.trans ?_)
      · refine Finset.sum_congr rfl fun ξ _ => ?_
        simp only [hBd, hθ, true_and, hm]
      · refine Real.exp_le_exp.mpr ?_
        rw [div_le_div_iff_of_pos_right hb]
        exact neg_le_neg hθ.le
    · have hz : ∀ ξ, Bd h h' ξ = 0 := fun ξ => ite_eq_right fun hh => hθ hh.1
      simp only [hz, Finset.sum_const_zero]
      positivity
  calc ∑ ξ ∈ Finset.univ.filter (fun ξ => ξ ∉ goodSet N q L θ), m ξ
      ≤ ∑ ξ ∈ Finset.univ.filter (fun ξ => ξ ∉ goodSet N q L θ), ∑ h, ∑ h', Bd h h' ξ :=
        Finset.sum_le_sum hcover
    _ ≤ ∑ ξ, ∑ h, ∑ h', Bd h h' ξ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ξ _ _ =>
          Finset.sum_nonneg fun h _ => Finset.sum_nonneg fun h' _ => hBd0 h h' ξ
    _ = ∑ h, ∑ h', ∑ ξ, Bd h h' ξ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun h _ => Finset.sum_comm
    _ ≤ ∑ _h : Fin L → BLab N q, ∑ _h' : Fin L → BLab N q,
          Real.exp (-θ / (16 * cardR Block ^ 2)) :=
        Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun h' _ => hone h h'
    _ = _ := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul,
          Fintype.card_fun, Fintype.card_fin]
        push_cast
        ring

/-- **Opposite strict comparisons contradict each other**: two histories that start in the good set
and end at the same point have observed energy at most `θ`. -/
theorem obsEnergy_le_of_good {L : ℕ} {θ : ℝ} {η : UPairs (N / 8) × Block → ZMod q}
    {h h' : Fin L → BLab N q} (hG : η - sE h ∈ goodSet N q L θ)
    (hG' : η - sE h' ∈ goodSet N q L θ) : obsEnergy (sE h' - sE h) ≤ θ := by
  by_contra hlt
  push Not at hlt
  have h₁ := hG h h' hlt
  have hlt' : θ < obsEnergy (sE h - sE h') := by
    rw [← neg_sub (sE h') (sE h), obsEnergy_neg]
    exact hlt
  have h₂ := hG' h' h hlt'
  have e₁ : η - sE h - (sE h' - sE h) = η - sE h' := by abel
  have e₂ : η - sE h' - (sE h - sE h') = η - sE h := by abel
  rw [e₁] at h₁
  rw [e₂] at h₂
  exact lt_asymm h₁ h₂

theorem sq_chord_le (x : ZMod q) : ‖1 - (ZMod.stdAddChar x : ℂ)‖ ^ 2 ≤ 4 := by
  have h : ‖1 - (ZMod.stdAddChar x : ℂ)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_stdAddChar, norm_one]
    norm_num
  have h0 := norm_nonneg (1 - (ZMod.stdAddChar x : ℂ))
  nlinarith

/-- **The total off-diagonal energy.** The protected pairs have bounded degree and add at most
`36 m`. -/
theorem offdiag_le (hk : 34 ≤ N / 8) {L : ℕ} (h h' : Fin L → BLab N q) :
    ∑ i, ∑ j, (if i ≠ j then
      ‖1 - (ZMod.stdAddChar (tE h' i j - tE h i j) : ℂ)‖ ^ 2 else 0) ≤
      obsEnergy (sE h' - sE h) + 36 * ((2 * (N / 8) : ℕ) : ℝ) := by
  set E : Fin (2 * (N / 8)) → Fin (2 * (N / 8)) → ℝ := fun i j =>
    ‖1 - (ZMod.stdAddChar (tE h' i j - tE h i j) : ℂ)‖ ^ 2 with hE
  have hE0 : ∀ i j, 0 ≤ E i j := fun i j => by simp only [hE]; positivity
  have hE4 : ∀ i j, E i j ≤ 4 := fun i j => sq_chord_le _
  have h₁ : ∑ i, ∑ j, (if i ≠ j then E i j else 0) =
      ∑ i, ∑ j, if i < j then E i j + E j i else 0 := by
    rw [← sum_offdiag]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j <;> simp [hij]
  have h₂ : ∀ i j, (if i < j then E i j + E j i else 0) =
      (if i < j ∧ ¬ prot i j then E i j + E j i else 0) +
        (if prot i j then E i j + E j i else 0) := by
    intro i j
    by_cases hp : prot i j
    · simp [hp, prot_lt hp]
    · simp [hp]
  have h₃ : ∑ i, ∑ j, (if i < j ∧ ¬ prot i j then E i j + E j i else 0) =
      obsEnergy (sE h' - sE h) := by
    rw [← Fintype.sum_prod_type' (f := fun i j =>
      if i < j ∧ ¬ prot i j then E i j + E j i else 0), ← Finset.sum_filter]
    refine (Finset.sum_subtype (F := (inferInstance : Fintype (UPairs (N / 8))))
      (Finset.univ.filter (fun p : Fin (2 * (N / 8)) × Fin (2 * (N / 8)) =>
        p.1 < p.2 ∧ ¬ prot p.1 p.2))
      (p := fun p => p.1 < p.2 ∧ ¬ prot p.1 p.2) (by simp)
      (fun p => E p.1 p.2 + E p.2 p.1)).trans ?_
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [hE, Pi.sub_apply, sE_Bp, sE_Bm]
  have h₄ : ∑ i, ∑ j, (if prot i j then E i j + E j i else 0) ≤
      36 * ((2 * (N / 8) : ℕ) : ℝ) := by
    calc ∑ i, ∑ j, (if prot i j then E i j + E j i else 0)
        = ∑ i, ∑ j, ((if prot i j then E i j else 0) + (if prot i j then E j i else 0)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> simp
      _ = ∑ i, ∑ j, (if prot i j then E i j else 0) + ∑ i, ∑ j, (if prot j i then E i j else 0) := by
          simp only [Finset.sum_add_distrib]
          congr 1
          exact Finset.sum_comm
      _ = ∑ i, ∑ j, ((if prot i j then E i j else 0) + (if prot j i then E i j else 0)) := by
          simp only [Finset.sum_add_distrib]
      _ ≤ ∑ i, ∑ j, (if prot i j ∨ prot j i then (4 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          by_cases hp : prot i j
          · have hnp : ¬ prot j i := fun hq => absurd (prot_lt hq) (not_lt_of_gt (prot_lt hp))
            simp [hp, hnp, hE4]
          · by_cases hp' : prot j i
            · simp [hp, hp', hE4]
            · simp [hp, hp']
      _ = ∑ _i : Fin (2 * (N / 8)), (DP (N / 8) : ℝ) * 4 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, card_prot hk i, nsmul_eq_mul]
      _ ≤ ∑ _i : Fin (2 * (N / 8)), (36 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hD : (DP (N / 8) : ℝ) ≤ 9 := by exact_mod_cast DP_le (N / 8)
          linarith
      _ = 36 * ((2 * (N / 8) : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  calc ∑ i, ∑ j, (if i ≠ j then E i j else 0)
      = ∑ i, ∑ j, (if i < j ∧ ¬ prot i j then E i j + E j i else 0) +
          ∑ i, ∑ j, (if prot i j then E i j + E j i else 0) := by
        rw [h₁]
        simp only [h₂, Finset.sum_add_distrib]
    _ ≤ obsEnergy (sE h' - sE h) + 36 * ((2 * (N / 8) : ℕ) : ℝ) := by
        rw [h₃]
        linarith

end Good

end

end CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower.ZeroError
