import CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower.SimpleModel

set_option autoImplicit false

/-! # Typical histories and the terminal diameter

The uniform input has the product Fourier law of `PairLaw.lean`. For a set `S` of logical indices,
`fS S` is the square root of the mass of the pairs inside `S`, and `enS S u` is the off-diagonal
energy of a shift `u` on `S`. A shift of energy `E` makes the event `fS(ξ) ≤ fS(ξ - u)` have mass at
most `exp(-E / 144)` (`mass_cmp`).

On `S` a label is determined by its Fourier index and three bits per index of `S`, so there are at
most `(q 8^{|S|})^{2L}` different restrictions of a difference of two length-`L` histories. A
union bound over the sets `S` and these **local** restrictions gives one good set of mass at least
`1 - 10⁻⁴` (`mass_not_good`). If two histories are compatible with one point and their starts are
good, the two comparisons contradict each other unless the energy of the difference is at most
`thr` on every `S` (`enS_le_thr`). This is the hereditary hypothesis of `diagonal_phase_le`, with
`J = 2592 (L + log 2N)`, and gives the terminal diameter `typical_diameter`.
-/

open scoped Matrix
open QuantumQueryComplexity
open CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower

namespace CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower

noncomputable section
open scoped Classical

variable {N : ℕ}

/-- The two coordinates of an unordered pair. -/
def sliceOf (ξ : STorus N) (x : UPair (N / 6)) : Bool → ZMod (qS N) := fun b => ξ (x, b)

/-- The unordered pair lies inside `S`. -/
def inS (S : Finset (Fin (N / 6))) (x : UPair (N / 6)) : Prop := x.1.1 ∈ S ∧ x.1.2 ∈ S

/-- The square root of the mass of the pairs inside `S`. -/
def fS (S : Finset (Fin (N / 6))) (ξ : STorus N) : ℝ :=
  ∏ x, if inS S x then pairF (sliceOf ξ x) else 1

/-- The off-diagonal energy of a shift on `S`. -/
def enS (S : Finset (Fin (N / 6))) (u : STorus N) : ℝ :=
  ∑ x, if inS S x then
    ‖1 - (ZMod.stdAddChar (u (x, false)) : ℂ)‖ ^ 2 + ‖1 - (ZMod.stdAddChar (u (x, true)) : ℂ)‖ ^ 2
  else 0

theorem fS_nonneg (S : Finset (Fin (N / 6))) (ξ : STorus N) : 0 ≤ fS S ξ :=
  Finset.prod_nonneg fun x _ => by
    split_ifs
    · exact pairF_nonneg _
    · exact zero_le_one

theorem fS_congr (S : Finset (Fin (N / 6))) {ξ ξ' : STorus N}
    (h : ∀ x b, inS S x → ξ (x, b) = ξ' (x, b)) : fS S ξ = fS S ξ' := by
  refine Finset.prod_congr rfl fun x _ => ?_
  by_cases hx : inS S x
  · have : sliceOf ξ x = sliceOf ξ' x := funext fun b => h x b hx
    simp [hx, this]
  · simp [hx]

theorem enS_congr (S : Finset (Fin (N / 6))) {u u' : STorus N}
    (h : ∀ x b, inS S x → u (x, b) = u' (x, b)) : enS S u = enS S u' := by
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : inS S x
  · simp [hx, h x false hx, h x true hx]
  · simp [hx]

theorem norm_one_sub_chi_neg {q : ℕ} [NeZero q] (x : ZMod q) :
    ‖1 - (ZMod.stdAddChar (-x) : ℂ)‖ = ‖1 - (ZMod.stdAddChar x : ℂ)‖ := by
  rw [← star_stdAddChar x]
  have : (1 : ℂ) - star (ZMod.stdAddChar x : ℂ) = star (1 - (ZMod.stdAddChar x : ℂ)) := by
    simp
  rw [this, norm_star]

theorem enS_neg (S : Finset (Fin (N / 6))) (u : STorus N) : enS S (-u) = enS S u := by
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Pi.neg_apply, norm_one_sub_chi_neg]

/-- The product amplitude of the uniform legal input. -/
def gS : STorus N → ℂ := fun U => (inputAmp U : ℂ)

/-- A sum over the torus of a product over the pairs factors. -/
theorem sum_prod_slices (φ : UPair (N / 6) → (Bool → ZMod (qS N)) → ℝ) :
    ∑ ξ : STorus N, ∏ x, φ x (sliceOf ξ x) = ∏ x, ∑ y, φ x y := by
  have hprod := Finset.prod_univ_sum
    (fun _ : UPair (N / 6) => (Finset.univ : Finset (Bool → ZMod (qS N)))) φ
  rw [Fintype.piFinset_univ] at hprod
  rw [hprod, ← Equiv.sum_comp (Equiv.curry (UPair (N / 6)) Bool (ZMod (qS N))).symm]
  rfl

theorem normSq_torusF_gS (ξ : STorus N) :
    Complex.normSq (torusF gS ξ) = ∏ x, pairF (sliceOf ξ x) ^ 2 := by
  have h : torusF gS ξ = ∏ x, pairHat (sliceOf ξ x) := torusF_inputAmp ξ
  rw [h, map_prod]
  exact Finset.prod_congr rfl fun x _ => (pairF_sq_eq _).symm

/-- The legal amplitude has squared norm one. -/
theorem sum_normSq_gS (hq : 2 ≤ qS N) : ∑ U : STorus N, Complex.normSq (gS U) = 1 := by
  have hpt : ∀ U : STorus N, Complex.normSq (gS U) =
      ∏ x, Complex.normSq (pairAmp (sliceOf U x) : ℂ) := by
    intro U
    simp only [gS, inputAmp]
    push_cast
    rw [map_prod]
    rfl
  simp only [hpt]
  rw [sum_prod_slices (fun _ y => Complex.normSq (pairAmp y : ℂ))]
  simp only [sum_pairAmp_sq hq, Finset.prod_const_one]

/-- **The mass of one comparison.** The event `fS(ξ) ≤ fS(ξ - u)` has mass at most
`exp(-enS S u / 144)`. -/
theorem mass_cmp (hq : 3 ≤ qS N) (S : Finset (Fin (N / 6))) (u : STorus N) :
    ∑ ξ : STorus N, (if fS S ξ ≤ fS S (ξ - u) then Complex.normSq (torusF gS ξ) else 0) ≤
      Real.exp (-enS S u / 144) := by
  set φ : UPair (N / 6) → (Bool → ZMod (qS N)) → ℝ := fun x y =>
    if inS S x then pairF y * pairF (y - sliceOf u x) else pairF y ^ 2 with hφ
  have hφ0 : ∀ x y, 0 ≤ φ x y := fun x y => by
    simp only [hφ]
    split_ifs
    · exact mul_nonneg (pairF_nonneg _) (pairF_nonneg _)
    · positivity
  have hterm : ∀ ξ : STorus N,
      (if fS S ξ ≤ fS S (ξ - u) then Complex.normSq (torusF gS ξ) else 0) ≤
        ∏ x, φ x (sliceOf ξ x) := by
    intro ξ
    have hprod0 : 0 ≤ ∏ x, φ x (sliceOf ξ x) := Finset.prod_nonneg fun x _ => hφ0 x _
    split_ifs with hcmp
    · set R : ℝ := ∏ x, if inS S x then 1 else pairF (sliceOf ξ x) ^ 2 with hR
      have hR0 : 0 ≤ R := Finset.prod_nonneg fun x _ => by
        split_ifs
        · exact zero_le_one
        · positivity
      have h₁ : Complex.normSq (torusF gS ξ) = fS S ξ * fS S ξ * R := by
        rw [normSq_torusF_gS, hR, fS, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun x _ => ?_
        by_cases hx : inS S x
        · simp [hx, sq]
        · simp [hx]
      have h₂ : ∏ x, φ x (sliceOf ξ x) = fS S ξ * fS S (ξ - u) * R := by
        rw [hR, fS, fS, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun x _ => ?_
        have hsl : sliceOf (ξ - u) x = sliceOf ξ x - sliceOf u x := rfl
        by_cases hx : inS S x
        · simp [hφ, hx, hsl]
        · simp [hφ, hx]
      rw [h₁, h₂]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcmp (fS_nonneg S ξ)) hR0
    · exact hprod0
  have hsumφ : ∀ x, ∑ y, φ x y ≤ Real.exp (-(if inS S x then
      ‖1 - (ZMod.stdAddChar (u (x, false)) : ℂ)‖ ^ 2 +
        ‖1 - (ZMod.stdAddChar (u (x, true)) : ℂ)‖ ^ 2 else 0) / 144) := by
    intro x
    by_cases hx : inS S x
    · simp only [hφ, hx, ite_true]
      exact pair_affinity_le hq (sliceOf u x)
    · simp only [hφ, hx, ite_false]
      rw [sum_pairF_sq (by omega)]
      simp
  calc ∑ ξ : STorus N, (if fS S ξ ≤ fS S (ξ - u) then Complex.normSq (torusF gS ξ) else 0)
      ≤ ∑ ξ : STorus N, ∏ x, φ x (sliceOf ξ x) := Finset.sum_le_sum fun ξ _ => hterm ξ
    _ = ∏ x, ∑ y, φ x y := sum_prod_slices φ
    _ ≤ ∏ x, Real.exp (-(if inS S x then
          ‖1 - (ZMod.stdAddChar (u (x, false)) : ℂ)‖ ^ 2 +
            ‖1 - (ZMod.stdAddChar (u (x, true)) : ℂ)‖ ^ 2 else 0) / 144) :=
        Finset.prod_le_prod₀ (fun x _ => Finset.sum_nonneg fun y _ => hφ0 x y)
          (fun x _ => hsumφ x)
    _ = Real.exp (-enS S u / 144) := by
        rw [← Real.exp_sum]
        congr 1
        rw [enS, ← Finset.sum_neg_distrib, Finset.sum_div]

/-! ### Local restrictions of labels -/

/-- A label restricted to `S`: its Fourier index and three bits for each index of `S`. -/
abbrev LocL (N : ℕ) (S : Finset (Fin (N / 6))) := ZMod (qS N) × (↥S → Fin 3 → Bool)

/-- The bit of an index, with the default `0` outside `S`. -/
def extBit {S : Finset (Fin (N / 6))} (b : ↥S → Fin 3 → Bool) (i : Fin (N / 6)) (a : Fin 3) :
    ZMod (qS N) :=
  if h : i ∈ S then (if b ⟨i, h⟩ a = true then 1 else 0) else 0

/-- The exponent of a local label. -/
def locD {S : Finset (Fin (N / 6))} (l : LocL N S) (i j : Fin (N / 6)) : ZMod (qS N) :=
  ∑ a : Fin 3, (2 * l.1 * extBit l.2 i a) * (extBit l.2 j a - extBit l.2 j (a + 1))

/-- The shift of a sequence of `2L` local labels. -/
def locShift {S : Finset (Fin (N / 6))} {L : ℕ} (ρ : Bool × Fin L → LocL N S) : STorus N :=
  fun x => ∑ e, locD (ρ e) (orient x).1 (orient x).2

/-- The restriction of a label to `S`. -/
def toLoc (S : Finset (Fin (N / 6))) (l : SLab N) : LocL N S :=
  match l.1 with
  | none => (0, fun _ _ => false)
  | some A => (l.2, fun i a => decide (vEquiv N (.inl (a, i.1)) ∈ A))

/-- The label with the opposite Fourier index. -/
def negL (l : SLab N) : SLab N := (l.1, -l.2)

theorem dCoef_negL (l : SLab N) (i j : Fin (N / 6)) : dCoef (negL l) i j = -dCoef l i j := by
  obtain ⟨_ | A, ℓ⟩ := l
  · simp [negL, dCoef_none]
  · simp only [negL, dCoef_some]
    ring

theorem locD_toLoc (S : Finset (Fin (N / 6))) (l : SLab N) {i j : Fin (N / 6)} (hi : i ∈ S)
    (hj : j ∈ S) : locD (toLoc S l) i j = dCoef l i j := by
  obtain ⟨_ | A, ℓ⟩ := l
  · simp [locD, toLoc, dCoef_none]
  · have hbit : ∀ (k : Fin (N / 6)) (hk : k ∈ S) (a : Fin 3),
        extBit (S := S) (fun i a => decide (vEquiv N (.inl (a, i.1)) ∈ A)) k a =
          ((xbit A (.inl (a, k)) : ℤ) : ZMod (qS N)) := by
      intro k hk a
      by_cases h : vEquiv N (.inl (a, k)) ∈ A <;> simp [extBit, hk, xbit, h]
    simp only [locD, toLoc, dCoef, uFac, vFac, hbit i hi, hbit j hj]
    refine Finset.sum_congr rfl fun a _ => ?_
    push_cast
    ring

/-- The threshold of a set of size `m` for histories of length `L`. -/
def thr (N L m : ℕ) : ℝ :=
  144 * ((m : ℝ) * Real.log (2 * ((N / 6 : ℕ) : ℝ)) +
    2 * (L : ℝ) * ((m : ℝ) * Real.log 8 + Real.log (qS N : ℕ)) + Real.log 20000)

/-- **The good set**: every comparison of large energy, for every set `S` and every local
restriction of a difference of two histories of length `L`, goes the right way. -/
def goodSet (N L : ℕ) : Set (STorus N) :=
  {ξ | ∀ S : Finset (Fin (N / 6)), S.Nonempty → ∀ ρ : Bool × Fin L → LocL N S,
    thr N L S.card < enS S (locShift ρ) → fS S (ξ - locShift ρ) < fS S ξ}

/-- One term of the union bound. -/
theorem card_mul_exp_thr (hN : 6 ≤ N) (L : ℕ) (S : Finset (Fin (N / 6))) :
    (Fintype.card (Bool × Fin L → LocL N S) : ℝ) * Real.exp (-thr N L S.card / 144) =
      (1 / (2 * ((N / 6 : ℕ) : ℝ))) ^ S.card / 20000 := by
  have hn : (0 : ℝ) < ((N / 6 : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_pos hN (by norm_num)
  have hq0 : (0 : ℝ) < (qS N : ℕ) := by exact_mod_cast Nat.succ_pos _
  have hcard : (Fintype.card (Bool × Fin L → LocL N S) : ℝ) =
      (((qS N : ℕ) : ℝ) * 8 ^ S.card) ^ (2 * L) := by
    simp only [Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_coe]
    push_cast
    norm_num
  set m := S.card with hm
  have hexp : -thr N L m / 144 =
      -((m : ℝ) * Real.log (2 * ((N / 6 : ℕ) : ℝ))) -
        Real.log ((((qS N : ℕ) : ℝ) * 8 ^ m) ^ (2 * L)) - Real.log 20000 := by
    rw [Real.log_pow, Real.log_mul hq0.ne' (by positivity), Real.log_pow]
    simp only [thr]
    push_cast
    ring
  rw [hcard, hexp, Real.exp_sub, Real.exp_sub, Real.exp_log (by positivity),
    Real.exp_log (by norm_num), Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)] 
  have hpos : (0 : ℝ) < (((qS N : ℕ) : ℝ) * 8 ^ m) ^ (2 * L) := by positivity
  field_simp
  rw [← mul_pow, mul_one_div_cancel (by positivity), one_pow]

/-- **The good set has almost all the mass.** -/
theorem mass_not_good (hN : 6 ≤ N) (L : ℕ) :
    ∑ ξ ∈ Finset.univ.filter (fun ξ : STorus N => ξ ∉ goodSet N L),
      Complex.normSq (torusF gS ξ) ≤ 1 / 10000 := by
  have hq : 3 ≤ qS N := by
    have : 36 ≤ N * N := Nat.mul_le_mul hN hN
    simp only [qS, one_mul]
    omega
  have hn : (0 : ℝ) < ((N / 6 : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_pos hN (by norm_num)
  set m : STorus N → ℝ := fun ξ => Complex.normSq (torusF gS ξ) with hm
  have hm0 : ∀ ξ, 0 ≤ m ξ := fun ξ => Complex.normSq_nonneg _
  -- the indicator of one failure
  set Bd : (S : Finset (Fin (N / 6))) → (Bool × Fin L → LocL N S) → STorus N → ℝ :=
    fun S ρ ξ => if S.Nonempty ∧ thr N L S.card < enS S (locShift ρ) ∧
      fS S ξ ≤ fS S (ξ - locShift ρ) then m ξ else 0 with hBd
  have hBd0 : ∀ S ρ ξ, 0 ≤ Bd S ρ ξ := fun S ρ ξ => by
    simp only [hBd]
    split_ifs
    · exact hm0 ξ
    · exact le_rfl
  have hcover : ∀ ξ ∈ Finset.univ.filter (fun ξ : STorus N => ξ ∉ goodSet N L),
      m ξ ≤ ∑ S : Finset (Fin (N / 6)), ∑ ρ : Bool × Fin L → LocL N S, Bd S ρ ξ := by
    intro ξ hξ
    have hnot : ξ ∉ goodSet N L := (Finset.mem_filter.mp hξ).2
    simp only [goodSet, Set.mem_ofPred_eq, not_forall, not_lt] at hnot
    obtain ⟨S, hne, ρ, hthr, hcmp⟩ := hnot
    have h₁ : Bd S ρ ξ = m ξ := by
      simp only [hBd]
      rw [ite_eq_left ⟨hne, hthr, hcmp⟩]
    calc m ξ = Bd S ρ ξ := h₁.symm
      _ ≤ ∑ ρ' : Bool × Fin L → LocL N S, Bd S ρ' ξ :=
          Finset.single_le_sum (f := fun ρ' => Bd S ρ' ξ) (fun ρ' _ => hBd0 S ρ' ξ)
            (Finset.mem_univ ρ)
      _ ≤ ∑ S', ∑ ρ' : Bool × Fin L → LocL N S', Bd S' ρ' ξ :=
          Finset.single_le_sum (f := fun S' => ∑ ρ' : Bool × Fin L → LocL N S', Bd S' ρ' ξ)
            (fun S' _ => Finset.sum_nonneg fun ρ' _ => hBd0 S' ρ' ξ) (Finset.mem_univ S)
  have hone : ∀ S (ρ : Bool × Fin L → LocL N S),
      ∑ ξ, Bd S ρ ξ ≤ Real.exp (-thr N L S.card / 144) := by
    intro S ρ
    by_cases hc : S.Nonempty ∧ thr N L S.card < enS S (locShift ρ)
    · have h₁ := mass_cmp hq S (locShift ρ)
      have h₂ : Real.exp (-enS S (locShift ρ) / 144) ≤ Real.exp (-thr N L S.card / 144) :=
        Real.exp_le_exp.mpr (by linarith [hc.2])
      refine le_trans (le_of_eq ?_) (h₁.trans h₂)
      refine Finset.sum_congr rfl fun ξ _ => ?_
      by_cases hcmp : fS S ξ ≤ fS S (ξ - locShift ρ)
      · simp only [hBd, hm]
        rw [ite_eq_left ⟨hc.1, hc.2, hcmp⟩, ite_eq_left hcmp]
      · simp only [hBd]
        rw [ite_eq_right (fun h => hcmp h.2.2), ite_eq_right hcmp]
    · have hzero : ∀ ξ, Bd S ρ ξ = 0 := fun ξ => by
        simp only [hBd]
        exact ite_eq_right fun h => hc ⟨h.1, h.2.1⟩
      simp only [hzero, Finset.sum_const_zero]
      positivity
  have hpow : ∑ S : Finset (Fin (N / 6)), (1 / (2 * ((N / 6 : ℕ) : ℝ))) ^ S.card ≤ 2 := by
    have h := Finset.prod_one_add (f := fun _ : Fin (N / 6) => 1 / (2 * ((N / 6 : ℕ) : ℝ)))
      Finset.univ
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.powerset_univ] at h
    rw [← h]
    have h₁ : 1 + 1 / (2 * ((N / 6 : ℕ) : ℝ)) ≤ Real.exp (1 / (2 * ((N / 6 : ℕ) : ℝ))) := by
      have := Real.add_one_le_exp (1 / (2 * ((N / 6 : ℕ) : ℝ)))
      linarith
    have h₂ : (1 + 1 / (2 * ((N / 6 : ℕ) : ℝ))) ^ (N / 6) ≤ Real.exp (1 / 2) := by
      calc (1 + 1 / (2 * ((N / 6 : ℕ) : ℝ))) ^ (N / 6)
          ≤ Real.exp (1 / (2 * ((N / 6 : ℕ) : ℝ))) ^ (N / 6) :=
            pow_le_pow_left₀ (by positivity) h₁ _
        _ = Real.exp (1 / 2) := by
            rw [← Real.exp_nat_mul]
            congr 1
            field_simp
    have h₃ : Real.exp (1 / 2) ≤ 2 := by
      have he : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
        rw [← Real.exp_add]
        norm_num
      have hlt := Real.exp_one_lt_d9
      have hpos := Real.exp_pos (1 / 2 : ℝ)
      nlinarith
    exact h₂.trans h₃
  calc ∑ ξ ∈ Finset.univ.filter (fun ξ : STorus N => ξ ∉ goodSet N L),
        Complex.normSq (torusF gS ξ)
      ≤ ∑ ξ ∈ Finset.univ.filter (fun ξ : STorus N => ξ ∉ goodSet N L),
          ∑ S : Finset (Fin (N / 6)), ∑ ρ : Bool × Fin L → LocL N S, Bd S ρ ξ :=
        Finset.sum_le_sum hcover
    _ ≤ ∑ ξ, ∑ S : Finset (Fin (N / 6)), ∑ ρ : Bool × Fin L → LocL N S, Bd S ρ ξ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ξ _ _ =>
          Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun ρ _ => hBd0 S ρ ξ
    _ = ∑ S : Finset (Fin (N / 6)), ∑ ρ : Bool × Fin L → LocL N S, ∑ ξ, Bd S ρ ξ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun S _ => Finset.sum_comm
    _ ≤ ∑ S : Finset (Fin (N / 6)), ∑ _ρ : Bool × Fin L → LocL N S,
          Real.exp (-thr N L S.card / 144) :=
        Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun ρ _ => hone S ρ
    _ = ∑ S : Finset (Fin (N / 6)), (1 / (2 * ((N / 6 : ℕ) : ℝ))) ^ S.card / 20000 := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact card_mul_exp_thr hN L S
    _ ≤ 1 / 10000 := by
        rw [← Finset.sum_div]
        linarith

/-! ### From the good set to the diameter -/

/-- The exponent of a history at `(i, j)`. -/
def tH {L : ℕ} (h : Fin L → SLab N) (i j : Fin (N / 6)) : ZMod (qS N) := ∑ r, dCoef (h r) i j

theorem sum_shift_apply {L : ℕ} (h : Fin L → SLab N) (x : UPair (N / 6) × Bool) :
    (∑ r, (simpleModel N).shift (h r)) x = tH h (orient x).1 (orient x).2 := by
  simp only [Finset.sum_apply, tH]
  rfl

/-- The `2L` local labels of the difference of two histories. -/
def twoLoc (S : Finset (Fin (N / 6))) {L : ℕ} (h' h : Fin L → SLab N) :
    Bool × Fin L → LocL N S :=
  fun e => if e.1 = true then toLoc S (negL (h e.2)) else toLoc S (h' e.2)

theorem orient_mem {S : Finset (Fin (N / 6))} {P : UPair (N / 6)} (hP : inS S P) (b : Bool) :
    (orient (P, b)).1 ∈ S ∧ (orient (P, b)).2 ∈ S := by
  have hP' : P.1.1 ∈ S ∧ P.1.2 ∈ S := hP
  cases b
  · simpa [orient] using hP'
  · simpa [orient] using hP'.symm

theorem locShift_twoLoc (S : Finset (Fin (N / 6))) {L : ℕ} (h' h : Fin L → SLab N)
    {P : UPair (N / 6)} (hP : inS S P) (b : Bool) :
    locShift (twoLoc S h' h) (P, b) =
      tH h' (orient (P, b)).1 (orient (P, b)).2 - tH h (orient (P, b)).1 (orient (P, b)).2 := by
  obtain ⟨hi, hj⟩ := orient_mem hP b
  simp only [locShift, Fintype.sum_prod_type, Fintype.sum_bool, twoLoc, ite_true,
    Bool.false_eq_true, ite_false, locD_toLoc S _ hi hj, dCoef_negL, tH,
    Finset.sum_neg_distrib]
  ring

/-- **The energy of the difference of two compatible histories** is at most the threshold on every
nonempty `S`. -/
theorem enS_le_thr {L : ℕ} {η : STorus N} {h h' : Fin L → SLab N}
    (hG : η - ∑ r, (simpleModel N).shift (h r) ∈ goodSet N L)
    (hG' : η - ∑ r, (simpleModel N).shift (h' r) ∈ goodSet N L)
    {S : Finset (Fin (N / 6))} (hne : S.Nonempty) :
    enS S (fun x => tH h' (orient x).1 (orient x).2 - tH h (orient x).1 (orient x).2) ≤
      thr N L S.card := by
  by_contra hlt
  push Not at hlt
  set U : STorus N := fun x => tH h' (orient x).1 (orient x).2 - tH h (orient x).1 (orient x).2
    with hU
  set ξ := η - ∑ r, (simpleModel N).shift (h r) with hξ
  set ξ' := η - ∑ r, (simpleModel N).shift (h' r) with hξ'
  have hξU : ∀ x, ξ' x = ξ x - U x := by
    intro x
    simp only [hξ, hξ', hU, Pi.sub_apply, sum_shift_apply]
    ring
  -- the first comparison
  have hloc₁ : ∀ P b, inS S P → locShift (twoLoc S h' h) (P, b) = U (P, b) :=
    fun P b hP => locShift_twoLoc S h' h hP b
  have hE₁ : thr N L S.card < enS S (locShift (twoLoc S h' h)) := by
    rw [enS_congr S hloc₁]
    exact hlt
  have h₁ := hG S hne (twoLoc S h' h) hE₁
  have he₁ : fS S (ξ - locShift (twoLoc S h' h)) = fS S ξ' := by
    refine fS_congr S fun P b hP => ?_
    simp only [Pi.sub_apply, hloc₁ P b hP, hξU]
  rw [he₁] at h₁
  -- the reverse comparison
  have hloc₂ : ∀ P b, inS S P → locShift (twoLoc S h h') (P, b) = (-U) (P, b) := by
    intro P b hP
    rw [locShift_twoLoc S h h' hP b]
    simp only [hU, Pi.neg_apply]
    ring
  have hE₂ : thr N L S.card < enS S (locShift (twoLoc S h h')) := by
    rw [enS_congr S hloc₂, enS_neg]
    exact hlt
  have h₂ := hG' S hne (twoLoc S h h') hE₂
  have he₂ : fS S (ξ' - locShift (twoLoc S h h')) = fS S ξ := by
    refine fS_congr S fun P b hP => ?_
    simp only [Pi.sub_apply, hloc₂ P b hP, hξU, Pi.neg_apply]
    ring
  rw [he₂] at h₂
  exact lt_asymm h₁ h₂

/-- The energy on `S` is the off-diagonal double sum over `S`. -/
theorem enS_eq (S : Finset (Fin (N / 6))) (E : Fin (N / 6) → Fin (N / 6) → ZMod (qS N)) :
    enS S (fun x => E (orient x).1 (orient x).2) =
      ∑ i ∈ S, ∑ j ∈ S, if i ≠ j then ‖1 - (ZMod.stdAddChar (E i j) : ℂ)‖ ^ 2 else 0 := by
  set G : Fin (N / 6) → Fin (N / 6) → ℝ := fun i j =>
    if i ∈ S ∧ j ∈ S then ‖1 - (ZMod.stdAddChar (E i j) : ℂ)‖ ^ 2 else 0 with hG
  have h₁ : enS S (fun x => E (orient x).1 (orient x).2) =
      ∑ x : UPair (N / 6) × Bool, G (orient x).1 (orient x).2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Fintype.sum_bool]
    by_cases hP : inS S P
    · obtain ⟨h₁, h₂⟩ := orient_mem hP false
      obtain ⟨h₃, h₄⟩ := orient_mem hP true
      simp only [hG, hP, h₁, h₂, h₃, h₄, and_self, ite_true]
      ring
    · have hn : ∀ b, ¬ ((orient (P, b)).1 ∈ S ∧ (orient (P, b)).2 ∈ S) := by
        intro b hb
        apply hP
        cases b
        · simpa [orient, inS] using hb
        · simpa [orient, inS] using And.symm hb
      simp [hG, hP, hn]
  rw [h₁, sum_orient G]
  have hin : ∀ i, (∑ j, if i ≠ j then G i j else 0) =
      if i ∈ S then ∑ j ∈ S, (if i ≠ j then ‖1 - (ZMod.stdAddChar (E i j) : ℂ)‖ ^ 2 else 0)
      else 0 := by
    intro i
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi, ← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun j hj => ?_
        simp [hG, hi, hj]
      · intro j _ hj
        simp [hG, hj]
    · rw [ite_eq_right hi]
      exact Finset.sum_eq_zero fun j _ => by simp [hG, hi]
  simp only [hin]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp

theorem sq_norm_one_sub_chi_le {q : ℕ} [NeZero q] (x : ZMod q) :
    ‖1 - (ZMod.stdAddChar x : ℂ)‖ ^ 2 ≤ 4 := by
  have h : ‖1 - (ZMod.stdAddChar x : ℂ)‖ ≤ 2 := by
    calc ‖1 - (ZMod.stdAddChar x : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖(ZMod.stdAddChar x : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_stdAddChar]; norm_num
  have h0 := norm_nonneg (1 - (ZMod.stdAddChar x : ℂ))
  nlinarith

/-- The logarithmic estimates used for the threshold. -/
theorem thr_le (hN : 12 ≤ N) (L m : ℕ) :
    thr N L m ≤ 144 * ((m : ℝ) * Real.log (2 * (N : ℝ)) + 6 * (L : ℝ) * m +
      4 * (L : ℝ) * Real.log (2 * (N : ℝ)) + 10) := by
  have hNR : (12 : ℝ) ≤ N := by exact_mod_cast hN
  have hn : (1 : ℝ) ≤ ((N / 6 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ N / 6 by omega)
  have hnle : ((N / 6 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.div_le_self N 6
  have h₁ : Real.log (2 * ((N / 6 : ℕ) : ℝ)) ≤ Real.log (2 * (N : ℝ)) :=
    Real.log_le_log (by positivity) (by linarith)
  have h₂ : Real.log 8 ≤ 3 := by
    have e : (8 : ℝ) = 2 ^ 3 := by norm_num
    rw [e, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast
    linarith
  have h₃ : Real.log ((qS N : ℕ) : ℝ) ≤ 2 * Real.log (2 * (N : ℝ)) := by
    have hq : ((qS N : ℕ) : ℝ) ≤ (2 * (N : ℝ)) ^ 2 := by
      simp only [qS]
      push_cast
      nlinarith
    have hq0 : (0 : ℝ) < ((qS N : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    calc Real.log ((qS N : ℕ) : ℝ) ≤ Real.log ((2 * (N : ℝ)) ^ 2) := Real.log_le_log hq0 hq
      _ = 2 * Real.log (2 * (N : ℝ)) := by
          rw [Real.log_pow]
          norm_num
  have h₄ : Real.log 20000 ≤ 10 := by
    have he : Real.exp 10 = Real.exp 1 ^ 10 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    have hpow : (2.7 : ℝ) ^ 10 ≤ Real.exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) h27 10
    rw [Real.log_le_iff_le_exp (by norm_num), he]
    calc (20000 : ℝ) ≤ 2.7 ^ 10 := by norm_num
      _ ≤ _ := hpow
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have t₁ : (m : ℝ) * Real.log (2 * ((N / 6 : ℕ) : ℝ)) ≤ (m : ℝ) * Real.log (2 * (N : ℝ)) :=
    mul_le_mul_of_nonneg_left h₁ hm
  have t₂ : 2 * (L : ℝ) * ((m : ℝ) * Real.log 8 + Real.log ((qS N : ℕ) : ℝ)) ≤
      2 * (L : ℝ) * ((m : ℝ) * 3 + 2 * Real.log (2 * (N : ℝ))) :=
    mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₂ hm) h₃) (by positivity)
  simp only [thr]
  nlinarith

/-- **The hereditary hypothesis.** If the energy is at most the threshold on all nonempty `S`, the
off-diagonal energy on every `S` is at most `2592 (L + log 2N) |S|`. -/
theorem hereditary_of_thr (hN : 12 ≤ N) (L : ℕ) (E : Fin (N / 6) → Fin (N / 6) → ZMod (qS N))
    (hE : ∀ S : Finset (Fin (N / 6)), S.Nonempty →
      enS S (fun x => E (orient x).1 (orient x).2) ≤ thr N L S.card)
    (S : Finset (Fin (N / 6))) :
    ∑ i ∈ S, ∑ j ∈ S, (if i ≠ j then ‖1 - (ZMod.stdAddChar (E i j) : ℂ)‖ ^ 2 else 0) ≤
      (2592 * ((L : ℝ) + Real.log (2 * (N : ℝ)))) * S.card := by
  have hNR : (12 : ℝ) ≤ N := by exact_mod_cast hN
  set lam := Real.log (2 * (N : ℝ)) with hlam
  have hlam1 : 1 ≤ lam := by
    have h₁ : Real.log 4 ≤ lam := Real.log_le_log (by norm_num) (by linarith)
    have h₂ : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have := Real.log_two_gt_d9
    linarith
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  set Lm : ℝ := (L : ℝ) + lam with hLm
  have hLm1 : 1 ≤ Lm := by linarith
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  set m : ℝ := (S.card : ℝ) with hm
  have hm1 : 1 ≤ m := by
    simp only [hm]
    exact_mod_cast Finset.card_pos.mpr hne
  have htriv : ∑ i ∈ S, ∑ j ∈ S, (if i ≠ j then ‖1 - (ZMod.stdAddChar (E i j) : ℂ)‖ ^ 2 else 0) ≤
      4 * m * m := by
    calc ∑ i ∈ S, ∑ j ∈ S, (if i ≠ j then ‖1 - (ZMod.stdAddChar (E i j) : ℂ)‖ ^ 2 else 0)
        ≤ ∑ _i ∈ S, ∑ _j ∈ S, (4 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          split_ifs
          · exact sq_norm_one_sub_chi_le _
          · norm_num
      _ = 4 * m * m := by
          simp only [Finset.sum_const, nsmul_eq_mul, hm]
          ring
  by_cases hcase : m ≤ Lm
  · calc _ ≤ 4 * m * m := htriv
      _ ≤ 4 * m * Lm := mul_le_mul_of_nonneg_left hcase (by positivity)
      _ ≤ 2592 * Lm * m := by nlinarith [mul_pos (by linarith : (0 : ℝ) < m) (by linarith : (0 : ℝ) < Lm)]
  · push Not at hcase
    have h₁ := hE S hne
    rw [enS_eq] at h₁
    have h₂ := thr_le hN L S.card
    rw [← hlam, ← hm] at h₂
    have hp : 0 < m * Lm := by positivity
    have t₁ : m * lam ≤ m * Lm := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have t₂ : 6 * (L : ℝ) * m ≤ 6 * (m * Lm) := by
      have : (L : ℝ) * m ≤ Lm * m := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      nlinarith
    have t₃ : 4 * (L : ℝ) * lam ≤ m * Lm := by
      have h₃ : 4 * (L : ℝ) * lam ≤ Lm * Lm := by
        simp only [hLm]
        nlinarith [sq_nonneg ((L : ℝ) - lam)]
      have h₄ : Lm * Lm ≤ m * Lm := mul_le_mul_of_nonneg_right hcase.le (by linarith)
      linarith
    have t₄ : (10 : ℝ) ≤ 10 * (m * Lm) := by nlinarith
    calc _ ≤ thr N L S.card := h₁
      _ ≤ 144 * (m * lam + 6 * (L : ℝ) * m + 4 * (L : ℝ) * lam + 10) := h₂
      _ ≤ 144 * (18 * (m * Lm)) := by nlinarith
      _ = 2592 * Lm * m := by ring

/-- **The terminal diameter.** If `C₀` is the constant of `diagonal_phase_le`, the mark-phase vectors
of any two length-`L` histories **starting in the good set and ending at the same torus point `η`**
are at squared distance at most `C₀ · 2592 (L + log 2N) · 6L · log q`. The endpoint `η` itself need
not be good. -/
theorem typical_diameter {C₀ : ℝ}
    (hC : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (p q : ℕ) [NeZero q], 2 ≤ q →
      ∀ (u v : ι → Fin p → ZMod q) (J : ℝ), 1 ≤ J →
      (∀ S : Finset ι, ∑ i ∈ S, ∑ j ∈ S,
        (if i ≠ j then ‖1 - (ZMod.stdAddChar (u i ⬝ᵥ v j) : ℂ)‖ ^ 2 else 0) ≤ J * S.card) →
      ∑ i, ‖1 - (ZMod.stdAddChar (u i ⬝ᵥ v i) : ℂ)‖ ^ 2 ≤ C₀ * J * p * Real.log q)
    (hN : 12 ≤ N) (L : ℕ) (η : STorus N) {z z' : Fin (N / 6) → ℂ}
    (hz : z ∈ (simpleModel N).reach (goodSet N L) L η)
    (hz' : z' ∈ (simpleModel N).reach (goodSet N L) L η) :
    qNormSq (z - z') ≤ C₀ * (2592 * ((L : ℝ) + Real.log (2 * (N : ℝ)))) *
      ((2 * (L * 3) : ℕ) : ℝ) * Real.log (qS N : ℕ) := by
  obtain ⟨h, hG, rfl⟩ := (simpleModel N).reach_spec _ L η z hz
  obtain ⟨h', hG', rfl⟩ := (simpleModel N).reach_spec _ L η z' hz'
  have hNR : (12 : ℝ) ≤ N := by exact_mod_cast hN
  set E : Fin (N / 6) → Fin (N / 6) → ZMod (qS N) := fun i j => tH h' i j - tH h i j with hE
  -- the factorization of the difference
  let Idx := Bool × Fin L × Fin 3
  have hcardIdx : Fintype.card Idx = 2 * (L * 3) := by
    simp [Idx, Fintype.card_prod]
  let Φ : Fin (2 * (L * 3)) ≃ Idx := (Fintype.equivFinOfCardEq hcardIdx).symm
  let uu : Fin (N / 6) → Idx → ZMod (qS N) := fun i e =>
    if e.1 = true then -uFac (h e.2.1) e.2.2 i else uFac (h' e.2.1) e.2.2 i
  let vv : Fin (N / 6) → Idx → ZMod (qS N) := fun j e =>
    if e.1 = true then vFac (h e.2.1) e.2.2 j else vFac (h' e.2.1) e.2.2 j
  have hdot : ∀ i j, (fun k => uu i (Φ k)) ⬝ᵥ (fun k => vv j (Φ k)) = E i j := by
    intro i j
    have h₁ : (fun k => uu i (Φ k)) ⬝ᵥ (fun k => vv j (Φ k)) = ∑ e : Idx, uu i e * vv j e :=
      Equiv.sum_comp Φ (fun e => uu i e * vv j e)
    rw [h₁, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [uu, vv, ite_true, Bool.false_eq_true, ite_false, Fintype.sum_prod_type, hE, tH, dCoef,
      neg_mul, Finset.sum_neg_distrib]
    ring
  have hen : ∀ S : Finset (Fin (N / 6)), S.Nonempty →
      enS S (fun x => E (orient x).1 (orient x).2) ≤ thr N L S.card :=
    fun S hne => enS_le_thr hG hG' hne
  have hher := hereditary_of_thr hN L E hen
  have hJ : 1 ≤ 2592 * ((L : ℝ) + Real.log (2 * (N : ℝ))) := by
    have h₁ : Real.log 4 ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
    have h₂ : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have := Real.log_two_gt_d9
    have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    linarith
  have hq2 : 2 ≤ qS N := by
    have : 144 ≤ N * N := Nat.mul_le_mul hN hN
    simp only [qS, one_mul]
    omega
  have hdiag := hC (Fin (N / 6)) (2 * (L * 3)) (qS N) hq2 (fun i k => uu i (Φ k))
    (fun j k => vv j (Φ k)) (2592 * ((L : ℝ) + Real.log (2 * (N : ℝ)))) hJ
    (fun S => by
      simp only [hdot]
      exact hher S)
  simp only [hdot] at hdiag
  refine le_trans (le_of_eq ?_) hdiag
  simp only [qNormSq, Pi.sub_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.normSq_eq_norm_sq]
  have hprod : ∀ g : Fin L → SLab N,
      (∏ r, (simpleModel N).mark (g r) i) = ZMod.stdAddChar (-tH g i i) := by
    intro g
    simp only [tH, ← Finset.sum_neg_distrib, stdAddChar_sum]
    rfl
  rw [hprod, hprod]
  have e : (ZMod.stdAddChar (-tH h i i) : ℂ) - ZMod.stdAddChar (-tH h' i i) =
      -(ZMod.stdAddChar (-tH h' i i) * (1 - ZMod.stdAddChar (E i i))) := by
    have hadd : (ZMod.stdAddChar (-tH h i i) : ℂ) =
        ZMod.stdAddChar (-tH h' i i) * ZMod.stdAddChar (E i i) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      simp only [hE]
      ring
    rw [hadd]
    ring
  rw [e, norm_neg, norm_mul, norm_stdAddChar, one_mul]

end

end CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower
