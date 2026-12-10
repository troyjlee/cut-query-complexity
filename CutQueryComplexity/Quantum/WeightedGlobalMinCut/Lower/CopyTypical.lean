import CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower.UniformCopy
import CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower.NativeCompile

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # Typical histories for the sum-of-uniforms law

Each nuisance weight is a sum of `k` independent uniform values on `{0, …, L - 1}`, purified copy by
copy on the torus `CTorus n M k = (Pairs × Fin k → ℤ/q)`. A query translates all `k` copies of a
pair by the same amount (`copyModel`), and `inPhase_copy` identifies its phase with that of the
hard graph of the summed table.

For a set `W` of coordinates, `fW W` is the square root of the mass of the coordinates in `W`, and
`enW W u = Σ_{x ∈ W} min(1, L² |1 - χ(u x)|²)`. A comparison `fW(ξ) ≤ fW(ξ - u)` has mass at most
`exp(-enW W u / 1152)` (`mass_cmpW`).

The good set `goodH` asks for two families of comparisons (`mass_not_goodH`):

1. for each pair and each shift `d` with `L |1 - χ(d)| ≥ 1`, on the `k` copies of that pair; there
   are at most `m² q` of these, and each has mass at most `exp(-k / 1152)`. This replaces the arcs
   of [QGMC];
2. for each set `S` of indices and each local restriction of the difference of two histories, on
   the copies of the pairs inside `S`, as for simple graphs.

For two histories compatible with one point, from good starts, family 1 gives `L |1 - χ(E_ij)| < 1`
for **every** pair, so the truncation in `enW` is inactive and family 2 gives
`k L² Σ_{i ≠ j ∈ S} |1 - χ(E_ij)|² ≤ thrH |S|` (`compat_bounds`). `hereditary_H` turns these into the
hypothesis of `diagonal_phase_le`, and `copy_diameter` is the terminal diameter.
-/

open scoped Matrix
open QuantumQueryComplexity

namespace CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower

noncomputable section
open scoped Classical

/-! ### Comparisons on a set of coordinates -/

section Comparison

variable {κ : Type} [Fintype κ] [DecidableEq κ] {q : ℕ} [NeZero q] (L : ℕ)

/-- The square root of the mass of the coordinates in `W`. -/
def fW (W : Finset κ) (ξ : κ → ZMod q) : ℝ := ∏ x, if x ∈ W then uF L (ξ x) else 1

/-- The truncated energy of one shift. -/
def bW (d : ZMod q) : ℝ := min 1 ((L : ℝ) ^ 2 * ‖1 - (ZMod.stdAddChar d : ℂ)‖ ^ 2)

/-- The truncated energy of a shift on `W`. -/
def enW (W : Finset κ) (u : κ → ZMod q) : ℝ := ∑ x ∈ W, bW L (u x)

/-- The product of the uniform amplitudes on the torus. -/
abbrev uAmpT : (κ → ZMod q) → ℂ := fun U => (prodAmp (uAmp L) U : ℂ)

theorem fW_nonneg (W : Finset κ) (ξ : κ → ZMod q) : 0 ≤ fW L W ξ :=
  Finset.prod_nonneg fun x _ => by
    split_ifs
    · exact uF_nonneg _ _
    · exact zero_le_one

theorem fW_congr (W : Finset κ) {ξ ξ' : κ → ZMod q} (h : ∀ x ∈ W, ξ x = ξ' x) :
    fW L W ξ = fW L W ξ' := by
  refine Finset.prod_congr rfl fun x _ => ?_
  by_cases hx : x ∈ W
  · simp [hx, h x hx]
  · simp [hx]

theorem normSq_uAmpT (ξ : κ → ZMod q) :
    Complex.normSq (torusF (uAmpT L) ξ) = ∏ x, uF L (ξ x) ^ 2 := by
  rw [torusF_prodAmp, map_prod]
  exact Finset.prod_congr rfl fun x _ => (uF_sq L (ξ x)).symm

omit [Fintype κ] [DecidableEq κ] in
theorem norm_one_sub_chi_neg' (x : ZMod q) :
    ‖1 - (ZMod.stdAddChar (-x) : ℂ)‖ = ‖1 - (ZMod.stdAddChar x : ℂ)‖ := by
  rw [← star_stdAddChar x]
  have : (1 : ℂ) - star (ZMod.stdAddChar x : ℂ) = star (1 - (ZMod.stdAddChar x : ℂ)) := by
    simp
  rw [this, norm_star]

theorem bW_neg (d : ZMod q) : bW L (-d) = bW L d := by
  simp only [bW, norm_one_sub_chi_neg']

/-- **The mass of one comparison.** The event `fW(ξ) ≤ fW(ξ - u)` has mass at most
`exp(-enW W u / 1152)`. -/
theorem mass_cmpW {L : ℕ} (hL : 2 ≤ L) (hLq : L ≤ q) (W : Finset κ) (u : κ → ZMod q) :
    ∑ ξ : κ → ZMod q, (if fW L W ξ ≤ fW L W (ξ - u) then
        Complex.normSq (torusF (uAmpT L) ξ) else 0) ≤ Real.exp (-enW L W u / 1152) := by
  set φ : κ → ZMod q → ℝ := fun x y =>
    if x ∈ W then uF L y * uF L (y - u x) else uF L y ^ 2 with hφ
  have hφ0 : ∀ x y, 0 ≤ φ x y := fun x y => by
    simp only [hφ]
    split_ifs
    · exact mul_nonneg (uF_nonneg _ _) (uF_nonneg _ _)
    · positivity
  have hterm : ∀ ξ : κ → ZMod q,
      (if fW L W ξ ≤ fW L W (ξ - u) then Complex.normSq (torusF (uAmpT L) ξ) else 0) ≤
        ∏ x, φ x (ξ x) := by
    intro ξ
    have hprod0 : 0 ≤ ∏ x, φ x (ξ x) := Finset.prod_nonneg fun x _ => hφ0 x _
    split_ifs with hcmp
    · set Rr : ℝ := ∏ x, if x ∈ W then 1 else uF L (ξ x) ^ 2 with hRr
      have hR0 : 0 ≤ Rr := Finset.prod_nonneg fun x _ => by
        split_ifs
        · exact zero_le_one
        · positivity
      have h₁ : Complex.normSq (torusF (uAmpT L) ξ) = fW L W ξ * fW L W ξ * Rr := by
        rw [normSq_uAmpT, hRr, fW, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun x _ => ?_
        by_cases hx : x ∈ W
        · simp [hx, sq]
        · simp [hx]
      have h₂ : ∏ x, φ x (ξ x) = fW L W ξ * fW L W (ξ - u) * Rr := by
        rw [hRr, fW, fW, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun x _ => ?_
        by_cases hx : x ∈ W
        · simp [hφ, hx]
        · simp [hφ, hx]
      rw [h₁, h₂]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcmp (fW_nonneg L W ξ)) hR0
    · exact hprod0
  have hsumφ : ∀ x, ∑ y, φ x y ≤ Real.exp (-(if x ∈ W then bW L (u x) else 0) / 1152) := by
    intro x
    by_cases hx : x ∈ W
    · simp only [hφ, hx, ite_true]
      exact uF_affinity hL hLq (u x)
    · simp only [hφ, hx, ite_false]
      rw [sum_uF_sq (by omega) hLq]
      simp
  calc ∑ ξ : κ → ZMod q, (if fW L W ξ ≤ fW L W (ξ - u) then
          Complex.normSq (torusF (uAmpT L) ξ) else 0)
      ≤ ∑ ξ : κ → ZMod q, ∏ x, φ x (ξ x) := Finset.sum_le_sum fun ξ _ => hterm ξ
    _ = ∏ x, ∑ y, φ x y := sum_prod_coord φ
    _ ≤ ∏ x, Real.exp (-(if x ∈ W then bW L (u x) else 0) / 1152) :=
        Finset.prod_le_prod₀ (fun x _ => Finset.sum_nonneg fun y _ => hφ0 x y)
          (fun x _ => hsumφ x)
    _ = Real.exp (-enW L W u / 1152) := by
        rw [← Real.exp_sum]
        congr 1
        have hsum : ∑ x, (if x ∈ W then bW L (u x) else 0) = ∑ x ∈ W, bW L (u x) := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
        simp only [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div, enW, hsum]

end Comparison

/-! ### The model on the copies -/

section Model

variable (n M k : ℕ)

/-- The torus of the copies: one coordinate for each pair and each summand. -/
abbrev CTorus := Pairs (n / 4) × Fin k → ZMod (Qm n M)

/-- **The hard family on the copies.** A label translates all `k` copies of a pair by the shift of
that pair in the hard model. -/
def copyModel : PhaseModel (CTorus n M k) (HLab n M) (Fin (n / 4)) where
  shift l := fun x => uCoef l x.1.1.1 * vCoef l x.1.1.2
  base l := ZMod.stdAddChar (baseVal l)
  mark l i := ZMod.stdAddChar (-(uCoef l i * vCoef l i))
  norm_base _ := norm_stdAddChar _
  norm_mark _ _ := norm_stdAddChar _

variable {n M k}

/-- The table of the sums over the copies. -/
def sumCopies (U : CTorus n M k) : HTorus n M := fun p => ∑ t, U (p, t)

/-- On a point of the copies, a label has the phase of the summed table in the hard model. -/
theorem inPhase_copy (U : CTorus n M k) (c : Option (Fin (n / 4))) (l : HLab n M) :
    inPhase (copyModel n M k) U c l = inPhase (hardModel n M) (sumCopies U) c l := by
  have hpair : pair ((copyModel n M k).shift l) U =
      pair ((hardModel n M).shift l) (sumCopies U) := by
    simp only [pair, copyModel, hardModel, sumCopies, Fintype.sum_prod_type, Finset.mul_sum]
  have hphase : (copyModel n M k).phase l c = (hardModel n M).phase l c := by
    cases c <;> rfl
  simp only [inPhase, hpair, hphase]

/-- **Legal inputs.** If every copy has value below `L` and `k (L - 1) ≤ M`, the summed table is a
legal nuisance table. -/
theorem sumCopies_legal {L : ℕ} (hLM : k * (L - 1) ≤ M) (U : CTorus n M k)
    (hU : ∀ x, (U x).val < L) : ∃ u : Pairs (n / 4) → Fin (M + 1), sumCopies U = castT u := by
  have hle : ∀ p : Pairs (n / 4), ∑ t, (U (p, t)).val ≤ M := by
    intro p
    calc ∑ t, (U (p, t)).val ≤ ∑ _t : Fin k, (L - 1) :=
          Finset.sum_le_sum fun t _ => by have := hU (p, t); omega
      _ = k * (L - 1) := by simp
      _ ≤ M := hLM
  refine ⟨fun p => ⟨∑ t, (U (p, t)).val, Nat.lt_succ_of_le (hle p)⟩, ?_⟩
  funext p
  simp [sumCopies, castT]

end Model

/-! ### Cells, local labels and the good set -/

section Good

variable {n M k : ℕ}

/-- The `k` copies of one pair. -/
def cellW (p : Pairs (n / 4)) : Finset (Pairs (n / 4) × Fin k) :=
  Finset.univ.filter fun x => x.1 = p

/-- The copies of the pairs inside `S`. -/
def insideW (S : Finset (Fin (n / 4))) : Finset (Pairs (n / 4) × Fin k) :=
  Finset.univ.filter fun x => x.1.1.1 ∈ S ∧ x.1.1.2 ∈ S

/-- The shift by `d` on the copies of one pair. -/
def cellShift (p : Pairs (n / 4)) (d : ZMod (Qm n M)) : CTorus n M k :=
  fun x => if x.1 = p then d else 0

theorem card_cellW (p : Pairs (n / 4)) : (cellW (k := k) p).card = k := by
  have h : cellW (k := k) p = Finset.univ.image (fun t : Fin k => (p, t)) := by
    ext x
    simp only [cellW, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro rfl
      exact ⟨x.2, rfl⟩
    · rintro ⟨t, rfl⟩
      rfl
  rw [h, Finset.card_image_of_injective _ (fun a b hab => (Prod.ext_iff.mp hab).2)]
  simp

/-- A shift with `L |1 - χ(d)| ≥ 1` has energy `k` on the copies of a pair. -/
theorem enW_cell {L : ℕ} (p : Pairs (n / 4)) {d : ZMod (Qm n M)}
    (hd : 1 ≤ (L : ℝ) ^ 2 * ‖1 - (ZMod.stdAddChar d : ℂ)‖ ^ 2) :
    enW L (cellW (k := k) p) (cellShift p d) = k := by
  have hpt : ∀ x ∈ cellW (k := k) p, bW L (cellShift (M := M) p d x) = 1 := by
    intro x hx
    have hx' : x.1 = p := (Finset.mem_filter.mp hx).2
    simp only [cellShift, hx', ite_true, bW]
    exact min_eq_left hd
  rw [enW, Finset.sum_congr rfl hpt]
  simp [card_cellW]

/-- A label restricted to `S`: its Fourier index and the bits of `X_i`, `Y_i`, `Z_i` for `i ∈ S`. -/
abbrev LocH (n M : ℕ) (S : Finset (Fin (n / 4))) := ZMod (Qm n M) × (↥S → Fin 3 → Bool)

/-- The vertex of a bit. -/
def vtxOf (a : Fin 3) (i : Fin (n / 4)) : Fin n :=
  if a = 0 then vX i else if a = 1 then vY i else vZ i

/-- The bit of an index, with the default `0` outside `S`. -/
def extH {S : Finset (Fin (n / 4))} (b : ↥S → Fin 3 → Bool) (i : Fin (n / 4)) (a : Fin 3) :
    ZMod (Qm n M) :=
  if h : i ∈ S then (if b ⟨i, h⟩ a = true then 1 else 0) else 0

/-- The exponent of a local label at `(i, j)`. -/
def locDH {S : Finset (Fin (n / 4))} (l : LocH n M S) (i j : Fin (n / 4)) : ZMod (Qm n M) :=
  (2 * l.1 * (extH l.2 i 0 - extH l.2 i 2)) * (extH l.2 j 0 - extH l.2 j 1)

/-- The shift of a sequence of `2 L'` local labels. -/
def locShiftH {S : Finset (Fin (n / 4))} {L' : ℕ} (ρ : Bool × Fin L' → LocH n M S) :
    CTorus n M k :=
  fun x => ∑ e, locDH (ρ e) x.1.1.1 x.1.1.2

/-- The restriction of a label to `S`. -/
def toLocH (S : Finset (Fin (n / 4))) (l : HLab n M) : LocH n M S :=
  match l.1 with
  | none => (0, fun _ _ => false)
  | some A => (l.2, fun i a => decide (vtxOf a i.1 ∈ A))

/-- The label with the opposite Fourier index. -/
def negH (l : HLab n M) : HLab n M := (l.1, -l.2)

theorem uCoef_negH (l : HLab n M) (i : Fin (n / 4)) : uCoef (negH l) i = -uCoef l i := by
  obtain ⟨_ | A, ℓ⟩ := l
  · simp [negH, uCoef]
  · simp only [negH, uCoef]
    ring

theorem vCoef_negH (l : HLab n M) (j : Fin (n / 4)) : vCoef (negH l) j = vCoef l j := by
  obtain ⟨_ | A, ℓ⟩ := l <;> rfl

theorem locDH_toLocH (S : Finset (Fin (n / 4))) (l : HLab n M) {i j : Fin (n / 4)} (hi : i ∈ S)
    (hj : j ∈ S) : locDH (toLocH S l) i j = uCoef l i * vCoef l j := by
  obtain ⟨_ | A, ℓ⟩ := l
  · simp [locDH, toLocH, uCoef]
  · have hbit : ∀ (x : Fin (n / 4)), x ∈ S → ∀ a : Fin 3,
        extH (M := M) (S := S) (fun i a => decide (vtxOf a i.1 ∈ A)) x a =
          if vtxOf a x ∈ A then 1 else 0 := by
      intro x hx a
      by_cases h : vtxOf a x ∈ A <;> simp [extH, hx, h]
    have hv0 : ∀ x : Fin (n / 4), vtxOf 0 x = vX x := fun x => by simp [vtxOf]
    have hv1 : ∀ x : Fin (n / 4), vtxOf 1 x = vY x := fun x => by simp [vtxOf]
    have hv2 : ∀ x : Fin (n / 4), vtxOf 2 x = vZ x := fun x => by simp [vtxOf]
    simp only [locDH, toLocH, uCoef, vCoef, uS, vS, hbit i hi, hbit j hj, hv0, hv1, hv2]
    push_cast
    ring

/-- The threshold of a set of size `s` for histories of length `L'`. -/
def thrH (n M L' s : ℕ) : ℝ :=
  1152 * ((s : ℝ) * Real.log (2 * ((n / 4 : ℕ) : ℝ)) +
    2 * (L' : ℝ) * ((s : ℝ) * Real.log 8 + Real.log (Qm n M : ℕ)) + Real.log 40000)

/-- **The good set.** Family 1: on the copies of each pair, each shift with `L |1 - χ(d)| ≥ 1` lowers
the mass. Family 2: on each set `S`, each local restriction of a difference of two histories of
length `L'` with energy above the threshold lowers the mass. -/
def goodH (n M k L L' : ℕ) : Set (CTorus n M k) :=
  {ξ | (∀ (p : Pairs (n / 4)) (d : ZMod (Qm n M)),
        1 ≤ (L : ℝ) ^ 2 * ‖1 - (ZMod.stdAddChar d : ℂ)‖ ^ 2 →
        fW L (cellW p) (ξ - cellShift p d) < fW L (cellW p) ξ) ∧
      (∀ S : Finset (Fin (n / 4)), S.Nonempty → ∀ ρ : Bool × Fin L' → LocH n M S,
        thrH n M L' S.card < enW L (insideW S) (locShiftH (k := k) ρ) →
        fW L (insideW S) (ξ - locShiftH ρ) < fW L (insideW S) ξ)}

/-- One term of the union bound over the local restrictions. -/
theorem card_mul_exp_thrH (hn : 4 ≤ n) (L' : ℕ) (S : Finset (Fin (n / 4))) :
    (Fintype.card (Bool × Fin L' → LocH n M S) : ℝ) * Real.exp (-thrH n M L' S.card / 1152) =
      (1 / (2 * ((n / 4 : ℕ) : ℝ))) ^ S.card / 40000 := by
  have hm : (0 : ℝ) < ((n / 4 : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_pos hn (by norm_num)
  have hq0 : (0 : ℝ) < (Qm n M : ℕ) := by exact_mod_cast Nat.succ_pos _
  have hcard : (Fintype.card (Bool × Fin L' → LocH n M S) : ℝ) =
      (((Qm n M : ℕ) : ℝ) * 8 ^ S.card) ^ (2 * L') := by
    simp only [Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_coe]
    push_cast
    norm_num
  set s := S.card with hs
  have hexp : -thrH n M L' s / 1152 =
      -((s : ℝ) * Real.log (2 * ((n / 4 : ℕ) : ℝ))) -
        Real.log ((((Qm n M : ℕ) : ℝ) * 8 ^ s) ^ (2 * L')) - Real.log 40000 := by
    rw [Real.log_pow, Real.log_mul hq0.ne' (by positivity), Real.log_pow]
    simp only [thrH]
    push_cast
    ring
  rw [hcard, hexp, Real.exp_sub, Real.exp_sub, Real.exp_log (by positivity),
    Real.exp_log (by norm_num), Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]
  have hpos : (0 : ℝ) < (((Qm n M : ℕ) : ℝ) * 8 ^ s) ^ (2 * L') := by positivity
  field_simp
  rw [← mul_pow, mul_one_div_cancel (by positivity), one_pow]

/-- `Σ_S (1 / 2m)^{|S|} ≤ 2`. -/
theorem sum_pow_card_le {m : ℕ} (hm : 1 ≤ m) :
    ∑ S : Finset (Fin m), (1 / (2 * (m : ℝ))) ^ S.card ≤ 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h := Finset.prod_one_add (f := fun _ : Fin m => 1 / (2 * (m : ℝ))) Finset.univ
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.powerset_univ] at h
  rw [← h]
  have h₁ : 1 + 1 / (2 * (m : ℝ)) ≤ Real.exp (1 / (2 * (m : ℝ))) := by
    have := Real.add_one_le_exp (1 / (2 * (m : ℝ)))
    linarith
  have h₂ : (1 + 1 / (2 * (m : ℝ))) ^ m ≤ Real.exp (1 / 2) := by
    calc (1 + 1 / (2 * (m : ℝ))) ^ m ≤ Real.exp (1 / (2 * (m : ℝ))) ^ m :=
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

/-- **The good set has almost all the mass.** The hypothesis `hk` is the union bound of family 1. -/
theorem mass_not_goodH (hn : 4 ≤ n) {L : ℕ} (hL : 2 ≤ L) (hLq : L ≤ Qm n M) (L' : ℕ)
    (hk : (Fintype.card (Pairs (n / 4)) : ℝ) * ((Qm n M : ℕ) : ℝ) * Real.exp (-(k : ℝ) / 1152) ≤
      1 / 20000) :
    ∑ ξ ∈ Finset.univ.filter (fun ξ : CTorus n M k => ξ ∉ goodH n M k L L'),
      Complex.normSq (torusF (uAmpT L) ξ) ≤ 1 / 10000 := by
  set m : CTorus n M k → ℝ := fun ξ => Complex.normSq (torusF (uAmpT L) ξ) with hmdef
  have hm0 : ∀ ξ, 0 ≤ m ξ := fun ξ => Complex.normSq_nonneg _
  have hn1 : 1 ≤ n / 4 := by omega
  -- the failures of the two families
  set B₁ : Pairs (n / 4) → ZMod (Qm n M) → CTorus n M k → ℝ := fun p d ξ =>
    if 1 ≤ (L : ℝ) ^ 2 * ‖1 - (ZMod.stdAddChar d : ℂ)‖ ^ 2 ∧
      fW L (cellW p) ξ ≤ fW L (cellW p) (ξ - cellShift p d) then m ξ else 0 with hB₁
  set B₂ : (S : Finset (Fin (n / 4))) → (Bool × Fin L' → LocH n M S) → CTorus n M k → ℝ :=
    fun S ρ ξ => if S.Nonempty ∧ thrH n M L' S.card < enW L (insideW S) (locShiftH (k := k) ρ) ∧
      fW L (insideW S) ξ ≤ fW L (insideW S) (ξ - locShiftH ρ) then m ξ else 0 with hB₂
  have hB₁0 : ∀ p d ξ, 0 ≤ B₁ p d ξ := fun p d ξ => by
    simp only [hB₁]
    split_ifs
    · exact hm0 ξ
    · exact le_rfl
  have hB₂0 : ∀ S ρ ξ, 0 ≤ B₂ S ρ ξ := fun S ρ ξ => by
    simp only [hB₂]
    split_ifs
    · exact hm0 ξ
    · exact le_rfl
  have hcover : ∀ ξ ∈ Finset.univ.filter (fun ξ : CTorus n M k => ξ ∉ goodH n M k L L'),
      m ξ ≤ (∑ p, ∑ d, B₁ p d ξ) + ∑ S : Finset (Fin (n / 4)),
        ∑ ρ : Bool × Fin L' → LocH n M S, B₂ S ρ ξ := by
    intro ξ hξ
    have hnot : ξ ∉ goodH n M k L L' := (Finset.mem_filter.mp hξ).2
    have hs₁ : 0 ≤ ∑ p, ∑ d, B₁ p d ξ :=
      Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun d _ => hB₁0 p d ξ
    have hs₂ : 0 ≤ ∑ S : Finset (Fin (n / 4)), ∑ ρ : Bool × Fin L' → LocH n M S, B₂ S ρ ξ :=
      Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun ρ _ => hB₂0 S ρ ξ
    simp only [goodH, Set.mem_ofPred_eq, not_and_or, not_forall, not_lt] at hnot
    rcases hnot with ⟨p, d, hd, hcmp⟩ | ⟨S, hne, ρ, hthr, hcmp⟩
    · have h₁ : B₁ p d ξ = m ξ := by
        simp only [hB₁]
        rw [ite_eq_left ⟨hd, hcmp⟩]
      have h₂ : m ξ ≤ ∑ p, ∑ d, B₁ p d ξ :=
        calc m ξ = B₁ p d ξ := h₁.symm
          _ ≤ ∑ d', B₁ p d' ξ := Finset.single_le_sum (f := fun d' => B₁ p d' ξ)
              (fun d' _ => hB₁0 p d' ξ) (Finset.mem_univ d)
          _ ≤ ∑ p', ∑ d', B₁ p' d' ξ := Finset.single_le_sum (f := fun p' => ∑ d', B₁ p' d' ξ)
              (fun p' _ => Finset.sum_nonneg fun d' _ => hB₁0 p' d' ξ) (Finset.mem_univ p)
      linarith
    · have h₁ : B₂ S ρ ξ = m ξ := by
        simp only [hB₂]
        rw [ite_eq_left ⟨hne, hthr, hcmp⟩]
      have h₂ : m ξ ≤ ∑ S : Finset (Fin (n / 4)), ∑ ρ : Bool × Fin L' → LocH n M S, B₂ S ρ ξ :=
        calc m ξ = B₂ S ρ ξ := h₁.symm
          _ ≤ ∑ ρ' : Bool × Fin L' → LocH n M S, B₂ S ρ' ξ :=
              Finset.single_le_sum (f := fun ρ' => B₂ S ρ' ξ) (fun ρ' _ => hB₂0 S ρ' ξ)
                (Finset.mem_univ ρ)
          _ ≤ ∑ S', ∑ ρ' : Bool × Fin L' → LocH n M S', B₂ S' ρ' ξ :=
              Finset.single_le_sum (f := fun S' => ∑ ρ' : Bool × Fin L' → LocH n M S', B₂ S' ρ' ξ)
                (fun S' _ => Finset.sum_nonneg fun ρ' _ => hB₂0 S' ρ' ξ) (Finset.mem_univ S)
      linarith
  -- family 1
  have hone₁ : ∀ p d, ∑ ξ, B₁ p d ξ ≤ Real.exp (-(k : ℝ) / 1152) := by
    intro p d
    by_cases hd : 1 ≤ (L : ℝ) ^ 2 * ‖1 - (ZMod.stdAddChar d : ℂ)‖ ^ 2
    · have h₁ := mass_cmpW (q := Qm n M) hL hLq (cellW (k := k) p) (cellShift p d)
      rw [enW_cell p hd] at h₁
      refine le_trans (le_of_eq ?_) h₁
      refine Finset.sum_congr rfl fun ξ _ => ?_
      by_cases hcmp : fW L (cellW p) ξ ≤ fW L (cellW p) (ξ - cellShift p d)
      · simp only [hB₁, hmdef]
        rw [ite_eq_left ⟨hd, hcmp⟩, ite_eq_left hcmp]
      · simp only [hB₁]
        rw [ite_eq_right (fun h => hcmp h.2), ite_eq_right hcmp]
    · have hzero : ∀ ξ, B₁ p d ξ = 0 := fun ξ => by
        simp only [hB₁]
        exact ite_eq_right fun h => hd h.1
      simp only [hzero, Finset.sum_const_zero]
      positivity
  have hF₁ : ∑ ξ, ∑ p, ∑ d, B₁ p d ξ ≤ 1 / 20000 := by
    calc ∑ ξ, ∑ p, ∑ d, B₁ p d ξ = ∑ p, ∑ d, ∑ ξ, B₁ p d ξ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ ≤ ∑ _p : Pairs (n / 4), ∑ _d : ZMod (Qm n M), Real.exp (-(k : ℝ) / 1152) :=
          Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun d _ => hone₁ p d
      _ = (Fintype.card (Pairs (n / 4)) : ℝ) * ((Qm n M : ℕ) : ℝ) *
            Real.exp (-(k : ℝ) / 1152) := by
          simp [Finset.card_univ, ZMod.card, mul_assoc]
      _ ≤ 1 / 20000 := hk
  -- family 2
  have hone₂ : ∀ S (ρ : Bool × Fin L' → LocH n M S),
      ∑ ξ, B₂ S ρ ξ ≤ Real.exp (-thrH n M L' S.card / 1152) := by
    intro S ρ
    by_cases hc : S.Nonempty ∧ thrH n M L' S.card < enW L (insideW S) (locShiftH (k := k) ρ)
    · have h₁ := mass_cmpW (q := Qm n M) hL hLq (insideW (k := k) S) (locShiftH ρ)
      have h₂ : Real.exp (-enW L (insideW S) (locShiftH (k := k) ρ) / 1152) ≤
          Real.exp (-thrH n M L' S.card / 1152) :=
        Real.exp_le_exp.mpr (by linarith [hc.2])
      refine le_trans (le_of_eq ?_) (h₁.trans h₂)
      refine Finset.sum_congr rfl fun ξ _ => ?_
      by_cases hcmp : fW L (insideW S) ξ ≤ fW L (insideW S) (ξ - locShiftH ρ)
      · simp only [hB₂, hmdef]
        rw [ite_eq_left ⟨hc.1, hc.2, hcmp⟩, ite_eq_left hcmp]
      · simp only [hB₂]
        rw [ite_eq_right (fun h => hcmp h.2.2), ite_eq_right hcmp]
    · have hzero : ∀ ξ, B₂ S ρ ξ = 0 := fun ξ => by
        simp only [hB₂]
        exact ite_eq_right fun h => hc ⟨h.1, h.2.1⟩
      simp only [hzero, Finset.sum_const_zero]
      positivity
  have hF₂ : ∑ ξ, ∑ S : Finset (Fin (n / 4)), ∑ ρ : Bool × Fin L' → LocH n M S, B₂ S ρ ξ ≤
      1 / 20000 := by
    calc ∑ ξ, ∑ S : Finset (Fin (n / 4)), ∑ ρ : Bool × Fin L' → LocH n M S, B₂ S ρ ξ
        = ∑ S : Finset (Fin (n / 4)), ∑ ρ : Bool × Fin L' → LocH n M S, ∑ ξ, B₂ S ρ ξ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun S _ => Finset.sum_comm
      _ ≤ ∑ S : Finset (Fin (n / 4)), ∑ _ρ : Bool × Fin L' → LocH n M S,
            Real.exp (-thrH n M L' S.card / 1152) :=
          Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun ρ _ => hone₂ S ρ
      _ = ∑ S : Finset (Fin (n / 4)), (1 / (2 * ((n / 4 : ℕ) : ℝ))) ^ S.card / 40000 := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact card_mul_exp_thrH hn L' S
      _ ≤ 1 / 20000 := by
          rw [← Finset.sum_div]
          have := sum_pow_card_le hn1
          linarith
  calc ∑ ξ ∈ Finset.univ.filter (fun ξ : CTorus n M k => ξ ∉ goodH n M k L L'),
        Complex.normSq (torusF (uAmpT L) ξ)
      ≤ ∑ ξ ∈ Finset.univ.filter (fun ξ : CTorus n M k => ξ ∉ goodH n M k L L'),
          ((∑ p, ∑ d, B₁ p d ξ) + ∑ S : Finset (Fin (n / 4)),
            ∑ ρ : Bool × Fin L' → LocH n M S, B₂ S ρ ξ) := Finset.sum_le_sum hcover
    _ ≤ ∑ ξ, ((∑ p, ∑ d, B₁ p d ξ) + ∑ S : Finset (Fin (n / 4)),
            ∑ ρ : Bool × Fin L' → LocH n M S, B₂ S ρ ξ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ξ _ _ =>
          add_nonneg (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun d _ => hB₁0 p d ξ)
            (Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun ρ _ => hB₂0 S ρ ξ)
    _ = (∑ ξ, ∑ p, ∑ d, B₁ p d ξ) + ∑ ξ, ∑ S : Finset (Fin (n / 4)),
          ∑ ρ : Bool × Fin L' → LocH n M S, B₂ S ρ ξ := Finset.sum_add_distrib
    _ ≤ 1 / 10000 := by linarith

end Good

/-! ### From the good set to the diameter -/

section Diameter

variable {n M k : ℕ}

/-- The exponent of a history at `(i, j)`. -/
def tHd {L' : ℕ} (h : Fin L' → HLab n M) (i j : Fin (n / 4)) : ZMod (Qm n M) :=
  ∑ r, uCoef (h r) i * vCoef (h r) j

theorem sum_shift_copy {L' : ℕ} (h : Fin L' → HLab n M) (x : Pairs (n / 4) × Fin k) :
    (∑ r, (copyModel n M k).shift (h r)) x = tHd h x.1.1.1 x.1.1.2 := by
  simp only [Finset.sum_apply, tHd]
  rfl

/-- The `2 L'` local labels of the difference of two histories. -/
def twoLocH (S : Finset (Fin (n / 4))) {L' : ℕ} (h' h : Fin L' → HLab n M) :
    Bool × Fin L' → LocH n M S :=
  fun e => if e.1 = true then toLocH S (negH (h e.2)) else toLocH S (h' e.2)

theorem locShift_twoLocH (S : Finset (Fin (n / 4))) {L' : ℕ} (h' h : Fin L' → HLab n M)
    {x : Pairs (n / 4) × Fin k} (hx : x ∈ insideW (k := k) S) :
    locShiftH (twoLocH S h' h) x = tHd h' x.1.1.1 x.1.1.2 - tHd h x.1.1.1 x.1.1.2 := by
  obtain ⟨hi, hj⟩ := (Finset.mem_filter.mp hx).2
  simp only [locShiftH, Fintype.sum_prod_type, Fintype.sum_bool, twoLocH, ite_true,
    Bool.false_eq_true, ite_false, locDH_toLocH S _ hi hj, uCoef_negH, vCoef_negH, tHd, neg_mul,
    Finset.sum_neg_distrib]
  ring

/-- **Two compatible histories from good starts.** Every off-diagonal entry of the difference is
within `1 / L` of the trivial phase, and the truncated energy on each `S` is at most the
threshold. -/
theorem compat_bounds {L L' : ℕ} {η : CTorus n M k} {h h' : Fin L' → HLab n M}
    (hG : η - ∑ r, (copyModel n M k).shift (h r) ∈ goodH n M k L L')
    (hG' : η - ∑ r, (copyModel n M k).shift (h' r) ∈ goodH n M k L L') :
    (∀ p : Pairs (n / 4), (L : ℝ) ^ 2 *
        ‖1 - (ZMod.stdAddChar (tHd h' p.1.1 p.1.2 - tHd h p.1.1 p.1.2) : ℂ)‖ ^ 2 < 1) ∧
    (∀ S : Finset (Fin (n / 4)), S.Nonempty →
      enW L (insideW (k := k) S)
        (fun x => tHd h' x.1.1.1 x.1.1.2 - tHd h x.1.1.1 x.1.1.2) ≤ thrH n M L' S.card) := by
  set U : CTorus n M k := fun x => tHd h' x.1.1.1 x.1.1.2 - tHd h x.1.1.1 x.1.1.2 with hU
  set ξ := η - ∑ r, (copyModel n M k).shift (h r) with hξ
  set ξ' := η - ∑ r, (copyModel n M k).shift (h' r) with hξ'
  have hξU : ∀ x, ξ' x = ξ x - U x := by
    intro x
    simp only [hξ, hξ', hU, Pi.sub_apply, sum_shift_copy]
    ring
  constructor
  · intro p
    by_contra hlt
    push Not at hlt
    set d := tHd h' p.1.1 p.1.2 - tHd h p.1.1 p.1.2 with hd
    have hUcell : ∀ x ∈ cellW (k := k) p, U x = d := by
      intro x hx
      have hx' : x.1 = p := (Finset.mem_filter.mp hx).2
      simp only [hU, hd, hx']
    have h₁ := hG.1 p d hlt
    have he₁ : fW L (cellW p) (ξ - cellShift p d) = fW L (cellW p) ξ' := by
      refine fW_congr L _ fun x hx => ?_
      have hx' : x.1 = p := (Finset.mem_filter.mp hx).2
      simp only [Pi.sub_apply, cellShift, hx', ite_true, hξU x, hUcell x hx]
    rw [he₁] at h₁
    have hneg : 1 ≤ (L : ℝ) ^ 2 * ‖1 - (ZMod.stdAddChar (-d) : ℂ)‖ ^ 2 := by
      rw [norm_one_sub_chi_neg']
      exact hlt
    have h₂ := hG'.1 p (-d) hneg
    have he₂ : fW L (cellW p) (ξ' - cellShift p (-d)) = fW L (cellW p) ξ := by
      refine fW_congr L _ fun x hx => ?_
      have hx' : x.1 = p := (Finset.mem_filter.mp hx).2
      simp only [Pi.sub_apply, cellShift, hx', ite_true, hξU x, hUcell x hx]
      ring
    rw [he₂] at h₂
    exact lt_asymm h₁ h₂
  · intro S hne
    by_contra hlt
    push Not at hlt
    have hloc₁ : ∀ x ∈ insideW (k := k) S, locShiftH (twoLocH S h' h) x = U x :=
      fun x hx => locShift_twoLocH S h' h hx
    have hE₁ : thrH n M L' S.card < enW L (insideW S) (locShiftH (k := k) (twoLocH S h' h)) := by
      have e : enW L (insideW (k := k) S) (locShiftH (twoLocH S h' h)) =
          enW L (insideW (k := k) S) U :=
        Finset.sum_congr rfl fun x hx => by rw [hloc₁ x hx]
      rw [e]
      exact hlt
    have h₁ := hG.2 S hne (twoLocH S h' h) hE₁
    have he₁ : fW L (insideW S) (ξ - locShiftH (twoLocH S h' h)) = fW L (insideW S) ξ' := by
      refine fW_congr L _ fun x hx => ?_
      simp only [Pi.sub_apply, hloc₁ x hx, hξU]
    rw [he₁] at h₁
    have hloc₂ : ∀ x ∈ insideW (k := k) S, locShiftH (twoLocH S h h') x = -U x := by
      intro x hx
      rw [locShift_twoLocH S h h' hx]
      simp only [hU]
      ring
    have hE₂ : thrH n M L' S.card < enW L (insideW S) (locShiftH (k := k) (twoLocH S h h')) := by
      have e : enW L (insideW (k := k) S) (locShiftH (twoLocH S h h')) =
          enW L (insideW (k := k) S) U :=
        Finset.sum_congr rfl fun x hx => by rw [hloc₂ x hx, bW_neg]
      rw [e]
      exact hlt
    have h₂ := hG'.2 S hne (twoLocH S h h') hE₂
    have he₂ : fW L (insideW S) (ξ' - locShiftH (twoLocH S h h')) = fW L (insideW S) ξ := by
      refine fW_congr L _ fun x hx => ?_
      simp only [Pi.sub_apply, hloc₂ x hx, hξU]
      ring
    rw [he₂] at h₂
    exact lt_asymm h₁ h₂

/-- A sum over the ordered pairs is the off-diagonal double sum. -/
theorem sum_pairs_eq {m : ℕ} (f : Fin m → Fin m → ℝ) :
    ∑ p : Pairs m, f p.1.1 p.1.2 = ∑ i, ∑ j, if i ≠ j then f i j else 0 := by
  rw [← Fintype.sum_prod_type' (f := fun i j => if i ≠ j then f i j else 0), ← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter fun x : Fin m × Fin m => x.1 ≠ x.2)
    (p := fun x => x.1 ≠ x.2) (by simp) (fun x => f x.1 x.2)).symm

/-- The truncated energy on the copies of the pairs inside `S` is `k` times the off-diagonal double
sum over `S`. -/
theorem enW_inside (L : ℕ) (S : Finset (Fin (n / 4)))
    (E : Fin (n / 4) → Fin (n / 4) → ZMod (Qm n M)) :
    enW L (insideW (k := k) S) (fun x => E x.1.1.1 x.1.1.2) =
      k * ∑ i ∈ S, ∑ j ∈ S, if i ≠ j then bW L (E i j) else 0 := by
  set F : Fin (n / 4) → Fin (n / 4) → ℝ := fun i j =>
    if i ∈ S ∧ j ∈ S then bW L (E i j) else 0 with hF
  have h₁ : enW L (insideW (k := k) S) (fun x => E x.1.1.1 x.1.1.2) =
      ∑ p : Pairs (n / 4), (k : ℝ) * F p.1.1 p.1.2 := by
    rw [enW, insideW, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [hF]
  rw [h₁, ← Finset.mul_sum, sum_pairs_eq F]
  congr 1
  have hin : ∀ i, (∑ j, if i ≠ j then F i j else 0) =
      if i ∈ S then ∑ j ∈ S, (if i ≠ j then bW L (E i j) else 0) else 0 := by
    intro i
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi, ← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun j hj => ?_
        simp [hF, hi, hj]
      · intro j _ hj
        simp [hF, hj]
    · rw [ite_eq_right hi]
      exact Finset.sum_eq_zero fun j _ => by simp [hF, hi]
  simp only [hin]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp

/-- The hereditary parameter of the diagonal lemma. -/
def jH (k L L' : ℕ) (lam : ℝ) : ℝ :=
  1 + ((k : ℝ) ^ 2 + 1152 * (lam + 7 * (L' : ℝ) + 11)) / ((k : ℝ) * (L : ℝ) ^ 2)

/-- **The hereditary hypothesis.** If every off-diagonal entry is within `1 / L` of the trivial
phase and the truncated energy is at most the threshold on all nonempty `S`, then the off-diagonal
energy on every `S` is at most `jH · |S|`. -/
theorem hereditary_H {L L' : ℕ} {lam : ℝ} (hk1 : 1 ≤ k) (hL1 : 1 ≤ L) (hlam0 : 0 ≤ lam)
    (hklam : 8 * lam ≤ k)
    (hthr : ∀ s : ℕ, 1 ≤ s → thrH n M L' s ≤
      1152 * ((s : ℝ) * lam + 6 * (L' : ℝ) * s + 8 * (L' : ℝ) * lam + 11))
    (E : Fin (n / 4) → Fin (n / 4) → ZMod (Qm n M))
    (hE₁ : ∀ i j, i ≠ j → (L : ℝ) ^ 2 * ‖1 - (ZMod.stdAddChar (E i j) : ℂ)‖ ^ 2 < 1)
    (hE₂ : ∀ S : Finset (Fin (n / 4)), S.Nonempty →
      enW L (insideW (k := k) S) (fun x => E x.1.1.1 x.1.1.2) ≤ thrH n M L' S.card)
    (S : Finset (Fin (n / 4))) :
    ∑ i ∈ S, ∑ j ∈ S, (if i ≠ j then ‖1 - (ZMod.stdAddChar (E i j) : ℂ)‖ ^ 2 else 0) ≤
      jH k L L' lam * S.card := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hL'0 : (0 : ℝ) ≤ L' := Nat.cast_nonneg _
  set s : ℝ := (S.card : ℝ) with hs
  have hs1 : 1 ≤ s := by
    simp only [hs]
    exact_mod_cast Finset.card_pos.mpr hne
  set Es : ℝ := ∑ i ∈ S, ∑ j ∈ S, (if i ≠ j then ‖1 - (ZMod.stdAddChar (E i j) : ℂ)‖ ^ 2 else 0)
    with hEs
  have hL2pos : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  have hkL : (0 : ℝ) < (k : ℝ) * (L : ℝ) ^ 2 := by positivity
  -- the truncation is inactive
  have hb : ∀ i j, i ≠ j → bW L (E i j) = (L : ℝ) ^ 2 * ‖1 - (ZMod.stdAddChar (E i j) : ℂ)‖ ^ 2 :=
    fun i j hij => min_eq_right (hE₁ i j hij).le
  -- the trivial bound
  have htriv : (L : ℝ) ^ 2 * Es ≤ s * s := by
    have hpt : ∀ i ∈ S, ∀ j ∈ S, (L : ℝ) ^ 2 *
        (if i ≠ j then ‖1 - (ZMod.stdAddChar (E i j) : ℂ)‖ ^ 2 else 0) ≤ 1 := by
      intro i _ j _
      split_ifs with hij
      · exact (hE₁ i j hij).le
      · simp
    calc (L : ℝ) ^ 2 * Es = ∑ i ∈ S, ∑ j ∈ S, (L : ℝ) ^ 2 *
          (if i ≠ j then ‖1 - (ZMod.stdAddChar (E i j) : ℂ)‖ ^ 2 else 0) := by
          simp only [hEs, Finset.mul_sum]
      _ ≤ ∑ _i ∈ S, ∑ _j ∈ S, (1 : ℝ) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpt i hi j hj
      _ = s * s := by simp [hs]
  -- the threshold bound
  have hthresh : (k : ℝ) * (L : ℝ) ^ 2 * Es ≤
      1152 * (s * lam + 6 * (L' : ℝ) * s + 8 * (L' : ℝ) * lam + 11) := by
    have h₁ := hE₂ S hne
    rw [enW_inside] at h₁
    have h₂ : (k : ℝ) * ∑ i ∈ S, ∑ j ∈ S, (if i ≠ j then bW L (E i j) else 0) =
        (k : ℝ) * (L : ℝ) ^ 2 * Es := by
      have hinner : ∑ i ∈ S, ∑ j ∈ S, (if i ≠ j then bW L (E i j) else 0) =
          (L : ℝ) ^ 2 * Es := by
        simp only [hEs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i ≠ j
        · simp [hij, hb i j hij]
        · simp [hij]
      rw [hinner]
      ring
    rw [h₂] at h₁
    exact h₁.trans (hthr _ (Finset.card_pos.mpr hne))
  have hJ : jH k L L' lam * s =
      s + s * ((k : ℝ) ^ 2 + 1152 * (lam + 7 * (L' : ℝ) + 11)) / ((k : ℝ) * (L : ℝ) ^ 2) := by
    simp only [jH]
    field_simp
  rw [hJ]
  have hfrac0 : 0 ≤ s * ((k : ℝ) ^ 2 + 1152 * (lam + 7 * (L' : ℝ) + 11)) /
      ((k : ℝ) * (L : ℝ) ^ 2) := by positivity
  suffices hmain : Es ≤ s * ((k : ℝ) ^ 2 + 1152 * (lam + 7 * (L' : ℝ) + 11)) /
      ((k : ℝ) * (L : ℝ) ^ 2) by linarith
  rw [le_div_iff₀ hkL]
  by_cases hcase : s ≤ k
  · -- few indices: the trivial bound
    have h₁ : Es * ((k : ℝ) * (L : ℝ) ^ 2) = (k : ℝ) * ((L : ℝ) ^ 2 * Es) := by ring
    rw [h₁]
    have h₂ : (k : ℝ) * ((L : ℝ) ^ 2 * Es) ≤ (k : ℝ) * (s * s) :=
      mul_le_mul_of_nonneg_left htriv (by linarith)
    have hs0 : 0 ≤ s := by linarith
    have h₃ : (k : ℝ) * (s * s) ≤ s * (k : ℝ) ^ 2 := by
      calc (k : ℝ) * (s * s) = s * ((k : ℝ) * s) := by ring
        _ ≤ s * ((k : ℝ) * k) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcase (by linarith)) hs0
        _ = s * (k : ℝ) ^ 2 := by ring
    have h₄ : 0 ≤ s * (1152 * (lam + 7 * (L' : ℝ) + 11)) := by positivity
    have h₅ : s * ((k : ℝ) ^ 2 + 1152 * (lam + 7 * (L' : ℝ) + 11)) =
        s * (k : ℝ) ^ 2 + s * (1152 * (lam + 7 * (L' : ℝ) + 11)) := by ring
    linarith
  · -- many indices: the threshold
    push Not at hcase
    have h₁ : 8 * (L' : ℝ) * lam ≤ (L' : ℝ) * s := by
      have : 8 * lam ≤ s := by linarith
      nlinarith
    have h₂ : (11 : ℝ) ≤ 11 * s := by linarith
    have h₃ : Es * ((k : ℝ) * (L : ℝ) ^ 2) ≤ 1152 * (s * (lam + 7 * (L' : ℝ) + 11)) := by
      calc Es * ((k : ℝ) * (L : ℝ) ^ 2) = (k : ℝ) * (L : ℝ) ^ 2 * Es := by ring
        _ ≤ 1152 * (s * lam + 6 * (L' : ℝ) * s + 8 * (L' : ℝ) * lam + 11) := hthresh
        _ ≤ 1152 * (s * (lam + 7 * (L' : ℝ) + 11)) := by nlinarith
    have h₄ : 0 ≤ s * (k : ℝ) ^ 2 := by positivity
    have h₅ : s * ((k : ℝ) ^ 2 + 1152 * (lam + 7 * (L' : ℝ) + 11)) =
        s * (k : ℝ) ^ 2 + 1152 * (s * (lam + 7 * (L' : ℝ) + 11)) := by ring
    linarith

/-- **The terminal diameter.** If `C₀` is the constant of `diagonal_phase_le`, the mark-phase vectors
of any two length-`L'` histories **starting in the good set and ending at the same torus point** are
at squared distance at most `C₀ · jH · 2 L' · log q`. -/
theorem copy_diameter {C₀ : ℝ}
    (hC : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (p q : ℕ) [NeZero q], 2 ≤ q →
      ∀ (u v : ι → Fin p → ZMod q) (J : ℝ), 1 ≤ J →
      (∀ S : Finset ι, ∑ i ∈ S, ∑ j ∈ S,
        (if i ≠ j then ‖1 - (ZMod.stdAddChar (u i ⬝ᵥ v j) : ℂ)‖ ^ 2 else 0) ≤ J * S.card) →
      ∑ i, ‖1 - (ZMod.stdAddChar (u i ⬝ᵥ v i) : ℂ)‖ ^ 2 ≤ C₀ * J * p * Real.log q)
    (hq : 2 ≤ Qm n M) {L L' : ℕ} {lam : ℝ} (hk1 : 1 ≤ k) (hL1 : 1 ≤ L) (hlam0 : 0 ≤ lam)
    (hklam : 8 * lam ≤ k)
    (hthr : ∀ s : ℕ, 1 ≤ s → thrH n M L' s ≤
      1152 * ((s : ℝ) * lam + 6 * (L' : ℝ) * s + 8 * (L' : ℝ) * lam + 11))
    (η : CTorus n M k) {z z' : Fin (n / 4) → ℂ}
    (hz : z ∈ (copyModel n M k).reach (goodH n M k L L') L' η)
    (hz' : z' ∈ (copyModel n M k).reach (goodH n M k L L') L' η) :
    qNormSq (z - z') ≤ C₀ * jH k L L' lam * ((L' + L' : ℕ) : ℝ) * Real.log (Qm n M : ℕ) := by
  obtain ⟨h, hG, rfl⟩ := (copyModel n M k).reach_spec _ L' η z hz
  obtain ⟨h', hG', rfl⟩ := (copyModel n M k).reach_spec _ L' η z' hz'
  set uV : Fin (n / 4) → Fin (L' + L') → ZMod (Qm n M) := fun i =>
    Fin.append (fun r => uCoef (h' r) i) (fun r => -uCoef (h r) i) with huV
  set vV : Fin (n / 4) → Fin (L' + L') → ZMod (Qm n M) := fun j =>
    Fin.append (fun r => vCoef (h' r) j) (fun r => vCoef (h r) j) with hvV
  have hdot : ∀ i j, uV i ⬝ᵥ vV j = tHd h' i j - tHd h i j := by
    intro i j
    simp only [dotProduct, huV, hvV, tHd, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
      neg_mul, Finset.sum_neg_distrib]
    ring
  obtain ⟨hb₁, hb₂⟩ := compat_bounds hG hG'
  have hJ1 : 1 ≤ jH k L L' lam := by
    have : 0 ≤ ((k : ℝ) ^ 2 + 1152 * (lam + 7 * (L' : ℝ) + 11)) / ((k : ℝ) * (L : ℝ) ^ 2) := by
      positivity
    simp only [jH]
    linarith
  have hher := hereditary_H (n := n) (M := M) (k := k) (L := L) (L' := L') hk1 hL1 hlam0 hklam hthr
    (fun i j => tHd h' i j - tHd h i j)
    (fun i j hij => hb₁ ⟨(i, j), hij⟩) hb₂
  have hdiag := hC (Fin (n / 4)) (L' + L') (Qm n M) hq uV vV (jH k L L' lam) hJ1
    (fun S => by
      simp only [hdot]
      exact hher S)
  refine le_trans (le_of_eq ?_) hdiag
  simp only [qNormSq, Pi.sub_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.normSq_eq_norm_sq, hdot]
  have hprod : ∀ g : Fin L' → HLab n M,
      (∏ r, (copyModel n M k).mark (g r) i) = ZMod.stdAddChar (-tHd g i i) := by
    intro g
    simp only [tHd, ← Finset.sum_neg_distrib, stdAddChar_sum]
    rfl
  rw [hprod, hprod]
  have e : (ZMod.stdAddChar (-tHd h i i) : ℂ) - ZMod.stdAddChar (-tHd h' i i) =
      -(ZMod.stdAddChar (-tHd h' i i) * (1 - ZMod.stdAddChar (tHd h' i i - tHd h i i))) := by
    have hadd : (ZMod.stdAddChar (-tHd h i i) : ℂ) =
        ZMod.stdAddChar (-tHd h' i i) * ZMod.stdAddChar (tHd h' i i - tHd h i i) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [hadd]
    ring
  rw [e, norm_neg, norm_mul, norm_stdAddChar, one_mul]

end Diameter

end

end CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower
