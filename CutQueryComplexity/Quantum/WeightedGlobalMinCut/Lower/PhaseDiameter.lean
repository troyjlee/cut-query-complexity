import QuantumQueryComplexity.Quantum.LowerBound.PhaseMatrix
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Matrix.Mul

set_option autoImplicit false

/-! # Diagonal phases from off-diagonal energy

The algebraic core of the lower bound (`diagonal_phase_le`). Let `P_ij = χ(u_i · v_j)` with
`u_i, v_j ∈ (ℤ/q)^p`. If `Σ_{i≠j ∈ S} |1 - P_ij|² ≤ J |S|` for **every** subset `S`, with `J ≥ 1`,
then `Σ_i |1 - P_ii|² ≤ C J p log q`, with a universal constant `C`.

The proof is the finite decoding argument of the plan:

1. `exists_pow_far`: each nontrivial diagonal phase has a power `r_i ≤ C / |1 - P_ii|` that is at
   distance at least `√2` from `1`;
2. `decode_card_le`: if the amplified diagonal is far from `1` and the amplified upper triangle has
   small energy, then `s` independent bits `b` can be recovered from `z = Σ b_j r_j v_j ∈ (ℤ/q)^p`
   and a short error mask, read in order. The later bits act as a noise whose mean is removed by a
   unit constant (`noise_bound`). Counting messages gives `s ≤ 10 (p log q + 1)`;
3. `sum_min_mul_le`: the weighted energy `Σ min(w_i, w_j) |1 - P_ij|²` is at most `J Σ w_i`;
4. `exists_thinned`: a random subset, with `i` retained with probability `ρ w_i`, has the
   properties required by step 2.
-/

open scoped Matrix

namespace CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower

noncomputable section
open scoped Classical

/-! ### The moved lemmas

The decoding and thinning lemmas, and the lemmas on characters of `ℤ/q`, are proved in
`QuantumQueryComplexity` (`Quantum/LowerBound/PhaseMatrix.lean`, `Polynomial/CyclicCharacter.lean`).
The declarations below keep their names, signatures and argument names here. The six definitions keep
their bodies, which are definitionally those of the library, and the theorems forward to it. -/

theorem sq_norm_one_sub {w : ℂ} (hw : ‖w‖ = 1) : ‖1 - w‖ ^ 2 = 2 - 2 * w.re :=
  QuantumQueryComplexity.PhaseMatrix.sq_norm_one_sub hw

theorem norm_one_sub_pow_le {z : ℂ} (hz : ‖z‖ = 1) (r : ℕ) :
    ‖1 - z ^ r‖ ≤ r * ‖1 - z‖ :=
  QuantumQueryComplexity.PhaseMatrix.norm_one_sub_pow_le hz r

/-- **Powers.** A unit number `z ≠ 1` has a power at squared distance at least `2` from `1`, with
exponent `O(1 / ‖1 - z‖)`. -/
theorem exists_pow_far {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) :
    ∃ r : ℕ, 1 ≤ r ∧ 2 ≤ ‖1 - z ^ r‖ ^ 2 ∧ (r : ℝ) ^ 2 * ‖1 - z‖ ^ 2 ≤ 23 :=
  QuantumQueryComplexity.PhaseMatrix.exists_pow_far hz hz1

theorem one_sub_prod_le {κ : Type} (s : Finset κ) (m : κ → ℝ)
    (h0 : ∀ j ∈ s, 0 ≤ m j) (h1 : ∀ j ∈ s, m j ≤ 1) :
    1 - ∏ j ∈ s, m j ≤ ∑ j ∈ s, (1 - m j) :=
  QuantumQueryComplexity.PhaseMatrix.one_sub_prod_le s m h0 h1

/-- **The noise of the later bits.** For independent fair bits, the product of the unit factors
`a_j^{b_j}` (`j ∈ A`) is close in mean square to a unit constant `c`. -/
theorem noise_bound {κ : Type} [Fintype κ] [DecidableEq κ] (a : κ → ℂ) (ha : ∀ j, ‖a j‖ = 1)
    (A : κ → Prop) [DecidablePred A] :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ∑ b : κ → Bool, ‖(∏ j, if A j ∧ b j = true then a j else 1) - c‖ ^ 2 ≤
        2 ^ Fintype.card κ * ((1 / 2) * ∑ j, if A j then ‖1 - a j‖ ^ 2 else 0) :=
  QuantumQueryComplexity.PhaseMatrix.noise_bound a ha A

/-! ### Decoding -/

section Decode

variable {κ : Type} [Fintype κ] [LinearOrder κ] {p q : ℕ} [NeZero q]

theorem norm_stdAddChar (x : ZMod q) : ‖(ZMod.stdAddChar x : ℂ)‖ = 1 :=
  QuantumQueryComplexity.CyclicCharacter.norm_stdAddChar x

theorem stdAddChar_sum {α : Type} (s : Finset α) (f : α → ZMod q) :
    (ZMod.stdAddChar (∑ j ∈ s, f j) : ℂ) = ∏ j ∈ s, (ZMod.stdAddChar (f j) : ℂ) :=
  QuantumQueryComplexity.CyclicCharacter.stdAddChar_sum s f

variable (u w : κ → Fin p → ZMod q)

/-- The amplified phase matrix. -/
def phaseQ (i j : κ) : ℂ := ZMod.stdAddChar (u i ⬝ᵥ w j)

omit [Fintype κ] [LinearOrder κ] in
theorem norm_phaseQ (i j : κ) : ‖phaseQ u w i j‖ = 1 := QuantumQueryComplexity.PhaseMatrix.norm_phaseQ u w i j

/-- The encoding of a message: the sum of the columns selected by the bits. -/
def encode (b : κ → Bool) : Fin p → ZMod q := ∑ j, if b j = true then w j else 0

omit [LinearOrder κ] in
theorem chi_encode (i : κ) (b : κ → Bool) (x : Fin p → ZMod q) (hx : x = encode w b) :
    (ZMod.stdAddChar (u i ⬝ᵥ x) : ℂ) = ∏ j, if b j = true then phaseQ u w i j else 1 :=
  QuantumQueryComplexity.PhaseMatrix.chi_encode u w i b x hx

/-- The inverse phases of the bits before `i`, which the decoder already knows. -/
def earlier (i : κ) (b : κ → Bool) : ℂ :=
  ∏ j, if j < i ∧ b j = true then star (phaseQ u w i j) else 1

/-- The phases of the bits after `i`: the noise. -/
def later (i : κ) (b : κ → Bool) : ℂ :=
  ∏ j, if i < j ∧ b j = true then phaseQ u w i j else 1

omit [Fintype κ] [LinearOrder κ] in
theorem star_mul_phaseQ (i j : κ) : phaseQ u w i j * star (phaseQ u w i j) = 1 :=
  QuantumQueryComplexity.PhaseMatrix.star_mul_phaseQ u w i j

theorem prod_mul_earlier (i : κ) (b : κ → Bool) :
    (∏ j, if b j = true then phaseQ u w i j else 1) * earlier u w i b =
      (if b i = true then phaseQ u w i i else 1) * later u w i b :=
  QuantumQueryComplexity.PhaseMatrix.prod_mul_earlier u w i b

/-- The decoder's prediction of bit `i`, from `z` and the earlier bits. -/
def predict (c : κ → ℂ) (z : Fin p → ZMod q) (b : κ → Bool) (i : κ) : Bool :=
  decide (‖star (c i) * ((ZMod.stdAddChar (u i ⬝ᵥ z) : ℂ) * earlier u w i b) - phaseQ u w i i‖ <
    ‖star (c i) * ((ZMod.stdAddChar (u i ⬝ᵥ z) : ℂ) * earlier u w i b) - 1‖)

/-- The set of bits the decoder gets wrong. -/
def errSet (c : κ → ℂ) (b : κ → Bool) : Finset κ :=
  Finset.univ.filter fun i => predict u w c (encode w b) b i ≠ b i

/-- The prediction only uses `z` and the bits before `i`. -/
theorem predict_congr (c : κ → ℂ) (z : Fin p → ZMod q) {b b' : κ → Bool} {i : κ}
    (h : ∀ j, j < i → b j = b' j) : predict u w c z b i = predict u w c z b' i :=
  QuantumQueryComplexity.PhaseMatrix.predict_congr u w c z h

/-- **The code is uniquely decodable**: the encoding and the error mask determine the message. -/
theorem encode_errSet_injective (c : κ → ℂ) {b b' : κ → Bool}
    (hz : encode w b = encode w b') (he : errSet u w c b = errSet u w c b') : b = b' :=
  QuantumQueryComplexity.PhaseMatrix.encode_errSet_injective u w c hz he

/-- If the noise is close to `c i`, the prediction is correct. -/
theorem predict_eq (c : κ → ℂ) (hc : ∀ i, ‖c i‖ = 1) (b : κ → Bool) (i : κ)
    (hdiag : 2 ≤ ‖1 - phaseQ u w i i‖ ^ 2) (hclose : ‖later u w i b - c i‖ ^ 2 < 1 / 2) :
    predict u w c (encode w b) b i = b i :=
  QuantumQueryComplexity.PhaseMatrix.predict_eq u w c hc b i hdiag hclose

end Decode

/-- **Counting.** If the diagonal is far from `1` and the upper triangle has energy at most `s/32`,
then the number `s` of indices is at most `10 (p log q + 1)`. -/
theorem decode_card_le {κ : Type} [Fintype κ] [LinearOrder κ] {p q : ℕ} [NeZero q] (hq : 2 ≤ q)
    (u w : κ → Fin p → ZMod q)
    (hdiag : ∀ i, 2 ≤ ‖1 - phaseQ u w i i‖ ^ 2)
    (hoff : ∑ i, ∑ j, (if i < j then ‖1 - phaseQ u w i j‖ ^ 2 else 0) ≤
      (Fintype.card κ : ℝ) / 32) :
    (Fintype.card κ : ℝ) ≤ 10 * (p * Real.log q + 1) :=
  QuantumQueryComplexity.PhaseMatrix.decode_card_le hq u w hdiag hoff

/-- **The weighted energy.** If every subset has energy at most `J` per index, then the energy
weighted by `min(w_i, w_j)` is at most `J Σ w_i`. -/
theorem sum_min_mul_le {ι : Type} [DecidableEq ι] (e : ι → ι → ℝ) (J : ℝ)
    (hJ : ∀ S : Finset ι, ∑ i ∈ S, ∑ j ∈ S, (if i ≠ j then e i j else 0) ≤ J * S.card)
    (S : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) :
    ∑ i ∈ S, ∑ j ∈ S, (if i ≠ j then min (w i) (w j) * e i j else 0) ≤ J * ∑ i ∈ S, w i :=
  QuantumQueryComplexity.PhaseMatrix.sum_min_mul_le e J hJ S w hw

/-- **Rounding a product distribution.** For retention probabilities `π`, some subset does at least
as well as the mean for the objective `|S| - 32 Σ_{i,j ∈ S} d_ij`, when `d` vanishes on the
diagonal. -/
theorem exists_thinned {κ : Type} [Fintype κ] [DecidableEq κ] (π : κ → ℝ) (h0 : ∀ i, 0 ≤ π i)
    (h1 : ∀ i, π i ≤ 1) (d : κ → κ → ℝ) (hd : ∀ i, d i i = 0) :
    ∃ x : κ → Bool,
      ∑ i, π i - 32 * ∑ i, ∑ j, π i * π j * d i j ≤
        ∑ i, (if x i = true then (1 : ℝ) else 0) -
          32 * ∑ i, ∑ j, (if x i = true ∧ x j = true then d i j else 0) :=
  QuantumQueryComplexity.PhaseMatrix.exists_thinned π h0 h1 d hd

/-- The diagonal bound for positive diagonal weights, sorted increasingly. -/
theorem diagonal_fin {N p q : ℕ} [NeZero q] (hq : 2 ≤ q) (u v : Fin N → Fin p → ZMod q)
    (hpos : ∀ i, 0 < ‖1 - phaseQ u v i i‖ ^ 2)
    (hmono : Monotone fun i => ‖1 - phaseQ u v i i‖ ^ 2) (J : ℝ) (hJ1 : 1 ≤ J)
    (hJ : ∀ S : Finset (Fin N),
      ∑ i ∈ S, ∑ j ∈ S, (if i ≠ j then ‖1 - phaseQ u v i j‖ ^ 2 else 0) ≤ J * S.card) :
    ∑ i, ‖1 - phaseQ u v i i‖ ^ 2 ≤ 29440 * J * (p * Real.log q + 1) := by
  set W : Fin N → ℝ := fun i => ‖1 - phaseQ u v i i‖ ^ 2 with hW
  have hne : ∀ i, phaseQ u v i i ≠ 1 := by
    intro i h
    have := hpos i
    rw [h] at this
    simp at this
  choose r hr1 hrfar hrsize using fun i => exists_pow_far (norm_phaseQ u v i i) (hne i)
  -- the amplified columns
  set v' : Fin N → Fin p → ZMod q := fun j => r j • v j with hv'
  have hQ' : ∀ i j, phaseQ u v' i j = phaseQ u v i j ^ r j := by
    intro i j
    simp only [phaseQ, hv', dotProduct_smul]
    exact AddChar.map_nsmul_eq_pow _ _ _
  have hW4 : ∀ i, W i ≤ 4 := by
    intro i
    simp only [hW]
    have h₁ : ‖1 - phaseQ u v i i‖ ≤ 2 := by
      calc ‖1 - phaseQ u v i i‖ ≤ ‖(1 : ℂ)‖ + ‖phaseQ u v i i‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_phaseQ]; norm_num
    have h₀ := norm_nonneg (1 - phaseQ u v i i)
    nlinarith
  have hJpos : 0 < J := by linarith
  set ρ : ℝ := 1 / (1472 * J) with hρ
  have hρpos : 0 < ρ := by positivity
  have hρJ : ρ * J = 1 / 1472 := by
    rw [hρ]
    field_simp
  have hρle : ρ ≤ 1 / 1472 := by
    have : ρ * 1 ≤ ρ * J := mul_le_mul_of_nonneg_left hJ1 hρpos.le
    linarith
  set π : Fin N → ℝ := fun i => ρ * W i with hπ
  have hπ0 : ∀ i, 0 ≤ π i := fun i => mul_nonneg hρpos.le (hpos i).le
  have hπ1 : ∀ i, π i ≤ 1 := fun i => by
    simp only [hπ]
    nlinarith [hW4 i, (hpos i).le]
  set d : Fin N → Fin N → ℝ := fun i j =>
    if i < j then ‖1 - phaseQ u v' i j‖ ^ 2 else 0 with hd
  have hdd : ∀ i, d i i = 0 := fun i => by simp [hd]
  have hd0 : ∀ i j, 0 ≤ d i j := fun i j => by
    simp only [hd]
    split_ifs <;> positivity
  obtain ⟨x, hx⟩ := exists_thinned π hπ0 hπ1 d hdd
  -- the mean of the objective
  set e : Fin N → Fin N → ℝ := fun i j => ‖1 - phaseQ u v i j‖ ^ 2 with he
  have he0 : ∀ i j, 0 ≤ e i j := fun i j => by simp only [he]; positivity
  have hterm : ∀ i j, π i * π j * d i j ≤
      23 * ρ ^ 2 * (if i ≠ j then min (W i) (W j) * e i j else 0) := by
    intro i j
    by_cases hij : i < j
    · have hne' : i ≠ j := ne_of_lt hij
      simp only [hd, hij, ite_true, hne', ne_eq, not_false_eq_true]
      have hmin : min (W i) (W j) = W i := min_eq_left (hmono hij.le)
      rw [hmin, hQ']
      have hpow : ‖1 - phaseQ u v i j ^ r j‖ ^ 2 ≤ (r j : ℝ) ^ 2 * e i j := by
        have h := norm_one_sub_pow_le (norm_phaseQ u v i j) (r j)
        have h₀ := norm_nonneg (1 - phaseQ u v i j ^ r j)
        calc ‖1 - phaseQ u v i j ^ r j‖ ^ 2 ≤ ((r j : ℝ) * ‖1 - phaseQ u v i j‖) ^ 2 :=
              pow_le_pow_left₀ h₀ h 2
          _ = (r j : ℝ) ^ 2 * e i j := by simp only [he]; ring
      have hrW : (r j : ℝ) ^ 2 * W j ≤ 23 := hrsize j
      have hWi : 0 ≤ W i := (hpos i).le
      have hWj : 0 ≤ W j := (hpos j).le
      have heij := he0 i j
      calc ρ * W i * (ρ * W j) * ‖1 - phaseQ u v i j ^ r j‖ ^ 2
          ≤ ρ * W i * (ρ * W j) * ((r j : ℝ) ^ 2 * e i j) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = ρ ^ 2 * W i * e i j * ((r j : ℝ) ^ 2 * W j) := by ring
        _ ≤ ρ ^ 2 * W i * e i j * 23 :=
            mul_le_mul_of_nonneg_left hrW (by positivity)
        _ = 23 * ρ ^ 2 * (W i * e i j) := by ring
    · have h0 : d i j = 0 := by simp [hd, hij]
      rw [h0, mul_zero]
      have hnn : 0 ≤ (if i ≠ j then min (W i) (W j) * e i j else 0) := by
        split_ifs
        · exact mul_nonneg (le_min (hpos i).le (hpos j).le) (he0 i j)
        · exact le_rfl
      positivity
  have hmin := sum_min_mul_le e J hJ Finset.univ W (fun i _ => (hpos i).le)
  have hsumW0 : 0 ≤ ∑ i, W i := Finset.sum_nonneg fun i _ => (hpos i).le
  have hquad : ∑ i, ∑ j, π i * π j * d i j ≤ 23 * ρ ^ 2 * (J * ∑ i, W i) := by
    calc ∑ i, ∑ j, π i * π j * d i j
        ≤ ∑ i, ∑ j, 23 * ρ ^ 2 * (if i ≠ j then min (W i) (W j) * e i j else 0) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      _ = 23 * ρ ^ 2 * ∑ i, ∑ j, (if i ≠ j then min (W i) (W j) * e i j else 0) := by
          simp only [Finset.mul_sum]
      _ ≤ 23 * ρ ^ 2 * (J * ∑ i, W i) :=
          mul_le_mul_of_nonneg_left hmin (by positivity)
  have hsumπ : ∑ i, π i = ρ * ∑ i, W i := by rw [Finset.mul_sum]
  have hmean : ρ * (∑ i, W i) / 2 ≤ ∑ i, π i - 32 * ∑ i, ∑ j, π i * π j * d i j := by
    have e₁ : 32 * (23 * ρ ^ 2 * (J * ∑ i, W i)) = ρ * (∑ i, W i) / 2 := by
      calc 32 * (23 * ρ ^ 2 * (J * ∑ i, W i)) = 736 * (ρ * J) * (ρ * ∑ i, W i) := by ring
        _ = ρ * (∑ i, W i) / 2 := by rw [hρJ]; ring
    rw [hsumπ]
    linarith
  -- the retained set
  set S : Finset (Fin N) := Finset.univ.filter fun i => x i = true with hS
  have hcard : ∑ i, (if x i = true then (1 : ℝ) else 0) = S.card := by
    simp [hS]
  have hpairs : ∑ i, ∑ j, (if x i = true ∧ x j = true then d i j else 0) =
      ∑ i ∈ S, ∑ j ∈ S, d i j := by
    simp only [hS, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : x i = true
    · simp [hi]
    · simp [hi]
  rw [hcard, hpairs] at hx
  have hobj := hmean.trans hx
  have hE0 : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, d i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hd0 i j
  have hmean0 : 0 ≤ ρ * (∑ i, W i) / 2 := by positivity
  have hS1 : ρ * (∑ i, W i) / 2 ≤ S.card := by linarith
  have hS2 : ∑ i ∈ S, ∑ j ∈ S, d i j ≤ (S.card : ℝ) / 32 := by linarith
  -- decode on the retained set
  have hdecode := decode_card_le (κ := ↥S) hq (fun i => u i.1) (fun j => v' j.1)
    (fun i => by
      change 2 ≤ ‖1 - phaseQ u v' i.1 i.1‖ ^ 2
      rw [hQ']
      exact hrfar i.1)
    (by
      rw [Fintype.card_coe]
      refine le_trans (le_of_eq ?_) hS2
      rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hd, Subtype.coe_lt_coe]
      rfl)
  rw [Fintype.card_coe] at hdecode
  have hfinal : ρ * (∑ i, W i) ≤ 20 * (p * Real.log q + 1) := by linarith
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hA : 0 ≤ (p : ℝ) * Real.log q + 1 := by positivity
  have hJW : ∑ i, W i = 1472 * J * (ρ * ∑ i, W i) := by
    rw [hρ]
    field_simp
  calc ∑ i, ‖1 - phaseQ u v i i‖ ^ 2 = ∑ i, W i := rfl
    _ = 1472 * J * (ρ * ∑ i, W i) := hJW
    _ ≤ 1472 * J * (20 * (p * Real.log q + 1)) :=
        mul_le_mul_of_nonneg_left hfinal (by positivity)
    _ = 29440 * J * (p * Real.log q + 1) := by ring

/-- **Diagonal phases from off-diagonal energy.** There is a universal `C` such that, for
`P_ij = χ(u_i · v_j)` with `u_i, v_j ∈ (ℤ/q)^p`, `q ≥ 2`, and `J ≥ 1`: if
`Σ_{i≠j ∈ S} |1 - P_ij|² ≤ J |S|` for every subset `S`, then `Σ_i |1 - P_ii|² ≤ C J p log q`. -/
theorem diagonal_phase_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (p q : ℕ) [NeZero q], 2 ≤ q →
      ∀ (u v : ι → Fin p → ZMod q) (J : ℝ), 1 ≤ J →
      (∀ S : Finset ι, ∑ i ∈ S, ∑ j ∈ S,
        (if i ≠ j then ‖1 - (ZMod.stdAddChar (u i ⬝ᵥ v j) : ℂ)‖ ^ 2 else 0) ≤ J * S.card) →
      ∑ i, ‖1 - (ZMod.stdAddChar (u i ⬝ᵥ v i) : ℂ)‖ ^ 2 ≤ C * J * p * Real.log q := by
  refine ⟨88320, by norm_num, ?_⟩
  intro ι _ _ p q _ hq u v J hJ1 hJ
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log q := by
    have h₁ : Real.log 2 ≤ Real.log q :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hq)
    have h₂ := Real.log_two_gt_d9
    linarith
  have hJ0 : 0 < J := by linarith
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · -- no inner dimension: all phases are `1`
    simp [dotProduct]
  set W : ι → ℝ := fun i => ‖1 - (ZMod.stdAddChar (u i ⬝ᵥ v i) : ℂ)‖ ^ 2 with hW
  have hW0 : ∀ i, 0 ≤ W i := fun i => by simp only [hW]; positivity
  -- the indices of positive weight, sorted
  let I := {i : ι // 0 < W i}
  let N := Fintype.card I
  let e₀ : Fin N ≃ I := (Fintype.equivFin I).symm
  let f : Fin N → ℝ := fun k => W (e₀ k).1
  let σ := Tuple.sort f
  let g : Fin N → ι := fun k => (e₀ (σ k)).1
  have hginj : Function.Injective g := fun a b h =>
    σ.injective (e₀.injective (Subtype.ext h))
  have hphase : ∀ i j, phaseQ (fun k => u (g k)) (fun k => v (g k)) i j =
      (ZMod.stdAddChar (u (g i) ⬝ᵥ v (g j)) : ℂ) := fun _ _ => rfl
  have hfin := diagonal_fin hq (fun k => u (g k)) (fun k => v (g k))
    (fun i => by
      rw [hphase]
      exact (e₀ (σ i)).2)
    (by
      have hm := Tuple.monotone_sort f
      intro a b hab
      simp only [hphase]
      exact hm hab)
    J hJ1
    (by
      intro S
      have h := hJ (S.map ⟨g, hginj⟩)
      simp only [Finset.sum_map, Function.Embedding.coeFn_mk, Finset.card_map] at h
      refine le_trans (le_of_eq ?_) h
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hphase]
      by_cases hij : i = j
      · simp [hij]
      · have : g i ≠ g j := fun h => hij (hginj h)
        simp [hij, this])
  have hsum : ∑ k, ‖1 - phaseQ (fun k => u (g k)) (fun k => v (g k)) k k‖ ^ 2 = ∑ i, W i := by
    simp only [hphase]
    calc ∑ k : Fin N, ‖1 - (ZMod.stdAddChar (u (g k) ⬝ᵥ v (g k)) : ℂ)‖ ^ 2
        = ∑ k : Fin N, W (e₀ (σ k)).1 := rfl
      _ = ∑ k : Fin N, W (e₀ k).1 := Equiv.sum_comp σ fun k => W (e₀ k).1
      _ = ∑ i : I, W i.1 := Equiv.sum_comp e₀ fun i : I => W i.1
      _ = ∑ i ∈ Finset.univ.filter (fun i => 0 < W i), W i :=
          (Finset.sum_subtype (Finset.univ.filter fun i => 0 < W i) (p := fun i => 0 < W i)
            (fun i => by simp) W).symm
      _ = ∑ i, W i := by
          refine Finset.sum_filter_of_ne fun i _ hi => ?_
          exact lt_of_le_of_ne (hW0 i) (Ne.symm hi)
  rw [hsum] at hfin
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hA : (p : ℝ) * Real.log q + 1 ≤ 3 * (p * Real.log q) := by nlinarith
  calc ∑ i, W i ≤ 29440 * J * (p * Real.log q + 1) := hfin
    _ ≤ 29440 * J * (3 * (p * Real.log q)) :=
        mul_le_mul_of_nonneg_left hA (by positivity)
    _ = 88320 * J * p * Real.log q := by ring

end

end CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower
