import CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower.ZeroError.GoodSet
import CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower.Endpoint

set_option autoImplicit false

/-! # The fixed-budget bound for one-sided certification

1. `phase_bound`: a phase-oracle algorithm with `L` phase queries, at any modulus `3 ≤ q ≤ (2N)²`,
   whose acceptance probability averaged over the blocks is at least `a` without switches and zero
   on every odd set of switches, has `m ≤ K (L + 1)(2 L log q + 1)`, with `m = 2⌊N/8⌋` and one
   universal `K`, for all large `N` (depending on `a`).
2. `certifiesHigh_lower_of`: native algorithms make two phase queries per cut query, at the modulus
   `q = N² + 1` of the native answer alphabet, so `N ≤ C T² log(2N)`. A zero-query algorithm
   accepts all inputs with the same probability and certifies nothing.
3. **`certifiesHigh_lower`**: the case `a = 1/2`.
4. `certifiesHigh_lower_add`: the same for the additive answer register of the manuscript, at the
   smallest power of two above `max(N², 2)`, with one phase query per cut query.
-/

open scoped Matrix
open CutQueryComplexity QuantumQueryComplexity

namespace CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower.ZeroError

noncomputable section
open scoped Classical

/-- The acceptance probability of a phase algorithm, averaged over the blocks. -/
def phaseAvg {N q : ℕ} [NeZero q] {W : Type} [Fintype W] [DecidableEq W]
    (A : QAlg (Finset (Fin N)) (ZMod q) Bool W) (L : ℕ) (S : Finset (Fin (2 * (N / 8)))) : ℝ :=
  (∑ h : Noise (N / 8), qProb A.readout (zqState A (cutZ N q (hardGraph N h S)) L) true) /
    (Fintype.card (Noise (N / 8)) : ℝ)

/-- **The legal measurement law**: on the Boolean cube the acceptance of the affine family is the
average over the hard graphs. -/
theorem accept_eq_phaseAvg {N q : ℕ} [NeZero q] (hq : 2 ≤ q) {W : Type} [Fintype W]
    [DecidableEq W] (A : QAlg (Finset (Fin N)) (ZMod q) Bool W) (L : ℕ)
    (S : Finset (Fin (2 * (N / 8)))) :
    (blockFam N q).accept A L true (prodAmpO B₀) (boolPt S) = phaseAvg A L S := by
  rw [AffineFamily.accept, sum_normSq_prodAmpO_mul hq
    (fun U => qProb A.readout (zqState A ((blockFam N q).input U (boolPt S)) L) true), phaseAvg]
  simp only [blockFam_input]

/-- The number of labels. -/
theorem card_BLab (N q : ℕ) [NeZero q] : Fintype.card (BLab N q) = 2 ^ N * q + 1 := by
  simp [BLab, Fintype.card_option, Fintype.card_prod, Fintype.card_finset, ZMod.card]

theorem log_card_BLab_le {N q : ℕ} [NeZero q] (hN : 1 ≤ N) (hqN : q ≤ (2 * N) ^ 2) :
    Real.log (Fintype.card (BLab N q)) ≤ 6 * N := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hcard : (Fintype.card (BLab N q) : ℝ) ≤ 2 ^ (N + 1) * (2 * (N : ℝ)) ^ 2 := by
    have h₁ : Fintype.card (BLab N q) ≤ 2 ^ (N + 1) * (2 * N) ^ 2 := by
      rw [card_BLab]
      have h₂ : 2 ^ N * q + 1 ≤ 2 ^ (N + 1) * q := by
        have : 1 ≤ 2 ^ N * q := Nat.one_le_iff_ne_zero.mpr (by positivity)
        rw [pow_succ]
        linarith
      exact h₂.trans (Nat.mul_le_mul_left _ hqN)
    exact_mod_cast h₁
  have hpos : (0 : ℝ) < Fintype.card (BLab N q) := by
    exact_mod_cast Fintype.card_pos
  have hlog2N : Real.log (2 * (N : ℝ)) ≤ 2 * N := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 2 * N)
    linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hlog20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  calc Real.log (Fintype.card (BLab N q))
      ≤ Real.log (2 ^ (N + 1) * (2 * (N : ℝ)) ^ 2) := Real.log_le_log hpos hcard
    _ = (N + 1) * Real.log 2 + 2 * Real.log (2 * (N : ℝ)) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        push_cast
        ring
    _ ≤ (N + 1) * Real.log 2 + 2 * (2 * N) := by linarith
    _ ≤ 6 * N := by
        have h2 := Real.log_two_lt_d9
        have : ((N : ℝ) + 1) * Real.log 2 ≤ (N + 1) * 0.6931471808 :=
          mul_le_mul_of_nonneg_left h2.le (by linarith)
        linarith

theorem one_le_cardR_Block : 1 ≤ cardR Block := by
  unfold cardR
  have : Nonempty Block := ⟨B₀⟩
  exact_mod_cast Fintype.card_pos (α := Block)

/-- The constant of the phase bound. -/
def phaseK : ℝ := 5 * (117760 / (4 / 2 ^ 16) ^ 2) * 996 * cardR Block ^ 2

theorem phaseK_pos : 0 < phaseK := by
  have := cardR_pos B₀
  unfold phaseK
  positivity

/-- **The phase bound.** For every completeness `a > 0` and all large `N`: a phase-oracle algorithm
with `L` phase queries at a modulus `3 ≤ q ≤ (2N)²`, whose acceptance probability averaged over the
blocks is at least `a` without switches and zero on every odd set of switches, has
`N ≤ K (L + 1)(2 L log q + 1)`. The constant does not depend on `a`. -/
theorem phase_bound {a : ℝ} (ha : 0 < a) : ∃ N₀ : ℕ, 272 ≤ N₀ ∧ ∀ N ≥ N₀,
    ∀ (q : ℕ) [NeZero q], 3 ≤ q → q ≤ (2 * N) ^ 2 →
    ∀ (L : ℕ) (W : Type) [Fintype W] [DecidableEq W]
      (A : QAlg (Finset (Fin N)) (ZMod q) Bool W),
      a ≤ phaseAvg A L ∅ →
      (∀ S : Finset (Fin (2 * (N / 8))), Odd S.card → phaseAvg A L S = 0) →
      (N : ℝ) ≤ phaseK * ((L : ℝ) + 1) * (2 * (L : ℝ) * Real.log q + 1) := by
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 3 * a / 4)
    (by norm_num : (1 / 2 : ℝ) < 1)
  set n₁ : ℕ := ⌈3 + Real.log (1 / a)⌉₊ with hn₁
  refine ⟨max 272 (8 * max n₀ n₁), le_max_left _ _, ?_⟩
  intro N hN q _ hq3 hqN L W _ _ A hnull hodd
  have hN272 : 272 ≤ N := le_trans (le_max_left _ _) hN
  have hN8 : 8 * max n₀ n₁ ≤ N := le_trans (le_max_right _ _) hN
  have hk : 34 ≤ N / 8 := by omega
  have hq2 : 2 ≤ q := by omega
  set m : ℕ := 2 * (N / 8) with hm
  have hmn₀ : n₀ ≤ m := by
    have := le_max_left n₀ n₁
    omega
  have hmn₁ : n₁ ≤ m := by
    have := le_max_right n₀ n₁
    omega
  have hm1 : 1 ≤ m := by omega
  have hNm : (N : ℝ) ≤ 5 * (m : ℝ) := by
    have : N ≤ 5 * m := by omega
    exact_mod_cast this
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hlog1a : 3 + Real.log (1 / a) ≤ m := by
    have h₁ : 3 + Real.log (1 / a) ≤ (n₁ : ℝ) := Nat.le_ceil _
    have h₂ : (n₁ : ℝ) ≤ m := by exact_mod_cast hmn₁
    linarith
  have hcardm : Fintype.card (Fin (2 * (N / 8))) = m := Fintype.card_fin _
  -- the discarded mass
  set ε : ℝ := (a / 2 ^ (m + 3)) ^ 2 with hε
  have hεpos : 0 < ε := by positivity
  have hsqrt : Real.sqrt ε = a / 2 ^ (m + 3) := Real.sqrt_sq (by positivity)
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = cardR Block := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := hb ▸ one_le_cardR_Block
  set lc : ℝ := Real.log (Fintype.card (BLab N q)) with hlc
  set θ : ℝ := 16 * b ^ 2 * (2 * (L : ℝ) * lc - Real.log ε) with hθ
  have hmass : ∑ ξ ∈ Finset.univ.filter (fun ξ => ξ ∉ goodSet N q L θ),
      Complex.normSq (torusFourier (prodAmpO B₀) ξ) ≤ ε := by
    have hcardpos : (0 : ℝ) < Fintype.card (BLab N q) := by exact_mod_cast Fintype.card_pos
    refine (mass_not_good hq3 L θ).trans (le_of_eq ?_)
    have e₁ : -θ / (16 * cardR Block ^ 2) = -(2 * (L : ℝ) * lc) + Real.log ε := by
      rw [hθ, ← hb]
      field_simp
      ring
    have e₂ : Real.exp (-(2 * (L : ℝ) * lc)) =
        ((Fintype.card (BLab N q) : ℝ) ^ (2 * L))⁻¹ := by
      rw [Real.exp_neg, hlc]
      congr 1
      have : 2 * (L : ℝ) * Real.log (Fintype.card (BLab N q)) =
          Real.log ((Fintype.card (BLab N q) : ℝ) ^ (2 * L)) := by
        rw [Real.log_pow]
        push_cast
        ring
      rw [this, Real.exp_log (by positivity)]
    rw [e₁, Real.exp_add, e₂, Real.exp_log hεpos, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
  -- an expensive pair of histories
  have hgap : (1 / 4 : ℝ) ^ Fintype.card (Fin (2 * (N / 8))) <
      a / 2 ^ Fintype.card (Fin (2 * (N / 8))) - 2 * Real.sqrt ε := by
    rw [hcardm, hsqrt]
    have hp : (0 : ℝ) < 2 ^ m := by positivity
    have h₁ : (1 / 2 : ℝ) ^ m < 3 * a / 4 :=
      lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn₀) hn₀
    have e₁ : (1 / 4 : ℝ) ^ m = (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m := by
      rw [← mul_pow]
      norm_num
    have e₂ : a / 2 ^ m - 2 * (a / 2 ^ (m + 3)) = 3 * a / 4 * (1 / 2 : ℝ) ^ m := by
      rw [pow_add, one_div, inv_pow]
      field_simp
      ring
    rw [e₁, e₂]
    exact mul_lt_mul_of_pos_right h₁ (by positivity)
  obtain ⟨η, h, h', hG, hG', hlarge⟩ := (blockFam N q).exists_large_history_pair hq2 A L true
    (sum_normSq_prodAmpO hq2) (goodSet N q L θ) hmass
    (by rw [accept_eq_phaseAvg hq2]; exact hnull)
    (fun S hS => by rw [accept_eq_phaseAvg hq2]; exact hodd S hS) hgap
  have hen := obsEnergy_le_of_good (h := h) (h' := h') hG hG'
  have hoff := offdiag_le hk h h'
  -- the threshold
  have hθle : θ ≤ 960 * b ^ 2 * ((L : ℝ) + 1) * m := by
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have h₁ : lc ≤ 30 * m := by
      have := log_card_BLab_le (q := q) (by omega : 1 ≤ N) hqN
      rw [← hlc] at this
      linarith
    have h₂ : -Real.log ε ≤ 4 * m := by
      rw [hε, Real.log_pow, Real.log_div ha.ne' (by positivity), Real.log_pow]
      have e : Real.log (1 / a) = -Real.log a := by rw [one_div, Real.log_inv]
      rw [e] at hlog1a
      have h2 : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9
        linarith
      have h3 : ((m + 3 : ℕ) : ℝ) * Real.log 2 ≤ ((m + 3 : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      push_cast at h3 ⊢
      linarith
    have h₃ : 2 * (L : ℝ) * lc ≤ 2 * (L : ℝ) * (30 * m) :=
      mul_le_mul_of_nonneg_left h₁ (mul_nonneg (by norm_num) hL0)
    have h₄ : 2 * (L : ℝ) * lc - Real.log ε ≤ 60 * ((L : ℝ) + 1) * m := by nlinarith
    calc θ ≤ 16 * b ^ 2 * (60 * ((L : ℝ) + 1) * m) :=
          mul_le_mul_of_nonneg_left h₄ (by positivity)
      _ = _ := by ring
  set J : ℝ := 996 * b ^ 2 * ((L : ℝ) + 1) with hJ
  have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    linarith
  have hbL : 1 ≤ b ^ 2 * ((L : ℝ) + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb1) hL1
  have hJ1 : 1 ≤ J := by
    rw [hJ]
    nlinarith
  -- the factorization of the difference
  let Idx := Bool × Fin L
  have hcardIdx : Fintype.card Idx = 2 * L := by simp [Idx]
  let Φ : Fin (2 * L) ≃ Idx := (Fintype.equivFinOfCardEq hcardIdx).symm
  let uu : Fin (2 * (N / 8)) → Idx → ZMod q := fun i e =>
    if e.1 = true then -rowF (h e.2) i else rowF (h' e.2) i
  let vv : Fin (2 * (N / 8)) → Idx → ZMod q := fun j e =>
    if e.1 = true then colF (h e.2) j else colF (h' e.2) j
  have hdot : ∀ i j, (fun k => uu i (Φ k)) ⬝ᵥ (fun k => vv j (Φ k)) = tE h' i j - tE h i j := by
    intro i j
    have h₁ : (fun k => uu i (Φ k)) ⬝ᵥ (fun k => vv j (Φ k)) = ∑ e : Idx, uu i e * vv j e :=
      Equiv.sum_comp Φ (fun e => uu i e * vv j e)
    rw [h₁, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [uu, vv, ite_true, Bool.false_eq_true, ite_false, tE, dE, neg_mul,
      Finset.sum_neg_distrib]
    ring
  have hfreq : ∀ i, (∑ r, (blockFam N q).freq (h r) - ∑ r, (blockFam N q).freq (h' r)) i =
      tE h' i i - tE h i i := by
    intro i
    rw [Pi.sub_apply, sum_freq, sum_freq]
    ring
  have hbound := PhaseMatrix.card_le_of_large_diagonals hq2 (fun i k => uu i (Φ k))
    (fun j k => vv j (Φ k)) hJ1 (by norm_num : (0 : ℝ) < 4 / 2 ^ 16)
    (by
      simp only [hdot]
      refine hoff.trans ?_
      rw [hcardm, ← hm]
      have : 36 * (m : ℝ) ≤ 36 * (b ^ 2 * ((L : ℝ) + 1)) * m := by nlinarith
      calc obsEnergy (sE h' - sE h) + 36 * (m : ℝ) ≤
            960 * b ^ 2 * ((L : ℝ) + 1) * m + 36 * (b ^ 2 * ((L : ℝ) + 1)) * m :=
            add_le_add (hen.trans hθle) this
        _ = J * m := by rw [hJ]; ring)
    (largeFreq (∑ r, (blockFam N q).freq (h r) - ∑ r, (blockFam N q).freq (h' r))) hlarge.le
    (fun i hi => by
      have := le_norm_of_mem_largeFreq hi
      rw [hfreq] at this
      simp only [hdot]
      exact this)
  rw [hcardm] at hbound
  have hfin : (N : ℝ) ≤ 5 * (117760 / (4 / 2 ^ 16) ^ 2 * J * (((2 * L : ℕ) : ℝ) * Real.log q + 1)) :=
    hNm.trans (mul_le_mul_of_nonneg_left hbound (by norm_num))
  refine hfin.trans (le_of_eq ?_)
  rw [hJ, phaseK, ← hb]
  push_cast
  ring

/-! ### Native algorithms -/

theorem finZ_simpleRead {N : ℕ} (G : _root_.SimpleGraph (Fin N)) (S : Finset (Fin N)) :
    WeightedGlobalMinCut.Lower.finZ (simpleRead G S) = cutZ N (1 * N * N + 1) G S := rfl

/-- The average of a native algorithm is the average of its phase simulation. -/
theorem highAvg_eq_phaseAvg {N : ℕ} (hN : 272 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : CutQAlg N 1 Bool W) (T : ℕ) (S : Finset (Fin (2 * (N / 8)))) :
    highAvg (hardInput hN) A T S =
      phaseAvg (A.simValueToZq WeightedGlobalMinCut.Lower.finZ T) (2 * T) S := by
  rw [highAvg, phaseAvg]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  exact (qProb_simValueToZq WeightedGlobalMinCut.Lower.finZ A T
    (simpleRead (hardGraph N h S)) true).symm

/-- An algorithm without queries accepts all inputs with the same probability, so it certifies
nothing. -/
theorem not_certifies_zero {N : ℕ} (hN : 272 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : CutQAlg N 1 Bool W) {a : ℝ} (ha : 0 < a) :
    ¬ CertifiesHighWith a (hardInput hN) A 0 := by
  rintro ⟨hnull, hodd⟩
  have hk : 0 < 2 * (N / 8) := by omega
  have h₁ := hodd {⟨0, hk⟩} (by simp)
  have h₂ : highAvg (hardInput hN) A 0 {⟨0, hk⟩} = highAvg (hardInput hN) A 0 ∅ := rfl
  rw [h₂] at h₁
  linarith

/-- The modulus of the native answer alphabet. -/
theorem native_modulus_le {N : ℕ} (hN : 272 ≤ N) : 1 * N * N + 1 ≤ (2 * N) ^ 2 := by
  nlinarith

/-- From the phase bound to the square cost. -/
theorem squareCost_of_phase {N q T c : ℕ} (hN : 272 ≤ N) (hq : 1 ≤ q) (hqN : q ≤ (2 * N) ^ 2)
    (hT : 1 ≤ T) (hc : 1 ≤ c) (hc2 : c ≤ 2)
    (h : (N : ℝ) ≤ phaseK * (((c * T : ℕ) : ℝ) + 1) * (2 * ((c * T : ℕ) : ℝ) * Real.log q + 1)) :
    squareCost (40 * phaseK) N T := by
  have hK := phaseK_pos
  have hTR : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hNR : (272 : ℝ) ≤ N := by exact_mod_cast hN
  set lam := Real.log (2 * (N : ℝ)) with hlam
  have hlam1 : 1 ≤ lam := one_le_log_two_mul (by omega)
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hlogq : Real.log q ≤ 2 * lam := by
    have : (q : ℝ) ≤ (2 * (N : ℝ)) ^ 2 := by exact_mod_cast hqN
    calc Real.log q ≤ Real.log ((2 * (N : ℝ)) ^ 2) := Real.log_le_log hqpos this
      _ = 2 * lam := by rw [Real.log_pow, hlam]; norm_num
  have hlogq0 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hcT : ((c * T : ℕ) : ℝ) ≤ 2 * T := by
    have : c * T ≤ 2 * T := Nat.mul_le_mul_right _ hc2
    exact_mod_cast this
  have hcT0 : (0 : ℝ) ≤ ((c * T : ℕ) : ℝ) := Nat.cast_nonneg _
  have h₁ : ((c * T : ℕ) : ℝ) + 1 ≤ 3 * T := by linarith
  have h₂ : 2 * ((c * T : ℕ) : ℝ) * Real.log q + 1 ≤ 9 * T * lam := by
    have h₃ : 2 * ((c * T : ℕ) : ℝ) * Real.log q ≤ 2 * (2 * T) * (2 * lam) := by gcongr
    nlinarith
  unfold squareCost
  calc (N : ℝ) ≤ phaseK * (((c * T : ℕ) : ℝ) + 1) *
        (2 * ((c * T : ℕ) : ℝ) * Real.log q + 1) := h
    _ ≤ phaseK * (3 * T) * (9 * T * lam) := by gcongr
    _ = 27 * phaseK * (T : ℝ) ^ 2 * lam := by ring
    _ ≤ 40 * phaseK * (T : ℝ) ^ 2 * lam := by
        have : 0 ≤ phaseK * (T : ℝ) ^ 2 * lam := by positivity
        nlinarith

/-- **The fixed-budget bound at any fixed completeness** `a > 0`, with a constant that does not
depend on `a`. -/
theorem certifiesHigh_lower_of : ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ (hN : 272 ≤ N) (T : ℕ) (W : Type) [Fintype W] [DecidableEq W] (A : CutQAlg N 1 Bool W),
      CertifiesHighWith a (hardInput hN) A T → squareCost C N T := by
  refine ⟨40 * phaseK, by have := phaseK_pos; positivity, fun a ha => ?_⟩
  obtain ⟨N₀, -, hbound⟩ := phase_bound ha
  refine ⟨N₀, fun N hN₀ hN T W _ _ A hA => ?_⟩
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · exact absurd hA (not_certifies_zero hN A ha)
  · obtain ⟨hnull, hodd⟩ := hA
    have hmod := native_modulus_le hN
    refine squareCost_of_phase (q := 1 * N * N + 1) (c := 2) hN (by omega) hmod hT (by norm_num)
      le_rfl ?_
    refine hbound N hN₀ (1 * N * N + 1) ?_ hmod (2 * T) _
      (A.simValueToZq WeightedGlobalMinCut.Lower.finZ T) ?_ ?_
    · nlinarith
    · rw [← highAvg_eq_phaseAvg hN]
      exact hnull
    · intro S hS
      rw [← highAvg_eq_phaseAvg hN]
      exact hodd S hS

/-- **The fixed-budget bound for one-sided certification.** There are universal `C > 0` and `N₀`
such that for every `N ≥ N₀`, every native Boolean algorithm with any finite workspace that makes
`T` full cut queries and certifies the high value on the regular hard family (accepting the regular
inputs with probability at least `1/2`, and accepting with probability zero at every odd set of
switches, both averaged over the blocks) has `N ≤ C T² log(2N)`. -/
theorem certifiesHigh_lower : ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ N ≥ N₀, ∀ (hN : 272 ≤ N) (T : ℕ)
    (W : Type) [Fintype W] [DecidableEq W] (A : CutQAlg N 1 Bool W),
      CertifiesHigh (hardInput hN) A T → squareCost C N T := by
  obtain ⟨C, hC, h⟩ := certifiesHigh_lower_of
  obtain ⟨N₀, hN₀⟩ := h (1 / 2) (by norm_num)
  exact ⟨C, N₀, hC, fun N hN hN' T W _ _ A hA => hN₀ N hN hN' T W A hA⟩

/-! ### The additive answer register -/

/-- The modulus of the manuscript: the smallest power of two greater than `max(N², 2)`. -/
def addModulus (N : ℕ) : ℕ := 2 ^ (Nat.log 2 (max (N ^ 2) 2) + 1)

instance (N : ℕ) : NeZero (addModulus N) := ⟨by unfold addModulus; positivity⟩

theorem lt_addModulus (N : ℕ) : max (N ^ 2) 2 < addModulus N :=
  Nat.lt_pow_succ_log_self (by norm_num) _

theorem addModulus_le {N : ℕ} (hN : 2 ≤ N) : addModulus N ≤ (2 * N) ^ 2 := by
  have hmax : max (N ^ 2) 2 = N ^ 2 := max_eq_left (by nlinarith)
  have h := Nat.pow_log_le_self 2 (x := N ^ 2) (by positivity)
  unfold addModulus
  rw [hmax, pow_succ]
  nlinarith

/-- The average acceptance probability with the additive answer register modulo `addModulus N`. -/
def highAvgAdd {N m : ℕ} {Noise W : Type} [Fintype Noise] [Fintype W] [DecidableEq W]
    (F : Noise → Finset (Fin m) → ConnectedInput N)
    (A : QAlg (Finset (Fin N)) (ZMod (addModulus N)) Bool W) (T : ℕ) (S : Finset (Fin m)) : ℝ :=
  (∑ h : Noise, qProb A.readout (addState A (cutZ N (addModulus N) (F h S).val) T) true) /
    (Fintype.card Noise : ℝ)

/-- **The fixed-budget bound for the additive answer register**: one query adds the exact cut value
to a register modulo the smallest power of two above `max(N², 2)`. -/
theorem certifiesHigh_lower_add : ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ N ≥ N₀, ∀ (hN : 272 ≤ N) (T : ℕ)
    (W : Type) [Fintype W] [DecidableEq W]
    (A : QAlg (Finset (Fin N)) (ZMod (addModulus N)) Bool W),
      (1 / 2 : ℝ) ≤ highAvgAdd (hardInput hN) A T ∅ →
      (∀ S : Finset (Fin (2 * (N / 8))), Odd S.card → highAvgAdd (hardInput hN) A T S = 0) →
      squareCost C N T := by
  obtain ⟨N₀, -, hbound⟩ := phase_bound (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨40 * phaseK, N₀, by have := phaseK_pos; positivity,
    fun N hN₀ hN T W _ _ A hnull hodd => ?_⟩
  have havg : ∀ S, highAvgAdd (hardInput hN) A T S = phaseAvg (A.addToZq T) T S := by
    intro S
    rw [highAvgAdd, phaseAvg]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    exact (qProb_addToZq A T _ true).symm
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · exfalso
    have hk : 0 < 2 * (N / 8) := by omega
    have h₁ := hodd {⟨0, hk⟩} (by simp)
    have h₂ : highAvgAdd (hardInput hN) A 0 {⟨0, hk⟩} = highAvgAdd (hardInput hN) A 0 ∅ := rfl
    rw [h₂] at h₁
    linarith
  · have hmod := addModulus_le (by omega : 2 ≤ N)
    have hlt := lt_addModulus N
    have hq3 : 3 ≤ addModulus N := by
      have := le_max_right (N ^ 2) 2
      omega
    refine squareCost_of_phase (q := addModulus N) (c := 1) hN (by omega) hmod hT le_rfl
      (by norm_num) ?_
    rw [one_mul]
    refine hbound N hN₀ (addModulus N) hq3 hmod T _ (A.addToZq T) ?_ ?_
    · rw [← havg]
      exact hnull
    · intro S hS
      rw [← havg]
      exact hodd S hS

end

end CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower.ZeroError
