import CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower.CopyTypical
import CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower.BatchDecision

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The batched tradeoff

The main theorem of the second milestone. Put `λ = log 2n`, `k = ⌈17280 λ⌉` and `L = 1 + ⌊M / k⌋`.
Each nuisance weight is a sum of `k` independent uniform values on `{0, …, L - 1}`, so it is a legal
weight in `[0, M]`. The typical-history argument of `CopyTypical.lean` bounds the squared diagonal
diameter of the `2T` elementary phase queries, and `batch_phase_decision_lower` gives

  `⌊n / 4⌋ / 25 ≤ 2 R K`, where `K = C₀ J (4 T) log q` and
  `J = 1 + (k² + 1152 (λ + 14 T + 11)) / (k L²)`   (`tradeoff_core`).

If `T < λ²` this forces `n = O(λ⁶)`, impossible for large `n`, because `R ≤ T`. If `T ≥ λ²` then
`J = O(1 + T λ / M²)`. This is `weightedGlobalMinCut_batched_lower : BatchedTarget`.
-/

open scoped Matrix
open CutQueryComplexity QuantumQueryComplexity

namespace CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower

noncomputable section
open scoped Classical

/-- **The batched tradeoff** (Theorem 2 of [QGMC]): every native algorithm that decides the deficit
promise at capacity `13 M` in `R` batches of positive widths at most `B`, with `T` queries in total,
pays `n ≤ C R T λ (1 + T λ / M²)`, for all `c₀ λ ≤ M ≤ n`. -/
def BatchedTarget : Prop :=
  ∃ (C c₀ : ℝ) (n₀ : ℕ), 0 < C ∧ 0 < c₀ ∧
    ∀ (n M : ℕ), n₀ ≤ n → c₀ * logSize n ≤ M → M ≤ n →
    ∀ (B R T : ℕ) (wd : ℕ → ℕ), (∀ r < R, 1 ≤ wd r ∧ wd r ≤ B) →
      ∑ r ∈ Finset.range R, wd r = T →
    ∀ (Work : Type) [Fintype Work] [DecidableEq Work]
      (A : BatchAlg (Finset (Fin n)) (CutAnswer n (13 * M)) Bool Work B),
      (∀ (G : CapacityGraph (Fin n) (13 * M)) (b : Bool),
        DeficitPromise G b → (2 / 3 : ℝ) ≤ A.prob (capacityRead G) wd R b) →
      Paid C n M R T

theorem one_le_logSize {n : ℕ} (hn : 8 ≤ n) : 1 ≤ logSize n := by
  have hnR : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : Real.log 4 ≤ logSize n := Real.log_le_log (by norm_num) (by linarith)
  have h₂ : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have := Real.log_two_gt_d9
  linarith

theorem log_Qm_le {n M : ℕ} (hn : 8 ≤ n) (hMn : M ≤ n) :
    Real.log (Qm n M : ℕ) ≤ 4 * logSize n := by
  have hnR : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hMR : (M : ℝ) ≤ n := by exact_mod_cast hMn
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hQ : ((Qm n M : ℕ) : ℝ) ≤ (2 * (n : ℝ)) ^ 4 := by
    simp only [Qm]
    push_cast
    have h₁ : (M : ℝ) * n * n ≤ n * n * n := by
      have hnn : 0 ≤ (n : ℝ) * n := by positivity
      nlinarith
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    have h4 : 8 * (n : ℝ) ^ 3 ≤ (n : ℝ) * (n : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right hnR (by positivity)
    nlinarith
  have hQpos : (0 : ℝ) < ((Qm n M : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  calc Real.log ((Qm n M : ℕ) : ℝ) ≤ Real.log ((2 * (n : ℝ)) ^ 4) := Real.log_le_log hQpos hQ
    _ = 4 * logSize n := by
        rw [Real.log_pow, logSize]
        norm_num

/-- The logarithmic estimates for the threshold. -/
theorem thrH_le {n M : ℕ} (hn : 8 ≤ n) (hMn : M ≤ n) (L' s : ℕ) :
    thrH n M L' s ≤
      1152 * ((s : ℝ) * logSize n + 6 * (L' : ℝ) * s + 8 * (L' : ℝ) * logSize n + 11) := by
  have hnR : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : (1 : ℝ) ≤ ((n / 4 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n / 4 by omega)
  have hmle : ((n / 4 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n 4
  have h₁ : Real.log (2 * ((n / 4 : ℕ) : ℝ)) ≤ logSize n :=
    Real.log_le_log (by positivity) (by linarith)
  have h₂ : Real.log 8 ≤ 3 := by
    have e : (8 : ℝ) = 2 ^ 3 := by norm_num
    rw [e, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast
    linarith
  have h₃ := log_Qm_le hn hMn
  have h₄ : Real.log 40000 ≤ 11 := by
    have he : Real.exp 11 = Real.exp 1 ^ 11 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    have hpow : (2.7 : ℝ) ^ 11 ≤ Real.exp 1 ^ 11 := pow_le_pow_left₀ (by norm_num) h27 11
    rw [Real.log_le_iff_le_exp (by norm_num), he]
    calc (40000 : ℝ) ≤ 2.7 ^ 11 := by norm_num
      _ ≤ _ := hpow
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hL : (0 : ℝ) ≤ L' := Nat.cast_nonneg L'
  have t₁ : (s : ℝ) * Real.log (2 * ((n / 4 : ℕ) : ℝ)) ≤ (s : ℝ) * logSize n :=
    mul_le_mul_of_nonneg_left h₁ hs
  have t₂ : 2 * (L' : ℝ) * ((s : ℝ) * Real.log 8 + Real.log (Qm n M : ℕ)) ≤
      2 * (L' : ℝ) * ((s : ℝ) * 3 + 4 * logSize n) :=
    mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₂ hs) h₃) (by positivity)
  simp only [thrH]
  nlinarith

/-- The union bound over the single-pair family. -/
theorem card_exp_le {n M k : ℕ} (hn : 8 ≤ n) (hMn : M ≤ n) (hk : 17280 * logSize n ≤ k) :
    (Fintype.card (Pairs (n / 4)) : ℝ) * ((Qm n M : ℕ) : ℝ) * Real.exp (-(k : ℝ) / 1152) ≤
      1 / 20000 := by
  have hnR : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hMR : (M : ℝ) ≤ n := by exact_mod_cast hMn
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hcard : (Fintype.card (Pairs (n / 4)) : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h₁ : Fintype.card (Pairs (n / 4)) ≤ (n / 4) * (n / 4) := by
      refine (Fintype.card_subtype_le _).trans ?_
      simp
    have h₂ : ((n / 4 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n 4
    have h₃ : (Fintype.card (Pairs (n / 4)) : ℝ) ≤ ((n / 4 : ℕ) : ℝ) * ((n / 4 : ℕ) : ℝ) := by
      exact_mod_cast h₁
    have h₄ : (0 : ℝ) ≤ ((n / 4 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hQ : ((Qm n M : ℕ) : ℝ) ≤ 14 * (n : ℝ) ^ 3 := by
    simp only [Qm]
    push_cast
    have h₁ : (M : ℝ) * n * n ≤ n * n * n := by
      have hnn : 0 ≤ (n : ℝ) * n := by positivity
      nlinarith
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have hexp : Real.exp (-(k : ℝ) / 1152) ≤ ((2 * (n : ℝ)) ^ 15)⁻¹ := by
    have hlog : -(k : ℝ) / 1152 ≤ -(15 * logSize n) := by linarith
    calc Real.exp (-(k : ℝ) / 1152) ≤ Real.exp (-(15 * logSize n)) := Real.exp_le_exp.mpr hlog
      _ = ((2 * (n : ℝ)) ^ 15)⁻¹ := by
          rw [Real.exp_neg, mul_comm, logSize]
          congr 1
          rw [Real.exp_mul, Real.exp_log (by positivity)]
          norm_cast
  have hQ0 : (0 : ℝ) ≤ ((Qm n M : ℕ) : ℝ) := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ (Fintype.card (Pairs (n / 4)) : ℝ) := Nat.cast_nonneg _
  have hprod : (Fintype.card (Pairs (n / 4)) : ℝ) * ((Qm n M : ℕ) : ℝ) ≤ 14 * (n : ℝ) ^ 5 := by
    calc (Fintype.card (Pairs (n / 4)) : ℝ) * ((Qm n M : ℕ) : ℝ)
        ≤ (n : ℝ) ^ 2 * (14 * (n : ℝ) ^ 3) := mul_le_mul hcard hQ hQ0 (by positivity)
      _ = 14 * (n : ℝ) ^ 5 := by ring
  have hpos : (0 : ℝ) < (2 * (n : ℝ)) ^ 15 := by positivity
  calc (Fintype.card (Pairs (n / 4)) : ℝ) * ((Qm n M : ℕ) : ℝ) * Real.exp (-(k : ℝ) / 1152)
      ≤ 14 * (n : ℝ) ^ 5 * ((2 * (n : ℝ)) ^ 15)⁻¹ :=
        mul_le_mul hprod hexp (Real.exp_pos _).le (by positivity)
    _ ≤ 1 / 20000 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hpos]
        have h₁ : (1 : ℝ) ≤ (n : ℝ) ^ 5 := one_le_pow₀ (by linarith)
        have h₂ : (8 : ℝ) ^ 10 ≤ (n : ℝ) ^ 10 := pow_le_pow_left₀ (by norm_num) hnR 10
        have e : (2 * (n : ℝ)) ^ 15 = 32768 * ((n : ℝ) ^ 10 * (n : ℝ) ^ 5) := by ring
        rw [e]
        have h₃ : (8 : ℝ) ^ 10 * (n : ℝ) ^ 5 ≤ (n : ℝ) ^ 10 * (n : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right h₂ (by positivity)
        norm_num at h₃ ⊢
        nlinarith

/-- **The core inequality.** For `k ≥ 17280 λ` and `k ≤ M`, with `L = 1 + ⌊M / k⌋`. -/
theorem tradeoff_core {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hC : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (p q : ℕ) [NeZero q], 2 ≤ q →
      ∀ (u v : ι → Fin p → ZMod q) (J : ℝ), 1 ≤ J →
      (∀ S : Finset ι, ∑ i ∈ S, ∑ j ∈ S,
        (if i ≠ j then ‖1 - (ZMod.stdAddChar (u i ⬝ᵥ v j) : ℂ)‖ ^ 2 else 0) ≤ J * S.card) →
      ∑ i, ‖1 - (ZMod.stdAddChar (u i ⬝ᵥ v i) : ℂ)‖ ^ 2 ≤ C₀ * J * p * Real.log q)
    {n M k : ℕ} (hn : 8 ≤ n) (hMn : M ≤ n) (hk : 17280 * logSize n ≤ k) (hkM : k ≤ M)
    {B R : ℕ} {wd : ℕ → ℕ} (hw : ∀ r < R, wd r ≤ B) {Work : Type} [Fintype Work] [DecidableEq Work]
    (A : BatchAlg (Finset (Fin n)) (CutAnswer n (13 * M)) Bool Work B)
    (hA : ∀ (G : CapacityGraph (Fin n) (13 * M)) (b : Bool),
      DeficitPromise G b → (2 / 3 : ℝ) ≤ A.prob (capacityRead G) wd R b) :
    ((n / 4 : ℕ) : ℝ) / 25 ≤ ((2 * R : ℕ) : ℝ) * (C₀ * jH k (1 + M / k) (2 * cumW wd R) (logSize n) *
      ((2 * cumW wd R + 2 * cumW wd R : ℕ) : ℝ) * Real.log (Qm n M : ℕ)) := by
  set lam := logSize n with hlam
  have hlam1 : 1 ≤ lam := one_le_logSize hn
  have hkR : (17280 : ℝ) ≤ k := by nlinarith
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hM1 : 1 ≤ M := le_trans hk1 hkM
  set L : ℕ := 1 + M / k with hLdef
  have hL2 : 2 ≤ L := by
    have : 1 ≤ M / k := (Nat.one_le_div_iff (by omega)).mpr hkM
    omega
  have hLM : k * (L - 1) ≤ M := by
    have : L - 1 = M / k := by omega
    rw [this]
    exact Nat.mul_div_le M k
  have hqM : L ≤ Qm n M := by
    have h₁ : M / k ≤ M := Nat.div_le_self _ _
    have h₂ : M ≤ 13 * M * n * n := by
      have : 1 ≤ 13 * n * n := by nlinarith
      nlinarith
    simp only [Qm]
    omega
  have hq2 : 2 ≤ Qm n M := le_trans hL2 hqM
  set T := cumW wd R with hT
  set g : CTorus n M k → ℂ := uAmpT L with hg
  have hg1 : ∑ U, Complex.normSq (g U) = 1 := by
    have h := sum_prodAmp_sq (κ := Pairs (n / 4) × Fin k) (uAmp L)
      (sum_uAmp_sq (q := Qm n M) (by omega) hqM)
    rw [← h]
    refine Finset.sum_congr rfl fun U _ => ?_
    simp only [hg, uAmpT, Complex.normSq_ofReal]
    ring
  have hbad := mass_not_goodH (n := n) (M := M) (k := k) (by omega) hL2 hqM (2 * T)
    (card_exp_le hn hMn hk)
  have hlogq : 0 ≤ Real.log (Qm n M : ℕ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Qm n M))
  have hJ0 : 0 ≤ jH k L (2 * T) lam := by
    simp only [jH]
    positivity
  have hK0 : 0 ≤ C₀ * jH k L (2 * T) lam * ((2 * T + 2 * T : ℕ) : ℝ) * Real.log (Qm n M : ℕ) := by
    positivity
  have hmain := batch_phase_decision_lower (copyModel n M k) g hg1 (goodH n M k L (2 * T)) hbad
    A wd R hw
    (fun U hgU c => by
      have hval : ∀ x, (U x).val < L := by
        intro x
        by_contra hx
        apply hgU
        simp only [hg, uAmpT, prodAmp]
        rw [Finset.prod_eq_zero (Finset.mem_univ x) (by simp [uAmp, hx])]
        simp
      obtain ⟨u, hu⟩ := sumCopies_legal hLM U hval
      refine ⟨capacityRead (hardGraph hM1 u c), fun l => ?_,
        hA _ _ (hardGraph_deficitPromise hM1 u c)⟩
      rw [inPhase_copy, hu]
      exact inPhase_eq_phaseOf hM1 u c l)
    hK0 (fun η z hz z' hz' =>
      copy_diameter hC hq2 hk1 (by omega) (by linarith) (by linarith)
        (fun s _ => thrH_le hn hMn (2 * T) s) η hz hz')
  rw [Fintype.card_fin] at hmain
  exact hmain

/-- `K (log 2n)⁶ < n` for all large `n`. -/
theorem exists_log_six_lt (K : ℝ) : ∃ N₁ : ℕ, ∀ N ≥ N₁, K * Real.log (2 * (N : ℝ)) ^ 6 < N := by
  have hlo := Real.isLittleO_pow_log_id_atTop (n := 6)
  have hc : (0 : ℝ) < 1 / (2 * (|K| + 1)) := by positivity
  have hev := hlo.def hc
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max ⌈a⌉₊ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNa : a ≤ N := (Nat.le_ceil a).trans (by exact_mod_cast le_trans (le_max_left _ _) hN)
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have h2 := ha (2 * (N : ℝ)) (by linarith)
  simp only [id, Real.norm_eq_abs] at h2
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ))] at h2
  have hpow : Real.log (2 * (N : ℝ)) ^ 6 ≤ (N : ℝ) / (|K| + 1) := by
    calc Real.log (2 * (N : ℝ)) ^ 6 ≤ |Real.log (2 * (N : ℝ)) ^ 6| := le_abs_self _
      _ ≤ 1 / (2 * (|K| + 1)) * (2 * (N : ℝ)) := h2
      _ = (N : ℝ) / (|K| + 1) := by
          field_simp
  have hp0 : 0 ≤ Real.log (2 * (N : ℝ)) ^ 6 := by positivity
  have hKabs : K * Real.log (2 * (N : ℝ)) ^ 6 ≤ |K| * Real.log (2 * (N : ℝ)) ^ 6 :=
    mul_le_mul_of_nonneg_right (le_abs_self K) hp0
  have hK0 : 0 ≤ |K| := abs_nonneg K
  have hfrac : |K| * ((N : ℝ) / (|K| + 1)) < N := by
    have h1 : 0 < |K| + 1 := by linarith
    rw [mul_div_assoc', div_lt_iff₀ h1]
    nlinarith
  calc K * Real.log (2 * (N : ℝ)) ^ 6 ≤ |K| * Real.log (2 * (N : ℝ)) ^ 6 := hKabs
    _ ≤ |K| * ((N : ℝ) / (|K| + 1)) := mul_le_mul_of_nonneg_left hpow hK0
    _ < N := hfrac

/-- The size of `J` in the two regimes of `T`. -/
theorem jH_bounds {k L T M : ℕ} {lam : ℝ} (hlam1 : 1 ≤ lam) (hk : 17280 * lam ≤ k)
    (hk' : (k : ℝ) ≤ 17281 * lam) (hL1 : 1 ≤ L) (hM : 1 ≤ M) (hkL : M ≤ k * L) :
    ((T : ℝ) < lam ^ 2 → jH k L (2 * T) lam ≤ 17290 * lam) ∧
    (lam ^ 2 ≤ T → jH k L (2 * T) lam ≤
      298662913 * 17281 * (1 + (T : ℝ) * lam / (M : ℝ) ^ 2)) := by
  have hkpos : (0 : ℝ) < k := by nlinarith
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hA : (0 : ℝ) < (k : ℝ) * (L : ℝ) ^ 2 := by positivity
  have hcast : (((2 * T : ℕ) : ℝ)) = 2 * (T : ℝ) := by push_cast; ring
  constructor
  · intro hT
    -- `J ≤ 1 + Num / k`
    have hAk : (k : ℝ) ≤ (k : ℝ) * (L : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ hLR
      nlinarith
    set Num : ℝ := (k : ℝ) ^ 2 + 1152 * (lam + 7 * ((2 * T : ℕ) : ℝ) + 11) with hNum
    have hNum0 : 0 ≤ Num := by
      rw [hNum, hcast]
      positivity
    have h₁ : Num / ((k : ℝ) * (L : ℝ) ^ 2) ≤ Num / k :=
      div_le_div_of_nonneg_left hNum0 hkpos hAk
    have h₂ : Num / k ≤ (k : ℝ) + 3 * lam := by
      rw [div_le_iff₀ hkpos, hNum, hcast]
      have t₁ : 1152 * lam ≤ lam * k := by nlinarith
      have t₂ : 16128 * (T : ℝ) ≤ lam * k := by
        have : 16128 * (T : ℝ) ≤ 16128 * lam ^ 2 := by linarith
        nlinarith
      have t₃ : 1152 * 11 ≤ lam * k := by nlinarith
      nlinarith
    have hjH : jH k L (2 * T) lam = 1 + Num / ((k : ℝ) * (L : ℝ) ^ 2) := rfl
    rw [hjH]
    linarith
  · intro hT
    have hlamT : lam ≤ T := by nlinarith
    have hk2 : (k : ℝ) ^ 2 ≤ 17281 ^ 2 * (T : ℝ) := by
      have h₁ : (k : ℝ) ^ 2 ≤ (17281 * lam) ^ 2 := pow_le_pow_left₀ hkpos.le hk' 2
      calc (k : ℝ) ^ 2 ≤ (17281 * lam) ^ 2 := h₁
        _ = 17281 ^ 2 * lam ^ 2 := by ring
        _ ≤ 17281 ^ 2 * (T : ℝ) := by linarith
    have hNum : (k : ℝ) ^ 2 + 1152 * (lam + 7 * ((2 * T : ℕ) : ℝ) + 11) ≤
        298662913 * (T : ℝ) := by
      rw [hcast]
      have h11 : (11 : ℝ) ≤ 11 * T := by nlinarith
      norm_num at hk2 ⊢
      nlinarith
    have hM2 : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
    -- `1 / (k L²) ≤ k / M²`
    have hkLR : (M : ℝ) ≤ (k : ℝ) * L := by exact_mod_cast hkL
    have hsq : (M : ℝ) ^ 2 ≤ ((k : ℝ) * L) ^ 2 := pow_le_pow_left₀ (by linarith) hkLR 2
    have hinv : ((k : ℝ) * (L : ℝ) ^ 2)⁻¹ ≤ (k : ℝ) / (M : ℝ) ^ 2 := by
      rw [inv_le_comm₀ hA (by positivity), inv_div, div_le_iff₀ hkpos]
      nlinarith
    have hjH : jH k L (2 * T) lam =
        1 + ((k : ℝ) ^ 2 + 1152 * (lam + 7 * ((2 * T : ℕ) : ℝ) + 11)) *
          ((k : ℝ) * (L : ℝ) ^ 2)⁻¹ := by
      simp only [jH, div_eq_mul_inv]
    rw [hjH]
    have hX : ((k : ℝ) ^ 2 + 1152 * (lam + 7 * ((2 * T : ℕ) : ℝ) + 11)) *
        ((k : ℝ) * (L : ℝ) ^ 2)⁻¹ ≤ 298662913 * (T : ℝ) * ((k : ℝ) / (M : ℝ) ^ 2) :=
      mul_le_mul hNum hinv (by positivity) (by positivity)
    have hY : 298662913 * (T : ℝ) * ((k : ℝ) / (M : ℝ) ^ 2) ≤
        298662913 * (T : ℝ) * ((17281 * lam) / (M : ℝ) ^ 2) := by
      gcongr
    have hZ : 298662913 * (T : ℝ) * ((17281 * lam) / (M : ℝ) ^ 2) =
        298662913 * 17281 * ((T : ℝ) * lam / (M : ℝ) ^ 2) := by ring
    have hratio : 0 ≤ (T : ℝ) * lam / (M : ℝ) ^ 2 := by positivity
    nlinarith

/-- **The batched tradeoff for the deficit decision problem.** -/
theorem weightedGlobalMinCut_batched_lower : BatchedTarget := by
  obtain ⟨C₀, hC₀, hdiag⟩ := diagonal_phase_le
  obtain ⟨N₁, hN₁⟩ := exists_log_six_lt (6400 * 17290 * C₀)
  refine ⟨6400 * C₀ * (298662913 * 17281), 17281, max N₁ 8, by positivity, by norm_num, ?_⟩
  intro n M hn hMlow hMn B R T wd hwd hsum Work _ _ A hA
  have hn8 : 8 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N₁ ≤ n := le_trans (le_max_left _ _) hn
  set lam := logSize n with hlam
  have hlam1 : 1 ≤ lam := one_le_logSize hn8
  -- the parameters
  set k : ℕ := ⌈17280 * lam⌉₊ with hkdef
  have hk : 17280 * lam ≤ k := Nat.le_ceil _
  have hk' : (k : ℝ) ≤ 17281 * lam := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 17280 * lam by positivity)
    linarith
  have hkM : k ≤ M := by
    have : (k : ℝ) ≤ M := hk'.trans hMlow
    exact_mod_cast this
  have hkpos : 1 ≤ k := by
    have : (1 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hM1 : 1 ≤ M := le_trans hkpos hkM
  set L : ℕ := 1 + M / k with hL
  have hkL : M ≤ k * L := by
    have h := Nat.lt_mul_div_succ M (show 0 < k by omega)
    have e : k * (M / k + 1) = k * L := by rw [hL]; ring
    omega
  have hT : cumW wd R = T := hsum
  have hcore := tradeoff_core hC₀.le hdiag hn8 hMn hk hkM (fun r hr => (hwd r hr).2) A hA
  rw [hT] at hcore
  obtain ⟨hsmall, hlarge⟩ := jH_bounds (T := T) hlam1 hk hk' (Nat.le_add_right 1 (M / k) : 1 ≤ L) hM1 hkL
  have hlogq := log_Qm_le hn8 hMn
  have hlogq0 : 0 ≤ Real.log (Qm n M : ℕ) :=
    Real.log_nonneg (by exact_mod_cast (by simp [Qm] : 1 ≤ Qm n M))
  have hJ0 : 0 ≤ jH k L (2 * T) lam := by
    simp only [jH]
    positivity
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hC₀' := hC₀.le
  -- the common bound
  have hbound : (n : ℝ) ≤ 6400 * C₀ * R * T * lam * jH k L (2 * T) lam := by
    have hdiv : (n : ℝ) ≤ 8 * ((n / 4 : ℕ) : ℝ) := by
      have : n ≤ 8 * (n / 4) := by omega
      exact_mod_cast this
    have hK : ((2 * R : ℕ) : ℝ) * (C₀ * jH k L (2 * T) lam * ((2 * T + 2 * T : ℕ) : ℝ) *
        Real.log (Qm n M : ℕ)) ≤ ((2 * R : ℕ) : ℝ) * (C₀ * jH k L (2 * T) lam *
          ((2 * T + 2 * T : ℕ) : ℝ) * (4 * lam)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left hlogq (by positivity)
    have he : ((2 * R : ℕ) : ℝ) * (C₀ * jH k L (2 * T) lam *
        ((2 * T + 2 * T : ℕ) : ℝ) * (4 * lam)) =
        32 * (C₀ * R * T * lam * jH k L (2 * T) lam) := by
      push_cast
      ring
    have h₁ : ((n / 4 : ℕ) : ℝ) / 25 ≤ 32 * (C₀ * R * T * lam * jH k L (2 * T) lam) := by
      rw [← he]
      exact hcore.trans hK
    linarith
  have hprod0 : 0 ≤ 6400 * C₀ * R * T * lam := by positivity
  by_cases hTl : (T : ℝ) < lam ^ 2
  · -- few queries: impossible for large `n`
    exfalso
    have hRT : R ≤ T := by
      have : ∑ _r ∈ Finset.range R, 1 ≤ ∑ r ∈ Finset.range R, wd r :=
        Finset.sum_le_sum fun r hr => (hwd r (Finset.mem_range.mp hr)).1
      simpa [hsum] using this
    have hRR : (R : ℝ) ≤ T := by exact_mod_cast hRT
    have hJ := hsmall hTl
    have hlam0 : 0 ≤ lam := by linarith
    have hl2 : 0 ≤ lam ^ 2 := by positivity
    have hRT2 : (R : ℝ) * T ≤ lam ^ 2 * lam ^ 2 :=
      mul_le_mul (hRR.trans hTl.le) hTl.le hT0 hl2
    have h₁ : (n : ℝ) ≤ 6400 * C₀ * R * T * lam * (17290 * lam) :=
      hbound.trans (mul_le_mul_of_nonneg_left hJ hprod0)
    have h₂ : 6400 * C₀ * R * T * lam * (17290 * lam) =
        (6400 * 17290 * C₀) * lam ^ 2 * ((R : ℝ) * T) := by ring
    have h₃ : (6400 * 17290 * C₀) * lam ^ 2 * ((R : ℝ) * T) ≤
        (6400 * 17290 * C₀) * lam ^ 2 * (lam ^ 2 * lam ^ 2) :=
      mul_le_mul_of_nonneg_left hRT2 (by positivity)
    have h₄ : (6400 * 17290 * C₀) * lam ^ 2 * (lam ^ 2 * lam ^ 2) =
        (6400 * 17290 * C₀) * lam ^ 6 := by ring
    have h₅ := hN₁ n hnN
    rw [show Real.log (2 * (n : ℝ)) = lam from rfl] at h₅
    linarith
  · push Not at hTl
    have hJ := hlarge hTl
    unfold Paid
    calc (n : ℝ) ≤ 6400 * C₀ * R * T * lam * jH k L (2 * T) lam := hbound
      _ ≤ 6400 * C₀ * R * T * lam * (298662913 * 17281 * (1 + (T : ℝ) * lam / (M : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hJ hprod0
      _ = _ := by ring

end

end CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower
