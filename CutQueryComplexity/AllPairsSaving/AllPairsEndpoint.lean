import CutQueryComplexity.AllPairsSaving.Program

/-! # A Gomory–Hu tree in `O_σ(n^{3/2} / log^{1/5} n)` randomized cut queries

[LS] Theorem 1 (*A logarithmic saving for exact all-pairs minimum cut*), milestone M5 of
`docs/RANDOMIZED_GOMORY_HU_PLAN.md`, step 7. Write `n = |V|`, `L = log 2n`, `ℓ = L^{1/5}`,
`w = n^{1/4}`, so `n^{3/2} = w⁶` and the target bound is `w⁶/ℓ`.

* `allCap_le`: the deterministic program makes at most `2^35 n^{3/2} / L^{1/5}` queries. The terms:
  `15n + 4n`; the decoder, `2^14 (N^{5/4} + β / log 2N)` with `N = 3n` (`decoder_budget_le`), where
  `M = 654 n t` and `t ≤ 5 w²/ℓ + 12` since `k ≤ n/ℓ² + 3` (`apT_le`); the group calls,
  `(groupCap − 1)(Q + 1)` with `groupCap − 1 ≤ 100 ℓ⁴` since `z + 1 ≥ k/4 ≥ n/(4ℓ²)`
  (`groupCap_le`) and `Q ≤ 2^25 n^{3/2} / L` (`pairBudget_le`). The saving is `ℓ⁴ / L = 1/ℓ`.
* `allPairsProgram σ` binds the M4 sparsifier (accuracy `1/(L² + 4)`) to `allPairsTree`; it fails
  only when the sparsifier does, with probability at most `(2n + 2)^{-σ} ≤ n^{-σ}`
  (`allPairsProgram_failure`).

`gomoryHu_saving` is the unfolded statement of `AllPairsSavingTarget`, with `C = 2^60`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CutQueryComplexity.AllPairsSaving

open Finset WeightedGraph AllPairsAudit AllPairs InterblockDecode Probability GHReduction
open scoped Classical
noncomputable section

/-! ## Real-number facts -/

/-- `ℓ = L^{1/5}`: `ℓ ≥ 1`, `ℓ⁵ = L`, `L^{2/5} = ℓ²`. -/
theorem fifth_facts {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ pairLog n ^ (1 / 5 : ℝ) ∧ (pairLog n ^ (1 / 5 : ℝ)) ^ 5 = pairLog n ∧
      pairLog n ^ (2 / 5 : ℝ) = (pairLog n ^ (1 / 5 : ℝ)) ^ 2 := by
  have hL1 := one_le_pairLog hn
  have hL0 : 0 ≤ pairLog n := by linarith
  refine ⟨Real.one_le_rpow hL1 (by norm_num), ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]; norm_num

/-- `n/L^{2/5} ≤ k ≤ n/L^{2/5} + 3`. -/
theorem apK_bounds {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) / pairLog n ^ (2 / 5 : ℝ) ≤ apK n ∧
      (apK n : ℝ) ≤ (n : ℝ) / pairLog n ^ (2 / 5 : ℝ) + 3 := by
  have hL0 : 0 ≤ pairLog n := by linarith [one_le_pairLog hn]
  set x := (n : ℝ) / pairLog n ^ (2 / 5 : ℝ) with hx
  have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hL0 _)
  have h1 : x ≤ ⌈x⌉₊ := Nat.le_ceil x
  have h2 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
  unfold apK
  rw [← hx]
  constructor
  · calc x ≤ ⌈x⌉₊ := h1
      _ ≤ ((max 2 ⌈x⌉₊ : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
  · have h3 : (max 2 ⌈x⌉₊ : ℕ) ≤ ⌈x⌉₊ + 2 := max_le (by omega) (by omega)
    have h4 : ((max 2 ⌈x⌉₊ : ℕ) : ℝ) ≤ ⌈x⌉₊ + 2 := by exact_mod_cast h3
    linarith

/-- `t ≤ 5 w²/ℓ + 12`. -/
theorem apT_le {n : ℕ} (hn : 2 ≤ n) :
    (apT n : ℝ) ≤ 5 * ((n : ℝ) ^ (1 / 2 : ℝ) / pairLog n ^ (1 / 5 : ℝ)) + 12 := by
  obtain ⟨hl1, -, hl2⟩ := fifth_facts hn
  set ℓ := pairLog n ^ (1 / 5 : ℝ) with hℓ
  have hℓ0 : 0 < ℓ := by linarith
  obtain ⟨-, hk⟩ := apK_bounds hn
  rw [hl2] at hk
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set r := (n : ℝ) ^ (1 / 2 : ℝ) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg hn0 _
  have hr2 : r ^ 2 = n := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
  set s := Nat.sqrt (apTheta n) with hs
  have hs2 : ((s : ℝ)) ^ 2 ≤ apTheta n := by exact_mod_cast Nat.sqrt_le' (apTheta n)
  have hθ : (apTheta n : ℝ) = 18 * ((apK n : ℝ) + 3) := by simp [apTheta]
  set R := 5 * (r / ℓ) + 11 with hR
  have hR0 : 0 ≤ R := by positivity
  have hrℓ : (r / ℓ) ^ 2 = (n : ℝ) / ℓ ^ 2 := by rw [div_pow, hr2]
  have hR2 : (s : ℝ) ^ 2 ≤ R ^ 2 := by
    have hq : 0 ≤ r / ℓ := by positivity
    have : R ^ 2 = 25 * (r / ℓ) ^ 2 + 110 * (r / ℓ) + 121 := by rw [hR]; ring
    rw [this, hrℓ]
    have hx0 : 0 ≤ (n : ℝ) / ℓ ^ 2 := by positivity
    nlinarith
  have hsR : (s : ℝ) ≤ R := by
    by_contra h
    push Not at h
    have := mul_self_lt_mul_self hR0 h
    nlinarith
  have ht : (apT n : ℝ) = 1 + s := by simp [apT, hs]
  rw [ht]
  linarith

/-- `groupCap − 1 ≤ 100 ℓ⁴`. -/
theorem groupCap_le {n : ℕ} (hn : 2 ≤ n) :
    ((groupCap n (apZ n) - 1 : ℕ) : ℝ) ≤ 100 * (pairLog n ^ (1 / 5 : ℝ)) ^ 4 := by
  obtain ⟨hl1, -, hl2⟩ := fifth_facts hn
  set ℓ := pairLog n ^ (1 / 5 : ℝ) with hℓ
  have hℓ0 : 0 < ℓ := by linarith
  obtain ⟨hk, -⟩ := apK_bounds hn
  rw [hl2] at hk
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  -- z + 1 ≥ n / (4 ℓ²)
  have hz4 : apK n + 1 ≤ 4 * (apZ n + 1) := by unfold apZ; omega
  have hzR : (n : ℝ) / ℓ ^ 2 ≤ 4 * ((apZ n : ℝ) + 1) := by
    have : ((apK n + 1 : ℕ) : ℝ) ≤ ((4 * (apZ n + 1) : ℕ) : ℝ) := by exact_mod_cast hz4
    push_cast at this
    linarith
  set Z := (apZ n : ℝ) + 1 with hZ
  have hZ0 : 0 < Z := by positivity
  have hq1 : (n : ℝ) / Z ≤ 4 * ℓ ^ 2 := by
    rw [div_le_iff₀ hZ0]
    have := mul_le_mul_of_nonneg_left hzR (show 0 ≤ ℓ ^ 2 by positivity)
    rw [mul_div_cancel₀ _ (by positivity)] at this
    linarith
  have hq0 : 0 ≤ (n : ℝ) / Z := by positivity
  have hA : ((6 * n ^ 2 / (apZ n + 1) ^ 2 : ℕ) : ℝ) ≤ 96 * ℓ ^ 4 := by
    calc ((6 * n ^ 2 / (apZ n + 1) ^ 2 : ℕ) : ℝ)
        ≤ ((6 * n ^ 2 : ℕ) : ℝ) / (((apZ n + 1) ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
      _ = 6 * ((n : ℝ) / Z) ^ 2 := by rw [hZ, div_pow]; push_cast; ring
      _ ≤ 6 * (4 * ℓ ^ 2) ^ 2 := by gcongr
      _ = 96 * ℓ ^ 4 := by ring
  have hB : ((n / (apZ n + 1) : ℕ) : ℝ) ≤ 4 * ℓ ^ 2 := by
    calc ((n / (apZ n + 1) : ℕ) : ℝ) ≤ (n : ℝ) / ((apZ n + 1 : ℕ) : ℝ) := Nat.cast_div_le
      _ = (n : ℝ) / Z := by push_cast; rfl
      _ ≤ 4 * ℓ ^ 2 := hq1
  have hsub : groupCap n (apZ n) - 1 = 6 * n ^ 2 / (apZ n + 1) ^ 2 + n / (apZ n + 1) := by
    unfold groupCap; exact Nat.add_sub_cancel _ _
  rw [hsub]
  push_cast
  have hℓ24 : ℓ ^ 2 ≤ ℓ ^ 4 := pow_le_pow_right₀ hl1 (by norm_num)
  linarith

/-! ## The deterministic budget -/

/-- **The deterministic budget**: `allCap V ≤ 2^35 n^{3/2} / L^{1/5}`. -/
theorem allCap_le (V : Type) [Fintype V] (hn : 2 ≤ Fintype.card V) :
    (allCap V : ℝ) ≤ 2 ^ 35 * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) /
      Real.log (2 * Fintype.card V) ^ (1 / 5 : ℝ) := by
  set n := Fintype.card V with hn_def
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hw1, hw4, hw6, hw5, hsqrt, hlogw⟩ := quarter_facts hn1
  set w := (n : ℝ) ^ (1 / 4 : ℝ) with hw
  obtain ⟨hl1, hl5, -⟩ := fifth_facts hn
  change _ ≤ 2 ^ 35 * (n : ℝ) ^ (3 / 2 : ℝ) / pairLog n ^ (1 / 5 : ℝ)
  set L := pairLog n with hL
  set ℓ := L ^ (1 / 5 : ℝ) with hℓ
  have hℓ0 : 0 < ℓ := by linarith
  have hL1 : 1 ≤ L := one_le_pairLog hn
  have hL0 : 0 < L := by linarith
  have hLw : L ≤ 5 * w := hlogw
  have hℓL : ℓ ≤ L := by
    rw [← hl5]
    calc ℓ = ℓ ^ 1 := (pow_one ℓ).symm
      _ ≤ ℓ ^ 5 := pow_le_pow_right₀ hl1 (by norm_num)
  set Y := w ^ 6 / ℓ with hY
  have hYℓ : Y * ℓ = w ^ 6 := by rw [hY]; field_simp
  have hY0 : 0 ≤ Y := by positivity
  have hw0 : 0 ≤ w := by linarith
  have hw56 : w ^ 5 ≤ w ^ 6 := pow_le_pow_right₀ hw1 (by norm_num)
  have hw45 : w ^ 4 ≤ w ^ 5 := pow_le_pow_right₀ hw1 (by norm_num)
  have hw16 : w ≤ w ^ 6 := by
    calc w = w ^ 1 := (pow_one w).symm
      _ ≤ w ^ 6 := pow_le_pow_right₀ hw1 (by norm_num)
  -- elementary comparisons with Y = n^{3/2}/ℓ
  have hw4Y : w ^ 4 ≤ 5 * Y := by
    have : w ^ 4 * ℓ ≤ 5 * Y * ℓ := by
      rw [mul_assoc, hYℓ]
      calc w ^ 4 * ℓ ≤ w ^ 4 * (5 * w) := by gcongr; linarith
        _ = 5 * w ^ 5 := by ring
        _ ≤ 5 * w ^ 6 := by linarith
    exact le_of_mul_le_mul_right this hℓ0
  have hw5Y : w ^ 5 ≤ 5 * Y := by
    have : w ^ 5 * ℓ ≤ 5 * Y * ℓ := by
      rw [mul_assoc, hYℓ]
      calc w ^ 5 * ℓ ≤ w ^ 5 * (5 * w) := by gcongr; linarith
        _ = 5 * w ^ 6 := by ring
    exact le_of_mul_le_mul_right this hℓ0
  have hℓ4Y : ℓ ^ 4 ≤ 5 * Y := by
    have : ℓ ^ 4 * ℓ ≤ 5 * Y * ℓ := by
      rw [mul_assoc, hYℓ, ← pow_succ, hl5]
      linarith
    exact le_of_mul_le_mul_right this hℓ0
  have hL6 : w ^ 6 / L ≤ Y := by
    rw [hY]
    exact div_le_div_of_nonneg_left (by positivity) hℓ0 hℓL
  -- the padded size
  set N := Fintype.card (Padded V) with hN_def
  have hNn : N = 3 * n := padded_card
  have hN2 : 2 ≤ N := by omega
  have hNR : (N : ℝ) = 3 * w ^ 4 := by rw [hNn]; push_cast; rw [hw4]
  obtain ⟨hu1, hu4, hu6, hu5, -, -⟩ := quarter_facts (show 1 ≤ N by omega)
  set u := (N : ℝ) ^ (1 / 4 : ℝ) with hu
  have hu0 : 0 ≤ u := by linarith
  have hu2w : u ≤ 2 * w := by
    by_contra h
    push Not at h
    have h1 : (2 * w) ^ 4 < u ^ 4 := pow_lt_pow_left₀ h (by positivity) (by norm_num)
    rw [hu4, hNR] at h1
    nlinarith
  have hu5w : u ^ 5 ≤ 32 * w ^ 5 := by
    have := pow_le_pow_left₀ hu0 hu2w 5
    linarith [show (2 * w) ^ 5 = 32 * w ^ 5 by ring]
  have hu6w : u ^ 6 ≤ 64 * w ^ 6 := by
    have := pow_le_pow_left₀ hu0 hu2w 6
    linarith [show (2 * w) ^ 6 = 64 * w ^ 6 by ring]
  have hlogN : L ≤ Real.log (2 * N) := by
    rw [hL, pairLog]
    apply Real.log_le_log (by positivity)
    have : (n : ℝ) ≤ N := by exact_mod_cast (show n ≤ N by omega)
    linarith
  have hlogN0 : 0 < Real.log (2 * N) := by linarith
  -- the pass size t and the small-family size M
  have ht := apT_le hn
  have hsq : (n : ℝ) ^ (1 / 2 : ℝ) = w ^ 2 := by rw [← Real.sqrt_eq_rpow, hsqrt]
  rw [hsq] at ht
  have htw : (apT n : ℝ) * w ^ 4 ≤ 5 * Y + 12 * w ^ 4 := by
    have h1 := mul_le_mul_of_nonneg_right ht (show 0 ≤ w ^ 4 by positivity)
    have h2 : (5 * (w ^ 2 / ℓ) + 12) * w ^ 4 = 5 * Y + 12 * w ^ 4 := by rw [hY]; ring
    linarith
  have hM : (apM V : ℝ) ≤ 43000 * Y := by
    have : (apM V : ℝ) = 654 * ((apT n : ℝ) * w ^ 4) := by
      simp only [apM, ← hN_def, ← hn_def]; push_cast; rw [hNR]; ring
    rw [this]
    linarith
  -- the decoder
  set β := apBeta V with hβ
  have hβ0 : 0 ≤ β := by
    rw [hβ, apBeta]
    have : 0 ≤ (N : ℝ) ^ (3 / 2 : ℝ) := by positivity
    have : 0 ≤ (apM V : ℝ) * Real.log (2 * N) := by positivity
    linarith
  have hdec := decoder_budget_le N hN2 β hβ0
  have hβN : β / Real.log (2 * N) ≤ 14 * 64 * Y + 14 * (43000 * Y) := by
    have hβ' : β = 14 * (u ^ 6 + apM V * Real.log (2 * N)) := by
      rw [hβ, apBeta, ← hN_def, hu6]
    rw [hβ', div_le_iff₀ hlogN0]
    have h1 : u ^ 6 ≤ 64 * Y * Real.log (2 * N) := by
      have : 64 * w ^ 6 ≤ 64 * Y * Real.log (2 * N) := by
        rw [← hYℓ]
        have := mul_le_mul_of_nonneg_left (hℓL.trans hlogN) (show 0 ≤ 64 * Y by positivity)
        linarith
      linarith
    have h2 := mul_le_mul_of_nonneg_right hM hlogN0.le
    linarith
  have hdecY : (decBudget (Padded V) β : ℝ) ≤ 2 ^ 34 * Y := by
    rw [decBudget_eq]
    rw [hu5] at hdec
    calc _ ≤ 2 ^ 14 * (u ^ 5 + β / Real.log (2 * N)) := hdec
      _ ≤ 2 ^ 14 * (32 * (5 * Y) + (14 * 64 * Y + 14 * (43000 * Y))) := by gcongr; linarith
      _ ≤ 2 ^ 34 * Y := by linarith
  -- the group calls
  have hgc := groupCap_le hn
  have hQ := pairBudget_le V hn
  rw [← hn_def, hw6] at hQ
  change (pairBudget V : ℝ) ≤ 2 ^ 25 * w ^ 6 / L at hQ
  have hcalls : (((groupCap n (apZ n) - 1) * (pairBudget V + 1) : ℕ) : ℝ) ≤ 2 ^ 32 * Y := by
    push_cast
    have hQ1 : (pairBudget V : ℝ) + 1 ≤ 2 ^ 25 * w ^ 6 / L + 1 := by linarith
    have hg0 : (0 : ℝ) ≤ ((groupCap n (apZ n) - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hprod : (100 * ℓ ^ 4) * (2 ^ 25 * w ^ 6 / L + 1) ≤ 100 * 2 ^ 25 * Y + 500 * Y := by
      have hL5 : ℓ ^ 4 * (w ^ 6 / L) = Y := by
        rw [← hl5, hY]; field_simp
      have : (100 * ℓ ^ 4) * (2 ^ 25 * w ^ 6 / L + 1) =
          100 * 2 ^ 25 * (ℓ ^ 4 * (w ^ 6 / L)) + 100 * ℓ ^ 4 := by ring
      rw [this, hL5]
      linarith
    calc ((groupCap n (apZ n) - 1 : ℕ) : ℝ) * ((pairBudget V : ℝ) + 1)
        ≤ (100 * ℓ ^ 4) * (2 ^ 25 * w ^ 6 / L + 1) :=
          mul_le_mul hgc hQ1 (by positivity) (by positivity)
      _ ≤ 2 ^ 32 * Y := by linarith
  -- total
  have hcast : (allCap V : ℝ) = 5 * (N : ℝ) + (decBudget (Padded V) β : ℝ) + 4 * (n : ℝ) +
      (((groupCap n (apZ n) - 1) * (pairBudget V + 1) : ℕ) : ℝ) := by
    rw [allCap_eq]; push_cast; ring
  rw [hcast, hw6, mul_div_assoc]
  change _ ≤ 2 ^ 35 * (w ^ 6 / ℓ)
  rw [← hY, hNR]
  have hn4 : (n : ℝ) = w ^ 4 := hw4.symm
  rw [hn4]
  linarith

/-! ## The randomized program -/

/-- The public budget: the sparsifier, then the deterministic program. Irreducible; its value is
`allBudget_eq`. -/
@[irreducible] def allBudget (V : Type) [Fintype V] (σ : ℝ) : ℕ :=
  pairSparsifierBudget V σ + allCap V

theorem allBudget_eq (V : Type) [Fintype V] (σ : ℝ) :
    allBudget V σ = pairSparsifierBudget V σ + allCap V := by
  unfold allBudget; rfl

/-- **The randomized all-pairs program**: one sparsifier at accuracy `1/(L² + 4)`, then
`allPairsTree` on the returned graph. -/
def allPairsProgram {V : Type} [Fintype V] [DecidableEq V] (σ : ℝ) :
    RTree (Finset V) ℝ (Option (CutTree V)) (allBudget V σ) :=
  ((pairSparsifier V σ).bind fun answer => match answer with
    | none => RTree.pure (PMF.pure none)
    | some H => RTree.ofDeterministic (allPairsTree H)).cast (allBudget_eq V σ).symm

/-- **Failure** is at most the sparsifier's failure probability `(2n + 2)^{-σ}`. -/
theorem allPairsProgram_failure {V : Type} [Fintype V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) {σ : ℝ} (hσ : 0 ≤ σ) (G : WeightedGraph V) (hG : Unweighted G) :
    mass ((allPairsProgram σ).eval G.cut) (fun o => ¬∃ T, o = some T ∧ IsGomoryHuTree G T) ≤
      ENNReal.ofReal (baseB V ^ (-σ)) := by
  rw [allPairsProgram, RTree.eval_cast, RTree.eval_bind]
  refine (mass_bind_le_add ((pairSparsifier V σ).eval G.cut) _
    (fun o => ¬∃ H, o = some H ∧ IsCutSparsifier (pairEps (Fintype.card V)) G H)
    (fun o => ¬∃ T, o = some T ∧ IsGomoryHuTree G T)
    (δ := ENNReal.ofReal (baseB V ^ (-σ))) (ε := 0)
    (pairSparsifier_failure G (by omega) hσ) ?_).trans (by simp)
  intro answer hg
  obtain ⟨H, rfl, hH⟩ := not_not.mp hg
  obtain ⟨T, hT, hGH⟩ := allPairsTree_correct hn H hG hH.2
  simp only [RTree.eval_ofDeterministic, hT, mass_pure]
  simp [hGH]

/-- The total budget is `O((σ + 1) n^{3/2} / log^{1/5} 2n)`. -/
theorem allBudget_le (V : Type) [Fintype V] (hn : 2 ≤ Fintype.card V) {σ : ℝ} (hσ : 0 ≤ σ) :
    (allBudget V σ : ℝ) ≤ 2 ^ 60 * (σ + 1) * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) /
      Real.log (2 * Fintype.card V) ^ (1 / 5 : ℝ) := by
  have h1 := pairSparsifierBudget_le V hn hσ
  have h2 := allCap_le V hn
  obtain ⟨hl1, hl5, -⟩ := fifth_facts hn
  have hL1 := one_le_pairLog hn
  set L := Real.log (2 * Fintype.card V) with hL
  change 1 ≤ L at hL1
  change 1 ≤ L ^ (1 / 5 : ℝ) at hl1
  change (L ^ (1 / 5 : ℝ)) ^ 5 = L at hl5
  set ℓ := L ^ (1 / 5 : ℝ) with hℓ
  have hℓL : ℓ ≤ L := by
    rw [← hl5]
    calc ℓ = ℓ ^ 1 := (pow_one ℓ).symm
      _ ≤ ℓ ^ 5 := pow_le_pow_right₀ hl1 (by norm_num)
  set X := (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) with hX
  have hX0 : 0 ≤ X := by positivity
  have hℓ0 : 0 < ℓ := by linarith
  have hXL : X / L ≤ X / ℓ := div_le_div_of_nonneg_left hX0 hℓ0 hℓL
  have hY0 : 0 ≤ X / ℓ := by positivity
  rw [allBudget_eq, Nat.cast_add]
  rw [mul_div_assoc] at h1 h2 ⊢
  have h1' : (pairSparsifierBudget V σ : ℝ) ≤ 2 ^ 54 * (σ + 1) * (X / ℓ) := by
    calc _ ≤ 2 ^ 54 * (σ + 1) * (X / L) := h1
      _ ≤ 2 ^ 54 * (σ + 1) * (X / ℓ) := by gcongr
  have hσ1 : (1 : ℝ) ≤ σ + 1 := by linarith
  nlinarith

/-! ## The endpoint -/

/-- **[LS] Theorem 1, all pairs, the plan's target.** -/
def AllPairsSavingTarget : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ σ : ℝ, 0 ≤ σ →
    ∃ q : ℕ, (q : ℝ) ≤ C * (σ + 1) * (n : ℝ) ^ (3 / 2 : ℝ) /
        Real.log (2 * n) ^ (1 / 5 : ℝ) ∧
      ∃ R : RTree (Finset (Fin n)) ℝ (Option (GHReduction.CutTree (Fin n))) q,
        (∀ (oracle : Finset (Fin n) → ℝ) (out : Option (GHReduction.CutTree (Fin n)) × ℕ),
          out ∈ (RTree.run oracle R).support → out.2 ≤ q) ∧
        ∀ G : WeightedGraph (Fin n), AllPairsAudit.Unweighted G →
          Probability.mass (R.eval G.cut)
              (fun o => ¬∃ T, o = some T ∧ GHReduction.IsGomoryHuTree G T) ≤
            ENNReal.ofReal ((n : ℝ) ^ (-σ))

/-- **[LS] Theorem 1**: an exact Gomory–Hu tree of every simple graph in
`O_σ(n^{3/2} / log^{1/5} n)` randomized cut queries, with failure probability at most `n^{-σ}`. -/
theorem gomoryHu_saving :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ σ : ℝ, 0 ≤ σ →
      ∃ q : ℕ, (q : ℝ) ≤ C * (σ + 1) * (n : ℝ) ^ (3 / 2 : ℝ) /
          Real.log (2 * n) ^ (1 / 5 : ℝ) ∧
        ∃ R : RTree (Finset (Fin n)) ℝ (Option (GHReduction.CutTree (Fin n))) q,
          (∀ (oracle : Finset (Fin n) → ℝ) (out : Option (GHReduction.CutTree (Fin n)) × ℕ),
            out ∈ (RTree.run oracle R).support → out.2 ≤ q) ∧
          ∀ G : WeightedGraph (Fin n), AllPairsAudit.Unweighted G →
            Probability.mass (R.eval G.cut)
                (fun o => ¬∃ T, o = some T ∧ GHReduction.IsGomoryHuTree G T) ≤
              ENNReal.ofReal ((n : ℝ) ^ (-σ)) := by
  refine ⟨2 ^ 60, by positivity, fun n hn σ hσ => ⟨allBudget (Fin n) σ, ?_,
    allPairsProgram σ, fun oracle _ ho => RTree.cost_le _ _ ho, fun G hG => ?_⟩⟩
  · have h := allBudget_le (Fin n) (by rw [Fintype.card_fin]; exact hn) hσ
    rwa [Fintype.card_fin] at h
  · have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
    refine (allPairsProgram_failure (by rw [hcard]; exact hn) hσ G hG).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    simp only [baseB, hcard]
    exact Real.rpow_le_rpow_of_nonpos hnR (by linarith) (by linarith)

theorem allPairsSavingTarget : AllPairsSavingTarget := gomoryHu_saving

end

end CutQueryComplexity.AllPairsSaving
