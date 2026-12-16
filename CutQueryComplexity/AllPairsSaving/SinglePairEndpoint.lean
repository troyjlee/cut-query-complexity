import CutQueryComplexity.AllPairsSaving.SinglePair
import CutQueryComplexity.AllPairs.Budget
import CutQueryComplexity.MinCut.WeightedEndpoint

/-! # One prescribed pair in `O_σ(n^{3/2} / log n)` randomized cut queries

[LS] Theorem 1, one pair (*A logarithmic saving for exact all-pairs minimum cut*), milestone M4 of
`docs/RANDOMIZED_GOMORY_HU_PLAN.md`, step 6. Write `n = |V|`, `L = log 2n`.

* `pairBudget_le`: the deterministic program `pairTree` makes at most `2^25 n^{3/2} / L` queries:
  `3n` for the validated statistics, and `decBudget ≤ 2^14 (n^{5/4} + β/L)` for the decoder
  (`decoder_budget_le`), with
  `M ≤ 72 n^{3/2}/L + 4 t₀ n + 1` and `L ≤ 5 n^{1/4}`.
* `pairTree_spec`: the deterministic statement, for every vertex type and every `H` with
  `(1 − ε) c_G ≤ c_H ≤ (1 + ε) c_G` (no support condition; `pairTree_correct_of_sparsifier` is the
  form for a cut sparsifier). M5 calls `pairTree` with one sparsifier for many pairs, so it uses no
  randomness of its own.
* `pairSparsifier V σ` is `sparsify` at accuracy `ε = 1/(L² + 4)` with confidence `σ`, as in
  `AllPairs.initialSparsifier`. Its cap is at most `(L² + 4)²/4` times the accuracy-`1/2` cap plus
  one (`capQ_scale_le`), so `O((σ + 1) n L⁶) = O((σ + 1) n^{3/2} / L)` (`pairSparsifierBudget_le`).
* `singlePairProgram σ s t` binds the sparsifier to `pairTree`; it fails only when the sparsifier
  does, with probability at most `(2n + 2)^{-σ} ≤ n^{-σ}` (`singlePairProgram_failure`).

`singlePair_saving` is the unfolded statement of `SinglePairSavingTarget`, with `C = 2^60`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CutQueryComplexity.AllPairsSaving

open Finset WeightedGraph AllPairsAudit InterblockDecode Probability
open scoped Classical
noncomputable section

/-! ## Real-number facts -/

/-- Powers of `n^{1/4}` and `log 2n ≤ 5 n^{1/4}`. -/
theorem quarter_facts {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ (n : ℝ) ^ (1 / 4 : ℝ) ∧ ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = n ∧
      (n : ℝ) ^ (3 / 2 : ℝ) = ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 6 ∧
      (n : ℝ) ^ (5 / 4 : ℝ) = ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 5 ∧
      Real.sqrt n = ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 ∧
      Real.log (2 * n) ≤ 5 * (n : ℝ) ^ (1 / 4 : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by linarith
  set w := (n : ℝ) ^ (1 / 4 : ℝ) with hw
  have hw1 : 1 ≤ w := Real.one_le_rpow hn1 (by norm_num)
  have hpow : ∀ k : ℕ, w ^ k = (n : ℝ) ^ ((k : ℝ) / 4) := by
    intro k
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hn0]
    congr 1
    ring
  have h4 : w ^ 4 = n := by rw [hpow]; norm_num
  refine ⟨hw1, h4, ?_, ?_, ?_, ?_⟩
  · rw [hpow]; norm_num
  · rw [hpow]; norm_num
  · rw [hpow, Real.sqrt_eq_rpow]; norm_num
  · have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hlogn : Real.log n ≤ (n : ℝ) ^ (1 / 4 : ℝ) / (1 / 4) :=
      Real.log_le_rpow_div hn0 (by norm_num)
    rw [Real.log_mul (by norm_num) (by linarith)]
    rw [← hw] at hlogn
    linarith

/-- `log 2n ≤ 15 n^{1/14}` and `(n^{1/14})^7 = √n`. -/
theorem fourteenth_facts {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) ^ (1 / 14 : ℝ)) ^ 7 = Real.sqrt n ∧
      Real.log (2 * n) ≤ 15 * (n : ℝ) ^ (1 / 14 : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hv1 : 1 ≤ (n : ℝ) ^ (1 / 14 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hn0, Real.sqrt_eq_rpow]
    norm_num
  · have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hlogn : Real.log n ≤ (n : ℝ) ^ (1 / 14 : ℝ) / (1 / 14) :=
      Real.log_le_rpow_div hn0 (by norm_num)
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith

theorem one_le_pairLog {n : ℕ} (hn : 2 ≤ n) : 1 ≤ pairLog n := by
  unfold pairLog
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 4) (show 4 ≤ 2 * (n : ℝ) by linarith)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  linarith [Real.log_two_gt_d9]

/-! ## The deterministic budget -/

theorem decBudget_eq (V : Type) [Fintype V] (b : ℝ) :
    decBudget V b = (rounds (Fintype.card V) b * 2 ^ bitCount (Fintype.card V)) * 3 +
      (Fintype.card V + Fintype.card V) * 3 := by
  simp [decBudget, TestIdx, Coloring, Fintype.card_prod, Fintype.card_sum]

/-- **The deterministic budget**: `pairBudget V ≤ 2^25 n^{3/2} / log 2n`. -/
theorem pairBudget_le (V : Type) [Fintype V] (hn : 2 ≤ Fintype.card V) :
    (pairBudget V : ℝ) ≤
      2 ^ 25 * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) / Real.log (2 * Fintype.card V) := by
  set n := Fintype.card V with hn_def
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hw1, hw4, hw6, hw5, hsqrt, hlogw⟩ := quarter_facts hn1
  set w := (n : ℝ) ^ (1 / 4 : ℝ) with hw
  set L := pairLog n with hL
  have hL1 : 1 ≤ L := one_le_pairLog hn
  have hL0 : 0 < L := by linarith
  have hLw : L ≤ 5 * w := hlogw
  set X := w ^ 6 / L with hX
  have hXL : X * L = w ^ 6 := by rw [hX]; field_simp
  have hX0 : 0 ≤ X := by positivity
  -- elementary comparisons with X = n^{3/2}/L
  have hw4X : w ^ 4 ≤ 5 * X := by
    have : w ^ 4 * L ≤ 5 * w ^ 6 := by
      have h1 : w ^ 4 * L ≤ w ^ 4 * (5 * w) := by gcongr
      have h2 : w ^ 5 ≤ w ^ 6 := pow_le_pow_right₀ hw1 (by norm_num)
      nlinarith
    rw [hX, ← mul_div_assoc, le_div_iff₀ hL0]
    exact this
  have hw5X : w ^ 5 ≤ 5 * X := by
    have : w ^ 5 * L ≤ 5 * w ^ 6 := by
      have h1 : w ^ 5 * L ≤ w ^ 5 * (5 * w) := by gcongr
      nlinarith
    rw [hX, ← mul_div_assoc, le_div_iff₀ hL0]
    exact this
  have hw4' : (1 : ℝ) ≤ w ^ 4 := one_le_pow₀ hw1
  have h1X : 1 ≤ 5 * X := by linarith
  -- the parameters
  set ε := pairEps n with hε
  set t₀ := pairT n with ht₀
  have hεL : ε * L ^ 2 ≤ 1 := by
    rw [hε, pairEps, ← hL]
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith
  have hε0 : 0 < ε := pairEps_pos n
  have hsqrtL : 0 ≤ Real.sqrt n / L := by positivity
  have ht₀lo : w ^ 2 ≤ (t₀ : ℝ) * L := by
    have h : Real.sqrt n / L ≤ t₀ := Nat.le_ceil _
    rw [hsqrt, div_le_iff₀ hL0] at h
    exact h
  have ht₀hi : (t₀ : ℝ) ≤ w ^ 2 / L + 1 := by
    have h : (t₀ : ℝ) ≤ Real.sqrt n / L + 1 := (Nat.ceil_lt_add_one hsqrtL).le
    rw [hsqrt] at h
    exact h
  have ht₀pos : (0 : ℝ) < t₀ := by exact_mod_cast one_le_pairT hn1
  have hnw : (n : ℝ) = w ^ 4 := hw4.symm
  -- the remaining-edge bound M ≤ 101 X
  have hfirst : 72 * ε * (n : ℝ) ^ 2 / t₀ ≤ 72 * X := by
    rw [div_le_iff₀ ht₀pos, hnw]
    have key : (72 * ε * (w ^ 4) ^ 2) * L ^ 2 ≤ (72 * X * t₀) * L ^ 2 := by
      calc (72 * ε * (w ^ 4) ^ 2) * L ^ 2 = 72 * w ^ 8 * (ε * L ^ 2) := by ring
        _ ≤ 72 * w ^ 8 * 1 := by gcongr
        _ = 72 * w ^ 6 * w ^ 2 := by ring
        _ ≤ 72 * w ^ 6 * (t₀ * L) := by gcongr
        _ = 72 * (X * L) * (t₀ * L) := by rw [hXL]
        _ = (72 * X * t₀) * L ^ 2 := by ring
    exact le_of_mul_le_mul_right key (by positivity)
  have hsecond : 4 * (t₀ : ℝ) * n ≤ 4 * X + 4 * w ^ 4 := by
    rw [hnw]
    have : (w ^ 2 / L + 1) * w ^ 4 = X + w ^ 4 := by rw [hX]; ring
    nlinarith [mul_le_mul_of_nonneg_right ht₀hi (by positivity : (0 : ℝ) ≤ w ^ 4)]
  have hM : (pairM n : ℝ) ≤ 101 * X := by
    have harg : 0 ≤ 72 * ε * (n : ℝ) ^ 2 / t₀ + 4 * t₀ * n := by positivity
    have h := (Nat.ceil_lt_add_one harg).le
    change (pairM n : ℝ) ≤ _ at h
    linarith
  -- the decoder
  set β := pairBeta n with hβ
  have hβ0 : 0 ≤ β := by
    rw [hβ, pairBeta]
    have : 0 ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by positivity
    have : 0 ≤ (pairM n : ℝ) * pairLog n := mul_nonneg (Nat.cast_nonneg _) hL0.le
    linarith
  have hdec := decoder_budget_le n hn β hβ0
  have hβL : β / Real.log (2 * n) ≤ 1428 * X := by
    have hβ' : β = 14 * (X * L + pairM n * L) := by
      rw [hβ, pairBeta, hw6, ← hXL]
    change β / L ≤ _
    rw [hβ', div_le_iff₀ hL0]
    nlinarith
  have hcast : (pairBudget V : ℝ) = 3 * n +
      (((rounds n β * 2 ^ bitCount n) * 3 + (n + n) * 3 : ℕ) : ℝ) := by
    rw [pairBudget_eq, decBudget_eq]
    push_cast
    ring
  rw [hcast, hw6]
  change _ ≤ 2 ^ 25 * w ^ 6 / L
  rw [mul_div_assoc, ← hX]
  rw [hw5] at hdec
  nlinarith

/-- **The deterministic statement** on any vertex type, for M5: given any `H` with
`(1 − ε) c_G ≤ c_H ≤ (1 + ε) c_G`, `ε = 1/(L² + 4)` (no support condition), `pairTree` returns a
minimum `s`–`t` shore of the simple graph `G`. -/
theorem pairTree_spec :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V], 2 ≤ Fintype.card V →
      (pairBudget V : ℝ) ≤
          C * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) / Real.log (2 * Fintype.card V) ∧
        ∀ (H : WeightedGraph V) (s t : V), s ≠ t → ∀ G : WeightedGraph V, Unweighted G →
          (∀ S : Finset V,
            (1 - 1 / (Real.log (2 * Fintype.card V) ^ 2 + 4)) * G.cut S ≤ H.cut S ∧
              H.cut S ≤ (1 + 1 / (Real.log (2 * Fintype.card V) ^ 2 + 4)) * G.cut S) →
            ∃ S, (pairTree H s t).eval G.cut = some S ∧ IsSTMinCut G s t S :=
  ⟨2 ^ 25, by positivity, fun V _ _ hn => ⟨pairBudget_le V hn,
    fun H _ _ hst _ hG hH => pairTree_correct hn H hst hG hH⟩⟩

/-- The same for a `(1 ± ε)` cut sparsifier, the form the randomized programs supply. -/
theorem pairTree_correct_of_sparsifier {V : Type} [Fintype V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) (H : WeightedGraph V) {s t : V} (hst : s ≠ t)
    {G : WeightedGraph V} (hG : Unweighted G)
    (hH : IsCutSparsifier (pairEps (Fintype.card V)) G H) :
    ∃ S, (pairTree H s t).eval G.cut = some S ∧ IsSTMinCut G s t S :=
  pairTree_correct hn H hst hG hH.2

/-! ## The sparsifier at accuracy `ε` -/

/-- Shrinking the accuracy from `1/2` to `ε` scales the sparsifier cap by at most `1/(4ε²)`, up
to one query. -/
theorem capQ_scale_le (V : Type) [Fintype V] (hn : 1 ≤ Fintype.card V) {s : ℝ} (hs : 0 ≤ s)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    (capQ V (paramρ V s) (paramc V s ε) : ℝ) ≤
      1 / (4 * ε ^ 2) * capQ V (paramρ V s) (paramc V s (1 / 2)) + 1 := by
  set c := paramc V s (1 / 2)
  set l := 1 / (4 * ε ^ 2) with hl
  have hl1 : 1 ≤ l := by
    rw [hl]
    apply one_le_one_div (by positivity)
    nlinarith
  have hc : paramc V s ε = l * c := by
    simp only [c, hl, paramc]
    field_simp
    ring
  have hc0 : 0 ≤ c := (AllPairs.paramc_half_budget_bounds V hn hs).1
  have hn0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hD : (0 : ℝ) ≤ residualDrawCost (searchDepth V) (searchDepth V) := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hout : outBound V (l * c) ≤ l * outBound V c := by
    unfold outBound
    have hid : l * (Fintype.card V + residualDrawCost (searchDepth V) (searchDepth V) *
        (4 * c * (Fintype.card V - 1 : ℕ) + Fintype.card V)) -
        (Fintype.card V + residualDrawCost (searchDepth V) (searchDepth V) *
          (4 * (l * c) * (Fintype.card V - 1 : ℕ) + Fintype.card V)) =
        (l - 1) * (Fintype.card V + residualDrawCost (searchDepth V) (searchDepth V) *
          Fintype.card V) := by ring
    have : 0 ≤ (l - 1) * ((Fintype.card V : ℝ) +
        residualDrawCost (searchDepth V) (searchDepth V) * Fintype.card V) := by
      apply mul_nonneg (by linarith)
      positivity
    linarith
  have hout0 : 0 ≤ outBound V (l * c) := by
    unfold outBound
    have hlc : 0 ≤ l * c := mul_nonneg (by linarith) hc0
    exact add_nonneg hn0 (mul_nonneg hD (add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hlc) hm) hn0))
  have hceil : (⌈outBound V (l * c)⌉₊ : ℝ) ≤ l * ⌈outBound V c⌉₊ + 1 := by
    have h1 := (Nat.ceil_lt_add_one hout0).le
    have h2 : outBound V c ≤ ⌈outBound V c⌉₊ := Nat.le_ceil _
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ l by linarith)
    linarith
  set Z : ℝ := (approxKruskalBudget V : ℝ) + Fintype.card V + ⌈estBound V (paramρ V s)⌉₊ with hZ
  have hrest : Z ≤ l * Z := by
    have hZ0 : (0 : ℝ) ≤ Z := by positivity
    have := mul_le_mul_of_nonneg_right hl1 hZ0
    linarith
  have hlhs : (capQ V (paramρ V s) (paramc V s ε) : ℝ) = Z + ⌈outBound V (l * c)⌉₊ := by
    rw [hZ, capQ, hc]
    push_cast
    ring
  have hrhs : (capQ V (paramρ V s) c : ℝ) = Z + ⌈outBound V c⌉₊ := by
    rw [hZ, capQ]
    push_cast
    ring
  rw [hlhs, hrhs, mul_add]
  linarith

/-- The sparsifier cap at accuracy `pairEps n`. -/
abbrev pairSparsifierBudget (V : Type) [Fintype V] (σ : ℝ) : ℕ :=
  capQ V (paramρ V σ) (paramc V σ (pairEps (Fintype.card V)))

/-- The sparsifier at accuracy `ε = 1/(L² + 4)` and confidence `σ`. -/
def pairSparsifier (V : Type) [Fintype V] (σ : ℝ) :
    RTree (Finset V) ℝ (Option (WeightedGraph V)) (pairSparsifierBudget V σ) :=
  sparsify (paramρ V σ) (paramc V σ (pairEps (Fintype.card V))) (paramR V σ)
    ⌈2 * paramc V σ (pairEps (Fintype.card V)) * (Fintype.card V : ℝ) ^ 2⌉₊
    (pairSparsifierBudget V σ)

theorem pairSparsifier_failure {V : Type} [Fintype V] [DecidableEq V] (G : WeightedGraph V)
    (hn : 1 ≤ Fintype.card V) {σ : ℝ} (hσ : 0 ≤ σ) :
    mass ((pairSparsifier V σ).eval G.cut)
      (fun o => ¬∃ H, o = some H ∧ IsCutSparsifier (pairEps (Fintype.card V)) G H) ≤
      ENNReal.ofReal (baseB V ^ (-σ)) := by
  obtain rfl := Subsingleton.elim (inferInstance : DecidableEq V) (Classical.decEq V)
  have h := sparsify_whp G hn (s := σ) (ε := pairEps (Fintype.card V)) hσ (pairEps_pos _)
    ((pairEps_le _).trans (by norm_num))
  refine (Probability.mass_mono _ ?_).trans h
  intro o hbad hgood
  obtain ⟨X, rfl, hX⟩ := hgood
  exact hbad ⟨X, rfl, hX.1⟩

/-- **The sparsifier budget**: `O((σ + 1) n^{3/2} / log 2n)`. -/
theorem pairSparsifierBudget_le (V : Type) [Fintype V] (hn : 2 ≤ Fintype.card V) {σ : ℝ}
    (hσ : 0 ≤ σ) :
    (pairSparsifierBudget V σ : ℝ) ≤
      2 ^ 54 * (σ + 1) * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) / Real.log (2 * Fintype.card V) := by
  set n := Fintype.card V with hn_def
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hw1, hw4, hw6, -, hsqrt, hlogw⟩ := quarter_facts hn1
  obtain ⟨hv7, hlogv⟩ := fourteenth_facts hn1
  set w := (n : ℝ) ^ (1 / 4 : ℝ) with hw
  set v := (n : ℝ) ^ (1 / 14 : ℝ) with hv
  set L := pairLog n with hL
  have hL1 : 1 ≤ L := one_le_pairLog hn
  have hL0 : 0 < L := by linarith
  set X := w ^ 6 / L with hX
  have hXL : X * L = w ^ 6 := by rw [hX]; field_simp
  have hX0 : 0 ≤ X := by positivity
  -- L⁷ ≤ 15⁷ √n
  have hL7 : L ^ 7 ≤ 15 ^ 7 * w ^ 2 := by
    have h := pow_le_pow_left₀ hL0.le (hlogv : L ≤ 15 * v) 7
    rw [mul_pow, hv7, hsqrt] at h
    exact h
  -- n L⁶ ≤ 15⁷ X
  have hnL6 : (n : ℝ) * L ^ 6 ≤ 15 ^ 7 * X := by
    rw [← hw4]
    have key : (w ^ 4 * L ^ 6) * L ≤ (15 ^ 7 * X) * L := by
      calc (w ^ 4 * L ^ 6) * L = w ^ 4 * L ^ 7 := by ring
        _ ≤ w ^ 4 * (15 ^ 7 * w ^ 2) := by gcongr
        _ = 15 ^ 7 * (X * L) := by rw [hXL]; ring
        _ = (15 ^ 7 * X) * L := by ring
    exact le_of_mul_le_mul_right key hL0
  -- the cap
  have hε0 : 0 < pairEps n := pairEps_pos n
  have hscale := capQ_scale_le V hn1 hσ hε0 ((pairEps_le n).trans (by norm_num))
  have hhalf := AllPairs.capQ_public_le V hn1 hσ
  have hb : (AllPairs.budgetLog n : ℝ) ≤ 6 * L := WeightedMinCut.Endpoint.budgetLog_realLog n hn
  have hb0 : (0 : ℝ) ≤ AllPairs.budgetLog n := Nat.cast_nonneg _
  have hl : 1 / (4 * pairEps n ^ 2) = (L ^ 2 + 4) ^ 2 / 4 := by
    rw [pairEps, ← hL]
    field_simp
  have hl' : (L ^ 2 + 4) ^ 2 / 4 ≤ 25 / 4 * L ^ 4 := by
    have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
    have h5 : (L ^ 2 + 4) ^ 2 ≤ (5 * L ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc (L ^ 2 + 4) ^ 2 / 4 ≤ (5 * L ^ 2) ^ 2 / 4 := by gcongr
      _ = 25 / 4 * L ^ 4 := by ring
  have hb2 : (AllPairs.budgetLog n : ℝ) ^ 2 ≤ 36 * L ^ 2 := by
    have := pow_le_pow_left₀ hb0 hb 2
    calc (AllPairs.budgetLog n : ℝ) ^ 2 ≤ (6 * L) ^ 2 := this
      _ = 36 * L ^ 2 := by ring
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hcap : (capQ V (paramρ V σ) (paramc V σ (1 / 2)) : ℝ) ≤
      40000 * (σ + 8) * n * (36 * L ^ 2) := by
    calc _ ≤ 40000 * (σ + 8) * n * (AllPairs.budgetLog n : ℝ) ^ 2 := hhalf
      _ ≤ _ := by gcongr
  have hcap0 : (0 : ℝ) ≤ capQ V (paramρ V σ) (paramc V σ (1 / 2)) := Nat.cast_nonneg _
  have hmain : (pairSparsifierBudget V σ : ℝ) ≤
      25 / 4 * L ^ 4 * (40000 * (σ + 8) * n * (36 * L ^ 2)) + 1 := by
    rw [hl] at hscale
    calc (pairSparsifierBudget V σ : ℝ) ≤ (L ^ 2 + 4) ^ 2 / 4 *
          capQ V (paramρ V σ) (paramc V σ (1 / 2)) + 1 := hscale
      _ ≤ 25 / 4 * L ^ 4 * (40000 * (σ + 8) * n * (36 * L ^ 2)) + 1 := by
          have := mul_le_mul hl' hcap hcap0 (by positivity)
          linarith
  have hw4' : (1 : ℝ) ≤ w ^ 4 := one_le_pow₀ hw1
  have hLw : L ≤ 5 * w := hlogw
  have h1X : 1 ≤ 5 * X := by
    have : w ^ 4 * L ≤ 5 * w ^ 6 := by
      have h1 : w ^ 4 * L ≤ w ^ 4 * (5 * w) := by gcongr
      have h2 : w ^ 5 ≤ w ^ 6 := pow_le_pow_right₀ hw1 (by norm_num)
      nlinarith
    have h : w ^ 4 ≤ 5 * X := by
      rw [hX, ← mul_div_assoc, le_div_iff₀ hL0]
      exact this
    linarith
  have hgoal : (pairSparsifierBudget V σ : ℝ) ≤ 2 ^ 54 * (σ + 1) * X := by
    have hexp : 25 / 4 * L ^ 4 * (40000 * (σ + 8) * n * (36 * L ^ 2)) =
        9000000 * (σ + 8) * (n * L ^ 6) := by ring
    rw [hexp] at hmain
    have hσ8 : 0 ≤ σ + 8 := by linarith
    have h1 : 9000000 * (σ + 8) * (n * L ^ 6) ≤ 9000000 * (σ + 8) * (15 ^ 7 * X) := by
      gcongr
    have hA : (σ + 8) * X ≤ 8 * ((σ + 1) * X) := by
      have := mul_le_mul_of_nonneg_right (show σ + 8 ≤ 8 * (σ + 1) by linarith) hX0
      linarith
    have hB : 1 ≤ 5 * ((σ + 1) * X) := by
      have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ σ + 1 by linarith) hX0
      linarith
    have hC : 9000000 * (σ + 8) * (15 ^ 7 * X) = 9000000 * 15 ^ 7 * ((σ + 8) * X) := by ring
    have hD : 2 ^ 54 * (σ + 1) * X = 2 ^ 54 * ((σ + 1) * X) := by ring
    rw [hD]
    linarith
  rw [hw6, mul_div_assoc]
  change _ ≤ 2 ^ 54 * (σ + 1) * (w ^ 6 / L)
  rw [← hX]
  exact hgoal

/-! ## The randomized program -/

/-- The public budget: the sparsifier, then the deterministic program. Irreducible; its value is
`singleBudget_eq`. -/
@[irreducible] def singleBudget (V : Type) [Fintype V] (σ : ℝ) : ℕ :=
  pairSparsifierBudget V σ + pairBudget V

theorem singleBudget_eq (V : Type) [Fintype V] (σ : ℝ) :
    singleBudget V σ = pairSparsifierBudget V σ + pairBudget V := by
  unfold singleBudget; rfl

/-- **The randomized single-pair program**: one sparsifier at accuracy `1/(L² + 4)`, then
`pairTree` on the returned graph. -/
def singlePairProgram {V : Type} [Fintype V] [DecidableEq V] (σ : ℝ) (s t : V) :
    RTree (Finset V) ℝ (Option (Finset V)) (singleBudget V σ) :=
  ((pairSparsifier V σ).bind fun answer => match answer with
    | none => RTree.pure (PMF.pure none)
    | some H => RTree.ofDeterministic (pairTree H s t)).cast (singleBudget_eq V σ).symm

/-- **Failure** is at most the sparsifier's failure probability `(2n + 2)^{-σ}`. -/
theorem singlePairProgram_failure {V : Type} [Fintype V] [DecidableEq V]
    (hn : 2 ≤ Fintype.card V) {σ : ℝ} (hσ : 0 ≤ σ) {s t : V} (hst : s ≠ t)
    (G : WeightedGraph V) (hG : Unweighted G) :
    mass ((singlePairProgram σ s t).eval G.cut) (fun o => ¬∃ S, o = some S ∧ IsSTMinCut G s t S) ≤
      ENNReal.ofReal (baseB V ^ (-σ)) := by
  rw [singlePairProgram, RTree.eval_cast, RTree.eval_bind]
  refine (mass_bind_le_add ((pairSparsifier V σ).eval G.cut) _
    (fun o => ¬∃ H, o = some H ∧ IsCutSparsifier (pairEps (Fintype.card V)) G H)
    (fun o => ¬∃ S, o = some S ∧ IsSTMinCut G s t S)
    (δ := ENNReal.ofReal (baseB V ^ (-σ))) (ε := 0)
    (pairSparsifier_failure G (by omega) hσ) ?_).trans (by simp)
  intro answer hg
  obtain ⟨H, rfl, hH⟩ := not_not.mp hg
  obtain ⟨S, hS, hmin⟩ := pairTree_correct_of_sparsifier hn H hst hG hH
  simp only [RTree.eval_ofDeterministic, hS, mass_pure]
  simp [hmin]

/-- The total budget is `O((σ + 1) n^{3/2} / log 2n)`. -/
theorem singleBudget_le (V : Type) [Fintype V] (hn : 2 ≤ Fintype.card V) {σ : ℝ} (hσ : 0 ≤ σ) :
    (singleBudget V σ : ℝ) ≤
      2 ^ 60 * (σ + 1) * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) / Real.log (2 * Fintype.card V) := by
  have h1 := pairSparsifierBudget_le V hn hσ
  have h2 := pairBudget_le V hn
  have hL : 0 < Real.log (2 * Fintype.card V) := by
    have := one_le_pairLog hn
    unfold pairLog at this
    linarith
  have hY : 0 ≤ (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) / Real.log (2 * Fintype.card V) := by
    positivity
  rw [singleBudget_eq, Nat.cast_add]
  rw [mul_div_assoc] at h1 h2 ⊢
  nlinarith

/-! ## The endpoint -/

/-- **[LS] Theorem 1, one prescribed pair, the plan's target.** -/
def SinglePairSavingTarget : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ σ : ℝ, 0 ≤ σ → ∀ s t : Fin n, s ≠ t →
    ∃ q : ℕ, (q : ℝ) ≤ C * (σ + 1) * (n : ℝ) ^ (3 / 2 : ℝ) / Real.log (2 * n) ∧
      ∃ R : RTree (Finset (Fin n)) ℝ (Option (Finset (Fin n))) q,
        (∀ (oracle : Finset (Fin n) → ℝ) (out : Option (Finset (Fin n)) × ℕ),
          out ∈ (RTree.run oracle R).support → out.2 ≤ q) ∧
        ∀ G : WeightedGraph (Fin n), AllPairsAudit.Unweighted G →
          Probability.mass (R.eval G.cut)
              (fun o => ¬∃ S, o = some S ∧ IsSTMinCut G s t S) ≤
            ENNReal.ofReal ((n : ℝ) ^ (-σ))

/-- **[LS] Theorem 1, one prescribed pair**: a minimum `s`–`t` cut of every simple graph in
`O_σ(n^{3/2} / log n)` randomized cut queries, with failure probability at most `n^{-σ}`. -/
theorem singlePair_saving :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ σ : ℝ, 0 ≤ σ → ∀ s t : Fin n, s ≠ t →
      ∃ q : ℕ, (q : ℝ) ≤ C * (σ + 1) * (n : ℝ) ^ (3 / 2 : ℝ) / Real.log (2 * n) ∧
        ∃ R : RTree (Finset (Fin n)) ℝ (Option (Finset (Fin n))) q,
          (∀ (oracle : Finset (Fin n) → ℝ) (out : Option (Finset (Fin n)) × ℕ),
            out ∈ (RTree.run oracle R).support → out.2 ≤ q) ∧
          ∀ G : WeightedGraph (Fin n), AllPairsAudit.Unweighted G →
            Probability.mass (R.eval G.cut)
                (fun o => ¬∃ S, o = some S ∧ IsSTMinCut G s t S) ≤
              ENNReal.ofReal ((n : ℝ) ^ (-σ)) := by
  refine ⟨2 ^ 60, by positivity, fun n hn σ hσ s t hst => ⟨singleBudget (Fin n) σ, ?_,
    singlePairProgram σ s t, fun oracle _ ho => RTree.cost_le _ _ ho, fun G hG => ?_⟩⟩
  · have h := singleBudget_le (Fin n) (by rw [Fintype.card_fin]; exact hn) hσ
    rwa [Fintype.card_fin] at h
  · have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
    refine (singlePairProgram_failure (by rw [hcard]; exact hn) hσ hst G hG).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    simp only [baseB, hcard]
    exact Real.rpow_le_rpow_of_nonpos hnR (by linarith) (by linarith)

theorem singlePairSavingTarget : SinglePairSavingTarget := singlePair_saving

end

end CutQueryComplexity.AllPairsSaving
