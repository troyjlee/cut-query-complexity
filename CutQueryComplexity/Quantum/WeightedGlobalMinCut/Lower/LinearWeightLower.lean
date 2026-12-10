import CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower.NativeCompile
import CutQueryComplexity.Quantum.WeightedGlobalMinCut.Basic

set_option autoImplicit false

/-! # The linear-weight lower bound

The first milestone of `docs/QUANTUM_WEIGHTED_GLOBAL_MINCUT_LOWER_PLAN.md`. Take `M = n`, so the hard
graphs are complete with edge weights in `[8n, 13n]`.

1. Purify the nuisance variables with the triangular product amplitude `g`. Its Fourier transform
   has total expected energy at most `8` (`mass_high_energy_le`, `triAmp_step_le`), so all but
   `10⁻⁴` of its squared mass lies on the set `G` of points of energy at most `B = 80000`.
2. `torus_transfer` and `physRun_even` identify the Fourier transform of the purified runs with the
   run of `hardModel`. The success guarantee is used **only here**, on legal inputs.
3. Truncate the start to `G` (`ψt`); this moves every final state by at most `1/100` in norm.
4. `hard_diameter` bounds the squared diagonal diameter by `K = O(T log q)`, and `convex_hybrid`
   gives `Σ_i ‖Ψ^{(i)} - c_i Ψ‖² ≤ 2T K`. The final measurement separates each term by at least
   `√(2/3) - √(1/3) - 2/100 ≥ 1/5`, so `⌊n/4⌋ / 25 ≤ 2T K`.

* `linearWeight_lower`: `n ≤ C T² log(2n)` for the deficit decision problem;
* `weightedGlobalMinCut_lower_linear`: the same for the relation `Good` of the upper bound;
* `weightedGlobalMinCut_complexity_lower`: the bound on `quantumComplexity`.

The batched tradeoff and weights below `n` are the plan's second milestone (`TradeoffEndpoint.lean`).
-/

open scoped Matrix
open CutQueryComplexity QuantumQueryComplexity

namespace CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower

noncomputable section
open scoped Classical

section Measure

variable {n M : ℕ} {Work : Type} [Fintype Work] [DecidableEq Work]
  (A : CutQAlg n (13 * M) Bool Work)

/-- The part of a state on `𝕋 × X` that the final measurement announces as `true`: the generic
`measPart` at the weighted family. -/
def measVec (Φ : HTorus n M → HB n M Work → ℂ) : HTorus n M × HB n M Work → ℂ :=
  Quantum.SimpleGlobalMinCut.Lower.measPart A Φ

theorem qNormSq_measVec (Φ : HTorus n M → HB n M Work → ℂ) :
    qNormSq (measVec A Φ) = ∑ η, qProb A.readout (regFᴴ *ᵥ Φ η) true :=
  Quantum.SimpleGlobalMinCut.Lower.qNormSq_measPart A Φ

theorem measVec_add (Φ Φ' : HTorus n M → HB n M Work → ℂ) :
    measVec A (Φ + Φ') = measVec A Φ + measVec A Φ' :=
  Quantum.SimpleGlobalMinCut.Lower.measPart_add A Φ Φ'

theorem qNormSq_measVec_le (Φ : HTorus n M → HB n M Work → ℂ) :
    qNormSq (measVec A Φ) ≤ ∑ η, qNormSq (Φ η) :=
  Quantum.SimpleGlobalMinCut.Lower.qNormSq_measPart_le A Φ

theorem measVec_contract (c : HTorus n M → ℂ) (hc : ∀ η, ‖c η‖ ≤ 1)
    (Φ : HTorus n M → HB n M Work → ℂ) :
    qNormSq (measVec A fun η => c η • Φ η) ≤ qNormSq (measVec A Φ) :=
  Quantum.SimpleGlobalMinCut.Lower.measPart_contract A c hc Φ

/-- The measured mass of the abstract run is the average of the measured mass on each input. -/
theorem meas_run (g : HTorus n M → ℂ) (φ₀ : HB n M Work → ℂ) (c : Option (Fin (n / 4))) (k : ℕ) :
    ∑ η, qProb A.readout (regFᴴ *ᵥ (hardModel n M).run (nativeGate A) nativeLab c
        (fun ξ x => torusF g ξ * φ₀ x) k η) true =
      ∑ U, Complex.normSq (g U) * qProb A.readout
        (regFᴴ *ᵥ physRun (hardModel n M) (nativeGate A) nativeLab φ₀ U c k) true :=
  Quantum.SimpleGlobalMinCut.Lower.meas_run_of A (hardModel n M) g φ₀ c k

end Measure

/-- A point of nonzero triangular product amplitude is a legal nuisance table. -/
theorem exists_castT {n M : ℕ} (U : HTorus n M)
    (hU : prodAmp (triAmp M) U ≠ 0) : ∃ u : Pairs (n / 4) → Fin (M + 1), U = castT u := by
  have hval : ∀ k, (U k).val ≤ M := by
    intro k
    by_contra h
    apply hU
    exact Finset.prod_eq_zero (Finset.mem_univ k) (triAmp_eq_zero (not_le.mp h))
  refine ⟨fun k => ⟨(U k).val, Nat.lt_succ_of_le (hval k)⟩, ?_⟩
  funext k
  simp [castT]

/-- **The core inequality** at `M = n`. -/
theorem linear_core {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (p q : ℕ) [NeZero q], 2 ≤ q →
      ∀ (u v : ι → Fin p → ZMod q) (J : ℝ), 1 ≤ J →
      (∀ S : Finset ι, ∑ i ∈ S, ∑ j ∈ S,
        (if i ≠ j then ‖1 - (ZMod.stdAddChar (u i ⬝ᵥ v j) : ℂ)‖ ^ 2 else 0) ≤ J * S.card) →
      ∑ i, ‖1 - (ZMod.stdAddChar (u i ⬝ᵥ v i) : ℂ)‖ ^ 2 ≤ C * J * p * Real.log q)
    {n : ℕ} (hn : 8 ≤ n) (T : ℕ) {Work : Type} [Fintype Work] [DecidableEq Work]
    (A : CutQAlg n (13 * n) Bool Work)
    (hA : ∀ (G : CapacityGraph (Fin n) (13 * n)) (b : Bool),
      DeficitPromise G b → (2 / 3 : ℝ) ≤ A.prob (capacityRead G) T b) :
    ((n / 4 : ℕ) : ℝ) / 25 ≤ 2560000 * C * (T : ℝ) ^ 2 * Real.log (Qm n n : ℕ) := by
  have hM : 1 ≤ n := by omega
  have hM2 : 2 ≤ n := by omega
  have hqM : n + 2 ≤ Qm n n := by
    have h₁ : n ≤ n * n := Nat.le_mul_self n
    have h₂ : n * n ≤ n * n * n := Nat.le_mul_of_pos_right _ (by omega)
    simp only [Qm]
    nlinarith
  have hq2 : 2 ≤ Qm n n := by omega
  have hnR : (8 : ℝ) ≤ n := by exact_mod_cast hn
  -- the purification and its transform
  set g₀ : ZMod (Qm n n) → ℝ := triAmp n with hg₀
  have hg : ∑ x, g₀ x ^ 2 = 1 := sum_triAmp_sq hM hqM
  set g : HTorus n n → ℂ := fun U => (prodAmp g₀ U : ℂ) with hgdef
  set gh : HTorus n n → ℂ := torusF g with hgh
  have hgsq : ∑ U, Complex.normSq (g U) = 1 := by
    have h := sum_prodAmp_sq (κ := Pairs (n / 4)) g₀ hg
    rw [← h]
    refine Finset.sum_congr rfl fun U _ => ?_
    simp only [hgdef, Complex.normSq_ofReal]
    ring
  have hmass : ∑ η, Complex.normSq (gh η) = 1 := by
    rw [hgh, torusF_parseval, hgsq]
  -- little mass at high energy
  have hbad : ∑ η ∈ Finset.univ.filter (fun η : HTorus n n => ¬ energy η ≤ 80000),
      Complex.normSq (gh η) ≤ 1 / 10000 := by
    have h := mass_high_energy_le (κ := Pairs (n / 4)) g₀ hg
      (triAmp_step_le (q := Qm n n) hM2 hqM) (show (0 : ℝ) < 80000 by norm_num)
    refine h.trans ?_
    have hcard : (Fintype.card (Pairs (n / 4)) : ℝ) ≤ ((n : ℝ) / 4) ^ 2 := by
      have h₁ : Fintype.card (Pairs (n / 4)) ≤ (n / 4) * (n / 4) := by
        refine (Fintype.card_subtype_le _).trans ?_
        simp
      have h₂ : ((n / 4 : ℕ) : ℝ) ≤ (n : ℝ) / 4 := Nat.cast_div_le
      have h₃ : (Fintype.card (Pairs (n / 4)) : ℝ) ≤ ((n / 4 : ℕ) : ℝ) * ((n / 4 : ℕ) : ℝ) := by
        exact_mod_cast h₁
      have h₄ : (0 : ℝ) ≤ ((n / 4 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hn0 : (0 : ℝ) < n := by linarith
    have hratio : (Fintype.card (Pairs (n / 4)) : ℝ) * (128 / (n : ℝ) ^ 2) ≤ 8 := by
      calc (Fintype.card (Pairs (n / 4)) : ℝ) * (128 / (n : ℝ) ^ 2)
          ≤ ((n : ℝ) / 4) ^ 2 * (128 / (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 8 := by field_simp; norm_num
    rw [div_le_iff₀ (by norm_num)]
    linarith
  -- the generic decision theorem, with the guarantee used on legal inputs only
  set K : ℝ := C * (4 * 80000) * ((2 * T + 2 * T : ℕ) : ℝ) * Real.log (Qm n n : ℕ) with hKdef
  have hlogq : 0 ≤ Real.log (Qm n n : ℕ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Qm n n))
  have hK0 : 0 ≤ K := by positivity
  have hbad' : ∑ η ∈ Finset.univ.filter (fun η => η ∉ {ξ : HTorus n n | energy ξ ≤ 80000}),
      Complex.normSq (torusF g η) ≤ 1 / 10000 := by
    refine le_trans (le_of_eq ?_) hbad
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext η
    simp
  have hmain := Quantum.SimpleGlobalMinCut.Lower.phase_decision_lower (hardModel n n) g hgsq
    {ξ | energy ξ ≤ 80000} hbad' A T
    (fun U hgU c => by
      have hne : prodAmp (triAmp n) U ≠ 0 := by
        intro h0
        apply hgU
        simp only [hgdef, hg₀, h0, Complex.ofReal_zero]
      obtain ⟨u, rfl⟩ := exists_castT U hne
      exact ⟨capacityRead (hardGraph hM u c), inPhase_eq_phaseOf hM u c,
        hA _ _ (hardGraph_deficitPromise hM u c)⟩)
    hK0 (fun η z hz z' hz' => hard_diameter hC hq2 (by norm_num) (2 * T) η hz hz')
  rw [Fintype.card_fin] at hmain
  calc ((n / 4 : ℕ) : ℝ) / 25 ≤ ((2 * T : ℕ) : ℝ) * K := hmain
    _ = 2560000 * C * (T : ℝ) ^ 2 * Real.log (Qm n n : ℕ) := by
        simp only [hKdef]
        push_cast
        ring

/-- **The linear-weight lower bound.** There are universal `C > 0` and `n₀` such that, for all
`n ≥ n₀`, every native quantum algorithm with any finite workspace that decides the deficit promise
at capacity `13 n` with success probability at least `2/3` using `T` cut queries has
`n ≤ C T² log(2n)`. -/
theorem linearWeight_lower :
    ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ ∀ n : ℕ, n₀ ≤ n →
      ∀ (T : ℕ) (Work : Type) [Fintype Work] [DecidableEq Work]
        (A : CutQAlg n (13 * n) Bool Work),
        (∀ (G : CapacityGraph (Fin n) (13 * n)) (b : Bool),
          DeficitPromise G b → (2 / 3 : ℝ) ≤ A.prob (capacityRead G) T b) →
        (n : ℝ) ≤ C * (T : ℝ) ^ 2 * logSize n := by
  obtain ⟨C₀, hC₀, hdiag⟩ := diagonal_phase_le
  refine ⟨2048000000 * C₀, 8, by positivity, ?_⟩
  intro n hn T Work _ _ A hA
  have hcore := linear_core hC₀.le hdiag hn T A hA
  have hnR : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hQ : ((Qm n n : ℕ) : ℝ) ≤ (2 * (n : ℝ)) ^ 4 := by
    simp only [Qm]
    push_cast
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    have h4 : 8 * (n : ℝ) ^ 3 ≤ (n : ℝ) * (n : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right hnR (by positivity)
    nlinarith
  have hQpos : (0 : ℝ) < ((Qm n n : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_pos _
  have hlog : Real.log ((Qm n n : ℕ) : ℝ) ≤ 4 * logSize n := by
    calc Real.log ((Qm n n : ℕ) : ℝ) ≤ Real.log ((2 * (n : ℝ)) ^ 4) :=
          Real.log_le_log hQpos hQ
      _ = 4 * logSize n := by
          rw [Real.log_pow, logSize]
          norm_num
  have hdiv : (n : ℝ) ≤ 8 * ((n / 4 : ℕ) : ℝ) := by
    have : n ≤ 8 * (n / 4) := by omega
    exact_mod_cast this
  have hscale : 2560000 * C₀ * (T : ℝ) ^ 2 * Real.log ((Qm n n : ℕ) : ℝ) ≤
      2560000 * C₀ * (T : ℝ) ^ 2 * (4 * logSize n) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  calc (n : ℝ) ≤ 8 * ((n / 4 : ℕ) : ℝ) := hdiv
    _ = 200 * (((n / 4 : ℕ) : ℝ) / 25) := by ring
    _ ≤ 200 * (2560000 * C₀ * (T : ℝ) ^ 2 * (4 * logSize n)) := by
        have := hcore.trans hscale
        linarith
    _ = 2048000000 * C₀ * (T : ℝ) ^ 2 * logSize n := by ring

section Solver

variable {n : ℕ} {Work : Type} [Fintype Work] [DecidableEq Work]

/-- The decision algorithm of a solver: it reads the value in the solver's output and compares it
to `d - 2`. No further query is made. -/
def decideAlg (A : CutQAlg n (13 * n) (Finset (Fin n) × CutAnswer n (13 * n)) Work) :
    CutQAlg n (13 * n) Bool Work where
  init := A.init
  init_isQState := A.init_isQState
  step := A.step
  step_unitary := A.step_unitary
  readout p := decide ((A.readout p).2.val = degree0 n n - 2)

theorem decideAlg_state (A : CutQAlg n (13 * n) (Finset (Fin n) × CutAnswer n (13 * n)) Work)
    (a : Finset (Fin n) → CutAnswer n (13 * n)) (t : ℕ) :
    (decideAlg A).state a t = A.state a t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [QAlg.state_succ, QAlg.state_succ, ih]
      rfl

/-- On a promised graph, a correct output of the solver decides the promise. -/
theorem decide_of_good (hn : 8 ≤ n) {G : CapacityGraph (Fin n) (13 * n)} {b : Bool}
    (hG : DeficitPromise G b) {out : Finset (Fin n) × CutAnswer n (13 * n)} (hout : Good G out) :
    decide (out.2.val = degree0 n n - 2) = b := by
  have hval := deficitPromise_minCut_value hn (by omega) hG hout.1
  have hcut : out.2.val = G.cut out.1 := hout.2
  have hd : 2 ≤ degree0 n n := by
    unfold degree0
    have h₁ : 7 ≤ n - 1 := by omega
    nlinarith
  cases b with
  | true =>
      simp only [ite_true] at hval
      simp [hcut, hval]
  | false =>
      simp only [Bool.false_eq_true, ite_false] at hval
      have : ¬ out.2.val = degree0 n n - 2 := by
        rw [hcut, hval]
        omega
      simp [this]

end Solver

/-- **The lower bound for weighted global minimum cut.** There are universal `C > 0` and `n₀` such
that, for all `n ≥ n₀`, every native quantum algorithm with any finite workspace that returns, on
every `G : CapacityGraph (Fin n) (13 n)`, a minimum-cut shore and its exact value (`Good`, the
relation of the upper bound `Target`) with error at most `1/3` in `T` queries has
`n ≤ C T² log(2n)`. -/
theorem weightedGlobalMinCut_lower_linear :
    ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ ∀ n : ℕ, n₀ ≤ n →
      ∀ (T : ℕ) (Work : Type) [Fintype Work] [DecidableEq Work]
        (A : CutQAlg n (13 * n) (Finset (Fin n) × CutAnswer n (13 * n)) Work),
        SolvesWithErrorOn A T capacityRead Good (1 / 3) →
        (n : ℝ) ≤ C * (T : ℝ) ^ 2 * logSize n := by
  obtain ⟨C, n₀, hC, h⟩ := linearWeight_lower
  refine ⟨C, max n₀ 8, hC, ?_⟩
  intro n hn T Work _ _ A hA
  have hn₀ : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn8 : 8 ≤ n := le_trans (le_max_right _ _) hn
  refine h n hn₀ T Work (decideAlg A) ?_
  intro G b hG
  have hsucc := hA G
  have hle : successProbOn A T capacityRead Good G ≤ (decideAlg A).prob (capacityRead G) T b := by
    rw [successProbOn, goodProb_eq_sum_ite, QAlg.prob, decideAlg_state, qProb]
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases hp : Good G (A.readout p)
    · have hdec : (decideAlg A).readout p = b := decide_of_good hn8 hG hp
      simp [hp, hdec]
    · simp only [hp, ite_false]
      split_ifs
      · exact Complex.normSq_nonneg _
      · exact le_rfl
  linarith

/-- **The quantum query complexity** of weighted global minimum cut at capacity `13 n` is
`Ω(√(n / log(2n)))`. -/
theorem weightedGlobalMinCut_complexity_lower :
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧ ∀ n : ℕ, n₀ ≤ n →
      ((⌈c * Real.sqrt ((n : ℝ) / logSize n)⌉₊ : ℕ) : WithTop ℕ) ≤
        quantumComplexity (capacityRead (n := n) (W := 13 * n)) Good (1 / 3) := by
  obtain ⟨C, n₀, hC, h⟩ := weightedGlobalMinCut_lower_linear
  refine ⟨(Real.sqrt C)⁻¹, max n₀ 8, by positivity, ?_⟩
  intro n hn
  have hn₀ : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn8 : 8 ≤ n := le_trans (le_max_right _ _) hn
  have hnR : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have hlog : 0 < logSize n := Real.log_pos (by linarith)
  refine le_queryComplexity ?_
  rintro q ⟨W, hF, hD, T, hT⟩
  have hbound := h n hn₀ q W T hT
  have hsC : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
  have hq : (Real.sqrt C)⁻¹ * Real.sqrt ((n : ℝ) / logSize n) ≤ q := by
    rw [inv_mul_le_iff₀ hsC]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hlog, mul_pow, Real.sq_sqrt hC.le]
    exact hbound
  exact_mod_cast Nat.ceil_le.mpr hq

end

end CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower
