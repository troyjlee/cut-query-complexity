import CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower.TypicalHistories
import CutQueryComplexity.Quantum.WeightedGlobalMinCut.Basic
import QuantumQueryComplexity.Quantum.PostQuery

set_option autoImplicit false

/-! # The cube-root lower bound for simple global minimum cut

Theorem 3 of [QGMC] (in preparation), in the fully adaptive sequential model.

1. `decision_core`: an algorithm deciding the mark on the hard graphs with success `2/3` in `T`
   queries has `N ≤ D T² (2T + λ) λ`, for `λ = log(2N)`. This combines the compiler, the good set
   and the terminal diameter with `L = 2T` phase steps.
2. `decision_cubic`: for large `N` this is `N ≤ D' T³ λ`, because `T < λ` would give
   `N = O(λ⁴)`.
3. The value is compared to the marked value for free. A shore costs one more query, which reads
   its cut (`QAlg.postQuery`), and this is correct on the whole mass of correct shores.

* **`simpleGlobalMinCut_lower : Target`**;
* `simpleGlobalMinCut_lower_allGraphs`: the same for solvers on all simple graphs;
* `simpleGood_lower`: the same for the upper bound's relation `Good` (shore and value) at `W = 1`;
* `simpleGlobalMinCut_complexity_lower`: the bounds on `quantumComplexity`.

The batched bound `N ≤ C R T² log(2N)`, for all large `N`, is in `Lower/BatchEndpoint.lean`
(`simpleGlobalMinCut_batched_lower`).
-/

open scoped Matrix
open CutQueryComplexity QuantumQueryComplexity
open CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower

namespace CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower

noncomputable section
open scoped Classical

variable {N : ℕ}

/-- A point in the support of the legal amplitude is the encoding of an input. -/
theorem exists_castH {U : STorus N} (hU : gS U ≠ 0) : ∃ H : UPair (N / 6) → Fin 3, U = castH H := by
  have hne : ∀ x, ∃ s : Fin 3, sliceOf U x = symVec s := by
    intro x
    by_contra hx
    push Not at hx
    apply hU
    have h0 : inputAmp U = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ x) (pairAmp_of_forall_ne hx)
    simp [gS, h0]
  choose H hH using hne
  refine ⟨H, ?_⟩
  funext ⟨x, b⟩
  exact congrFun (hH x) b

theorem castH_injective (hq : 2 ≤ qS N) : Function.Injective (castH (N := N)) := by
  intro H H' heq
  funext P
  apply symVec_injective hq
  exact funext fun b => congrFun heq (P, b)

theorem normSq_gS_castH (hq : 2 ≤ qS N) (H : UPair (N / 6) → Fin 3) :
    Complex.normSq (gS (castH H)) = (1 / 3 : ℝ) ^ Fintype.card (UPair (N / 6)) := by
  simp only [gS, inputAmp, castH, pairAmp_symVec hq, Finset.prod_const, Finset.card_univ,
    Complex.normSq_ofReal, ← mul_pow, sqrt3_inv_sq]

/-- The squared legal amplitude is the uniform law on the inputs `H`. -/
theorem sum_normSq_gS_mul (hq : 2 ≤ qS N) (f : STorus N → ℝ) :
    ∑ U, Complex.normSq (gS U) * f U =
      (1 / 3 : ℝ) ^ Fintype.card (UPair (N / 6)) *
        ∑ H : UPair (N / 6) → Fin 3, f (castH H) := by
  let images := Finset.univ.image (castH (N := N))
  calc ∑ U, Complex.normSq (gS U) * f U = ∑ U ∈ images, Complex.normSq (gS U) * f U := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro U _ hU
        have hz : gS U = 0 := by
          by_contra h
          obtain ⟨H, rfl⟩ := exists_castH h
          exact hU (Finset.mem_image_of_mem _ (Finset.mem_univ H))
        simp [hz]
    _ = ∑ H : UPair (N / 6) → Fin 3, Complex.normSq (gS (castH H)) * f (castH H) :=
        Finset.sum_image (castH_injective hq).injOn
    _ = _ := by simp only [normSq_gS_castH hq, Finset.mul_sum]

/-- **The legal readout law** (the plan's acceptance criterion for the compiler). For every native
Boolean circuit, time `T` and mark `c`, the probability of the event `true` in the compiled phase
model, after `2T` steps and the final decoding, is the uniform average over the inputs `H` of its
probability on the actual hard graphs. An event on a larger output is a Boolean readout after
relabeling (`relabelAlg`). -/
theorem uniform_readout (hN : 6 ≤ N) {W : Type} [Fintype W] [DecidableEq W]
    (A : CutQAlg N 1 Bool W) (T : ℕ) (c : Option (Fin (N / 6))) :
    (∑ η : STorus N, qProb A.readout
      (regFᴴ *ᵥ (simpleModel N).run (compGate A) compLab c
        (fun ξ x => torusF gS ξ * compInit A x) (2 * T) η) true) =
      (1 / 3 : ℝ) ^ Fintype.card (UPair (N / 6)) *
        ∑ H : UPair (N / 6) → Fin 3, A.prob (simpleRead (hardSimple N H c)) T true := by
  have hq : 2 ≤ qS N := by
    have hh := Nat.mul_le_mul hN hN
    simp only [qS, one_mul]
    omega
  rw [meas_run_of A (simpleModel N) gS (compInit A) c (2 * T), sum_normSq_gS_mul hq]
  congr 1
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [conj_physRun_of (simpleModel N) A (castH H) c _ (inPhase_simple H c)]
  rfl

theorem log_qS_le (hN : 12 ≤ N) : Real.log (qS N : ℕ) ≤ 2 * Real.log (2 * (N : ℝ)) := by
  have hNR : (12 : ℝ) ≤ N := by exact_mod_cast hN
  have hq : ((qS N : ℕ) : ℝ) ≤ (2 * (N : ℝ)) ^ 2 := by
    simp only [qS]
    push_cast
    nlinarith
  have hq0 : (0 : ℝ) < ((qS N : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  calc Real.log ((qS N : ℕ) : ℝ) ≤ Real.log ((2 * (N : ℝ)) ^ 2) := Real.log_le_log hq0 hq
    _ = 2 * Real.log (2 * (N : ℝ)) := by
        rw [Real.log_pow]
        norm_num

theorem one_le_log_two_mul (hN : 12 ≤ N) : 1 ≤ Real.log (2 * (N : ℝ)) := by
  have hNR : (12 : ℝ) ≤ N := by exact_mod_cast hN
  have h₁ : Real.log 4 ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
  have h₂ : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have := Real.log_two_gt_d9
  linarith

/-- **The decision bound on the hard graphs.** -/
theorem decision_core {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hC : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (p q : ℕ) [NeZero q], 2 ≤ q →
      ∀ (u v : ι → Fin p → ZMod q) (J : ℝ), 1 ≤ J →
      (∀ S : Finset ι, ∑ i ∈ S, ∑ j ∈ S,
        (if i ≠ j then ‖1 - (ZMod.stdAddChar (u i ⬝ᵥ v j) : ℂ)‖ ^ 2 else 0) ≤ J * S.card) →
      ∑ i, ‖1 - (ZMod.stdAddChar (u i ⬝ᵥ v i) : ℂ)‖ ^ 2 ≤ C₀ * J * p * Real.log q)
    (hN : 12 ≤ N) (T : ℕ) {Work : Type} [Fintype Work] [DecidableEq Work]
    (A : CutQAlg N 1 Bool Work)
    (hA : ∀ (H : UPair (N / 6) → Fin 3) (c : Option (Fin (N / 6))),
      (2 / 3 : ℝ) ≤ A.prob (simpleRead (hardSimple N H c)) T c.isSome) :
    (N : ℝ) ≤ (37324800 * C₀) * (T : ℝ) ^ 2 * (2 * (T : ℝ) + Real.log (2 * (N : ℝ))) *
      Real.log (2 * (N : ℝ)) := by
  have hq2 : 2 ≤ qS N := by
    have : 144 ≤ N * N := Nat.mul_le_mul hN hN
    simp only [qS, one_mul]
    omega
  set lam := Real.log (2 * (N : ℝ)) with hlam
  have hlam1 : 1 ≤ lam := one_le_log_two_mul hN
  have hlogq0 : 0 ≤ Real.log (qS N : ℕ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ qS N))
  set K : ℝ := C₀ * (2592 * (((2 * T : ℕ) : ℝ) + lam)) * ((2 * ((2 * T) * 3) : ℕ) : ℝ) *
    Real.log (qS N : ℕ) with hK
  have hK0 : 0 ≤ K := by positivity
  have hmain := phase_decision_lower (simpleModel N) gS (sum_normSq_gS hq2) (goodSet N (2 * T))
    (mass_not_good (by omega) (2 * T)) A T
    (fun U hU c => by
      obtain ⟨H, rfl⟩ := exists_castH hU
      exact ⟨simpleRead (hardSimple N H c), inPhase_simple H c, hA H c⟩)
    hK0 (fun η z hz z' hz' => typical_diameter hC hN (2 * T) η hz hz')
  rw [Fintype.card_fin] at hmain
  have hNle : (N : ℝ) ≤ 12 * ((N / 6 : ℕ) : ℝ) := by
    have : N ≤ 12 * (N / 6) := by omega
    exact_mod_cast this
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hKle : K ≤ C₀ * (2592 * (2 * (T : ℝ) + lam)) * (12 * (T : ℝ)) * (2 * lam) := by
    have hc₁ : ((2 * T : ℕ) : ℝ) = 2 * (T : ℝ) := by push_cast; ring
    have hc₂ : ((2 * ((2 * T) * 3) : ℕ) : ℝ) = 2 * (2 * (T : ℝ) * 3) := by push_cast; ring
    rw [hK, hc₁, hc₂]
    have h := log_qS_le hN
    rw [← hlam] at h
    have hfac : 0 ≤ C₀ * (2592 * (2 * (T : ℝ) + lam)) * (2 * (2 * (T : ℝ) * 3)) := by positivity
    calc C₀ * (2592 * (2 * (T : ℝ) + lam)) * (2 * (2 * (T : ℝ) * 3)) * Real.log (qS N : ℕ)
        ≤ C₀ * (2592 * (2 * (T : ℝ) + lam)) * (2 * (2 * (T : ℝ) * 3)) * (2 * lam) :=
          mul_le_mul_of_nonneg_left h hfac
      _ = C₀ * (2592 * (2 * (T : ℝ) + lam)) * (12 * (T : ℝ)) * (2 * lam) := by ring
  have h2T : (((2 * T : ℕ) : ℝ)) = 2 * (T : ℝ) := by push_cast; ring
  calc (N : ℝ) ≤ 12 * ((N / 6 : ℕ) : ℝ) := hNle
    _ = 300 * (((N / 6 : ℕ) : ℝ) / 25) := by ring
    _ ≤ 300 * (((2 * T : ℕ) : ℝ) * K) := by linarith
    _ ≤ 300 * (2 * (T : ℝ) * (C₀ * (2592 * (2 * (T : ℝ) + lam)) * (12 * (T : ℝ)) * (2 * lam))) := by
        rw [h2T]
        have := mul_le_mul_of_nonneg_left hKle (by positivity : (0 : ℝ) ≤ 2 * (T : ℝ))
        linarith
    _ = (37324800 * C₀) * (T : ℝ) ^ 2 * (2 * (T : ℝ) + lam) * lam := by ring

/-- For every constant, `K log(2N)⁴ < N` for all large `N`. -/
theorem exists_log_four_lt (K : ℝ) : ∃ N₁ : ℕ, ∀ N ≥ N₁, K * Real.log (2 * (N : ℝ)) ^ 4 < N := by
  have hlo := Real.isLittleO_pow_log_id_atTop (n := 4)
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
  have hpow : Real.log (2 * (N : ℝ)) ^ 4 ≤ (N : ℝ) / (|K| + 1) := by
    calc Real.log (2 * (N : ℝ)) ^ 4 ≤ |Real.log (2 * (N : ℝ)) ^ 4| := le_abs_self _
      _ ≤ 1 / (2 * (|K| + 1)) * (2 * (N : ℝ)) := h2
      _ = (N : ℝ) / (|K| + 1) := by
          field_simp
  have hp0 : 0 ≤ Real.log (2 * (N : ℝ)) ^ 4 := by positivity
  have hKabs : K * Real.log (2 * (N : ℝ)) ^ 4 ≤ |K| * Real.log (2 * (N : ℝ)) ^ 4 :=
    mul_le_mul_of_nonneg_right (le_abs_self K) hp0
  have hK0 : 0 ≤ |K| := abs_nonneg K
  have hfrac : |K| * ((N : ℝ) / (|K| + 1)) < N := by
    have h1 : 0 < |K| + 1 := by linarith
    rw [mul_div_assoc', div_lt_iff₀ h1]
    nlinarith
  calc K * Real.log (2 * (N : ℝ)) ^ 4 ≤ |K| * Real.log (2 * (N : ℝ)) ^ 4 := hKabs
    _ ≤ |K| * ((N : ℝ) / (|K| + 1)) := mul_le_mul_of_nonneg_left hpow hK0
    _ < N := hfrac

/-- **The cubic decision bound** for all large `N`. -/
theorem decision_cubic : ∃ (D : ℝ) (N₁ : ℕ), 0 < D ∧ 12 ≤ N₁ ∧
    (∀ N ≥ N₁, D * Real.log (2 * (N : ℝ)) ^ 4 < N) ∧
    ∀ N ≥ N₁, ∀ (T : ℕ) (Work : Type) [Fintype Work] [DecidableEq Work]
      (A : CutQAlg N 1 Bool Work),
      (∀ (H : UPair (N / 6) → Fin 3) (c : Option (Fin (N / 6))),
        (2 / 3 : ℝ) ≤ A.prob (simpleRead (hardSimple N H c)) T c.isSome) →
      (N : ℝ) ≤ D * (T : ℝ) ^ 3 * Real.log (2 * (N : ℝ)) := by
  obtain ⟨C₀, hC₀, hdiag⟩ := diagonal_phase_le
  set D₁ : ℝ := 37324800 * C₀ with hD₁
  have hD₁0 : 0 < D₁ := by positivity
  obtain ⟨N₁, hN₁⟩ := exists_log_four_lt (3 * D₁)
  refine ⟨3 * D₁, max N₁ 12, by positivity, le_max_right _ _,
    fun N hN => hN₁ N (le_trans (le_max_left _ _) hN), ?_⟩
  intro N hN T Work _ _ A hA
  have hN12 : 12 ≤ N := le_trans (le_max_right _ _) hN
  have hlarge := hN₁ N (le_trans (le_max_left _ _) hN)
  have hcore := decision_core hC₀.le hdiag hN12 T A hA
  set lam := Real.log (2 * (N : ℝ)) with hlam
  have hlam1 : 1 ≤ lam := one_le_log_two_mul hN12
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  by_cases hTl : (T : ℝ) < lam
  · exfalso
    have h₁ : (T : ℝ) ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ hT hTl.le 2
    have h₂ : 2 * (T : ℝ) + lam ≤ 3 * lam := by linarith
    have h₃ : D₁ * (T : ℝ) ^ 2 * (2 * (T : ℝ) + lam) * lam ≤ D₁ * lam ^ 2 * (3 * lam) * lam := by
      have hl0 : 0 ≤ lam := by linarith
      gcongr
    have h₄ : D₁ * lam ^ 2 * (3 * lam) * lam = 3 * D₁ * lam ^ 4 := by ring
    linarith
  · push Not at hTl
    have h₂ : 2 * (T : ℝ) + lam ≤ 3 * (T : ℝ) := by linarith
    have hl0 : 0 ≤ lam := by linarith
    calc (N : ℝ) ≤ D₁ * (T : ℝ) ^ 2 * (2 * (T : ℝ) + lam) * lam := hcore
      _ ≤ D₁ * (T : ℝ) ^ 2 * (3 * (T : ℝ)) * lam := by gcongr
      _ = 3 * D₁ * (T : ℝ) ^ 3 * lam := by ring

section Reduction

variable {O Work : Type} [Fintype Work] [DecidableEq Work]

/-- The Boolean algorithm reading a function of the output: no further query. -/
def relabelAlg (A : CutQAlg N 1 O Work) (dec : O → Bool) : CutQAlg N 1 Bool Work where
  init := A.init
  init_isQState := A.init_isQState
  step := A.step
  step_unitary := A.step_unitary
  readout p := dec (A.readout p)

theorem relabelAlg_state (A : CutQAlg N 1 O Work) (dec : O → Bool)
    (a : Finset (Fin N) → CutAnswer N 1) (t : ℕ) :
    (relabelAlg A dec).state a t = A.state a t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [QAlg.state_succ, QAlg.state_succ, ih]
      rfl

/-- If every correct output decodes to `b`, the relabeled algorithm outputs `b` at least as often
as the solver is correct. -/
theorem relabel_prob_ge (A : CutQAlg N 1 O Work) (dec : O → Bool)
    (a : Finset (Fin N) → CutAnswer N 1) (t : ℕ) (good : O → Prop) (b : Bool)
    (h : ∀ o, good o → dec o = b) :
    goodProb A.readout good (A.state a t) ≤ (relabelAlg A dec).prob a t b := by
  rw [goodProb_eq_sum_ite, QAlg.prob, relabelAlg_state, qProb]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases hp : good (A.readout p)
  · have hdec : (relabelAlg A dec).readout p = b := h _ hp
    simp [hp, hdec]
  · simp only [hp, ite_false]
    split_ifs
    · exact Complex.normSq_nonneg _
    · exact le_rfl

end Reduction

/-- The two hard values differ. -/
theorem hardValue_ne : hardValue N false ≠ hardValue N true := by
  simp only [hardValue, Bool.false_eq_true, ite_false, ite_true]
  omega

/-- The decoder of a value. -/
def decVal (N : ℕ) (y : CutAnswer N 1) : Bool := decide (y.val = hardValue N true)

theorem decVal_eq {b : Bool} {y : CutAnswer N 1}
    (hy : y.val = hardValue N b) : decVal N y = b := by
  cases b
  · have : y.val ≠ hardValue N true := by
      rw [hy]
      exact hardValue_ne
    simp [decVal, this]
  · simp [decVal, hy]

/-- The cut read from the oracle of a hard graph. -/
theorem simpleRead_val (G : _root_.SimpleGraph (Fin N)) (S : Finset (Fin N)) :
    (simpleRead G S).val = (CutQueryComplexity.SimpleGraph.toCapacity G).cut S := rfl

/-- The bound for a value solver. -/
theorem value_bound {D : ℝ} (hN : 1 ≤ N / 6) {T : ℕ} {Work : Type} [Fintype Work]
    [DecidableEq Work]
    (hdec : ∀ (A : CutQAlg N 1 Bool Work),
      (∀ (H : UPair (N / 6) → Fin 3) (c : Option (Fin (N / 6))),
        (2 / 3 : ℝ) ≤ A.prob (simpleRead (hardSimple N H c)) T c.isSome) →
      (N : ℝ) ≤ D * (T : ℝ) ^ 3 * Real.log (2 * (N : ℝ)))
    (A : CutQAlg N 1 (CutAnswer N 1) Work)
    (hA : SolvesWithErrorOn A T (read N) (valueGood N) (1 / 3 : ℝ)) :
    (N : ℝ) ≤ D * (T : ℝ) ^ 3 * Real.log (2 * (N : ℝ)) := by
  refine hdec (relabelAlg A (decVal N)) fun H c => ?_
  have hs := hA (hardInput hN H c)
  have hle := relabel_prob_ge A (decVal N) (simpleRead (hardSimple N H c)) T
    (valueGood N (hardInput hN H c)) c.isSome (fun y hy => by
      refine decVal_eq ?_
      have hv : (y.val : ℝ) = (hardValue N c.isSome : ℝ) := by
        have h := hardInput_mincutValue hN H c
        exact (show (y.val : ℝ) = _ from hy).trans h
      exact_mod_cast hv)
  have : successProbOn A T (read N) (valueGood N) (hardInput hN H c) =
      goodProb A.readout (valueGood N (hardInput hN H c))
        (A.state (simpleRead (hardSimple N H c)) T) := rfl
  linarith

/-- The bound for a solver of the shore-and-value relation of the upper bound, at `W = 1`. -/
theorem good_bound {D : ℝ} (hN : 1 ≤ N / 6) {T : ℕ} {Work : Type} [Fintype Work]
    [DecidableEq Work]
    (hdec : ∀ (A : CutQAlg N 1 Bool Work),
      (∀ (H : UPair (N / 6) → Fin 3) (c : Option (Fin (N / 6))),
        (2 / 3 : ℝ) ≤ A.prob (simpleRead (hardSimple N H c)) T c.isSome) →
      (N : ℝ) ≤ D * (T : ℝ) ^ 3 * Real.log (2 * (N : ℝ)))
    (A : CutQAlg N 1 (Finset (Fin N) × CutAnswer N 1) Work)
    (hA : SolvesWithErrorOn A T (read N)
      (fun G out => WeightedGlobalMinCut.Good (CutQueryComplexity.SimpleGraph.toCapacity G.val) out)
      (1 / 3 : ℝ)) :
    (N : ℝ) ≤ D * (T : ℝ) ^ 3 * Real.log (2 * (N : ℝ)) := by
  refine hdec (relabelAlg A fun out => decVal N out.2) fun H c => ?_
  have hs := hA (hardInput hN H c)
  have hle := relabel_prob_ge A (fun out => decVal N out.2) (simpleRead (hardSimple N H c)) T
    (WeightedGlobalMinCut.Good (CutQueryComplexity.SimpleGraph.toCapacity
      (hardInput hN H c).val)) c.isSome (fun out hout => by
      refine decVal_eq ?_
      rw [hout.2]
      exact hardInput_isMinCut_value hN H c hout.1)
  have : successProbOn A T (read N)
      (fun G out => WeightedGlobalMinCut.Good
        (CutQueryComplexity.SimpleGraph.toCapacity G.val) out) (hardInput hN H c) =
      goodProb A.readout (WeightedGlobalMinCut.Good (CutQueryComplexity.SimpleGraph.toCapacity
        (hardInput hN H c).val)) (A.state (simpleRead (hardSimple N H c)) T) := rfl
  linarith

/-- The address of the one post-query: the reported shore. -/
def shoreSel (N : ℕ) (S : Finset (Fin N)) (_ : Fin 1) : Option (Finset (Fin N)) := some S

/-- The decoder of the post-query answer. -/
def shoreDec (N : ℕ) (_ : Finset (Fin N)) (ans : Fin 1 → Option (CutAnswer N 1)) : Bool :=
  match ans 0 with
  | some y => decVal N y
  | none => false

/-- A solver for the shore, followed by one query of the reported shore, decides the mark. -/
theorem shore_decide {T : ℕ} {Work : Type} [Fintype Work] [DecidableEq Work]
    (hN : 1 ≤ N / 6) (A : CutQAlg N 1 (Finset (Fin N)) Work)
    (hA : SolvesWithErrorOn A T (read N) (shoreGood N) (1 / 3 : ℝ))
    (H : UPair (N / 6) → Fin 3) (c : Option (Fin (N / 6))) :
    (2 / 3 : ℝ) ≤ (A.postQuery (shoreSel N) T (shoreDec N)).prob
      (simpleRead (hardSimple N H c)) (T + 1) c.isSome := by
  set a := simpleRead (hardSimple N H c) with ha
  have hs := hA (hardInput hN H c)
  have hsucc : successProbOn A T (read N) (shoreGood N) (hardInput hN H c) =
      ∑ y, if shoreGood N (hardInput hN H c) y then A.prob a T y else 0 :=
    goodProb_eq_sum _ _ _
  rw [postQuery_prob_eq_sum]
  have hle : (∑ y, if shoreGood N (hardInput hN H c) y then A.prob a T y else 0) ≤
      ∑ o ∈ Finset.univ.filter
        (fun o => shoreDec N o (fun m => Option.map a (shoreSel N o m)) = c.isSome),
        A.prob a T o := by
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun o _ _ => A.prob_nonneg _ _ _
    intro o ho
    have hgood : shoreGood N (hardInput hN H c) o := (Finset.mem_filter.mp ho).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hval : (a o).val = hardValue N c.isSome := by
      rw [ha, simpleRead_val]
      exact hardInput_isMinCut_value hN H c hgood
    simpa [shoreDec, shoreSel] using decVal_eq hval
  linarith

/-- **The cube-root lower bound for simple global minimum cut.** There are universal `C > 0` and
`N₀` such that for all `N ≥ N₀`, every native quantum algorithm with any finite workspace that
finds, with error at most `1/3` on every connected simple graph on `N` vertices, the exact minimum
cut value, or a minimum-cut shore, in `T` queries has `N ≤ C T³ log(2N)`. -/
theorem simpleGlobalMinCut_lower : Target := by
  obtain ⟨D, N₁, hD, hN12, hlarge, hdec⟩ := decision_cubic
  refine ⟨8 * D, N₁, by positivity, fun N hN => ⟨?_, ?_⟩⟩
  · intro T Work _ _ A hA
    have hn : 1 ≤ N / 6 := by omega
    have h := value_bound hn (fun B hB => hdec N hN T Work B hB) A hA
    have hN12' : 12 ≤ N := le_trans hN12 hN
    have hlam : 0 ≤ Real.log (2 * (N : ℝ)) := by
      have := one_le_log_two_mul hN12'
      linarith
    have hT : (0 : ℝ) ≤ (T : ℝ) ^ 3 := by positivity
    unfold cubicCost
    calc (N : ℝ) ≤ D * (T : ℝ) ^ 3 * Real.log (2 * (N : ℝ)) := h
      _ ≤ 8 * D * (T : ℝ) ^ 3 * Real.log (2 * (N : ℝ)) := by
          have : 0 ≤ D * (T : ℝ) ^ 3 * Real.log (2 * (N : ℝ)) := by positivity
          nlinarith
  · intro T Work _ _ A hA
    have hN12' : 12 ≤ N := le_trans hN12 hN
    have hn : 1 ≤ N / 6 := by omega
    have h := hdec N hN (T + 1) _ (A.postQuery (shoreSel N) T (shoreDec N))
      (fun H c => shore_decide hn A hA H c)
    have hlam1 := one_le_log_two_mul hN12'
    have hlam : 0 ≤ Real.log (2 * (N : ℝ)) := by linarith
    unfold cubicCost
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · exfalso
      have hl := hlarge N hN
      have hpow : Real.log (2 * (N : ℝ)) ≤ Real.log (2 * (N : ℝ)) ^ 4 :=
        le_self_pow₀ hlam1 (by norm_num)
      have h' : (N : ℝ) ≤ D * Real.log (2 * (N : ℝ)) := by simpa using h
      have := mul_le_mul_of_nonneg_left hpow hD.le
      linarith
    · have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
      have hcube : ((T + 1 : ℕ) : ℝ) ^ 3 ≤ 8 * (T : ℝ) ^ 3 := by
        have h2 : ((T + 1 : ℕ) : ℝ) ≤ 2 * (T : ℝ) := by
          push_cast
          linarith
        calc ((T + 1 : ℕ) : ℝ) ^ 3 ≤ (2 * (T : ℝ)) ^ 3 :=
              pow_le_pow_left₀ (by positivity) h2 3
          _ = 8 * (T : ℝ) ^ 3 := by ring
      calc (N : ℝ) ≤ D * ((T + 1 : ℕ) : ℝ) ^ 3 * Real.log (2 * (N : ℝ)) := h
        _ ≤ D * (8 * (T : ℝ) ^ 3) * Real.log (2 * (N : ℝ)) := by gcongr
        _ = 8 * D * (T : ℝ) ^ 3 * Real.log (2 * (N : ℝ)) := by ring

/-- The same bound for solvers on **all** simple graphs on `N` vertices. -/
theorem simpleGlobalMinCut_lower_allGraphs :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ N ≥ N₀,
      (∀ (T : ℕ) (Work : Type) [Fintype Work] [DecidableEq Work]
        (A : CutQAlg N 1 (CutAnswer N 1) Work),
        SolvesWithErrorOn A T (fun G : _root_.SimpleGraph (Fin N) => simpleRead G)
          (fun G y => (y.val : ℝ) = mincutValue (CutQueryComplexity.SimpleGraph.toWeighted G))
          (1 / 3 : ℝ) → cubicCost C N T) ∧
      (∀ (T : ℕ) (Work : Type) [Fintype Work] [DecidableEq Work]
        (A : CutQAlg N 1 (Finset (Fin N)) Work),
        SolvesWithErrorOn A T (fun G : _root_.SimpleGraph (Fin N) => simpleRead G)
          (fun G S => IsMinCut (CutQueryComplexity.SimpleGraph.toWeighted G) S)
          (1 / 3 : ℝ) → cubicCost C N T) := by
  obtain ⟨C, N₀, hC, h⟩ := simpleGlobalMinCut_lower
  refine ⟨C, N₀, hC, fun N hN => ⟨?_, ?_⟩⟩
  · intro T Work _ _ A hA
    exact (h N hN).1 T Work A fun G => hA G.val
  · intro T Work _ _ A hA
    exact (h N hN).2 T Work A fun G => hA G.val

/-- The same bound for the relation `Good` of the upper bound (a minimum shore and its exact
value), at capacity `1`, on connected simple graphs. -/
theorem simpleGood_lower :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ N ≥ N₀,
      ∀ (T : ℕ) (Work : Type) [Fintype Work] [DecidableEq Work]
        (A : CutQAlg N 1 (Finset (Fin N) × CutAnswer N 1) Work),
        SolvesWithErrorOn A T (read N)
          (fun G out => WeightedGlobalMinCut.Good
            (CutQueryComplexity.SimpleGraph.toCapacity G.val) out) (1 / 3 : ℝ) →
        cubicCost C N T := by
  obtain ⟨D, N₁, hD, hN12, -, hdec⟩ := decision_cubic
  refine ⟨D, N₁, hD, fun N hN T Work _ _ A hA => ?_⟩
  have hn : 1 ≤ N / 6 := by omega
  exact good_bound hn (fun B hB => hdec N hN T Work B hB) A hA

/-- **The quantum query complexity** of the value and of the shore on connected simple graphs is
at least `⌊(N / (C log 2N))^{1/3}⌋`. -/
theorem simpleGlobalMinCut_complexity_lower :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ N ≥ N₀,
      ((⌊((N : ℝ) / (C * Real.log (2 * (N : ℝ)))) ^ (1 / 3 : ℝ)⌋₊ : ℕ) : WithTop ℕ) ≤
          quantumComplexity (read N) (valueGood N) (1 / 3) ∧
      ((⌊((N : ℝ) / (C * Real.log (2 * (N : ℝ)))) ^ (1 / 3 : ℝ)⌋₊ : ℕ) : WithTop ℕ) ≤
          quantumComplexity (read N) (shoreGood N) (1 / 3) := by
  obtain ⟨C, N₀, hC, h⟩ := simpleGlobalMinCut_lower
  refine ⟨C, max N₀ 12, hC, fun N hN => ?_⟩
  have hN₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN12 : 12 ≤ N := le_trans (le_max_right _ _) hN
  have hlam := one_le_log_two_mul hN12
  have hfloor : ∀ q : ℕ, cubicCost C N q →
      ⌊((N : ℝ) / (C * Real.log (2 * (N : ℝ)))) ^ (1 / 3 : ℝ)⌋₊ ≤ q := by
    intro q hq
    have hpos : 0 < C * Real.log (2 * (N : ℝ)) := mul_pos hC (by linarith)
    have hdiv : (N : ℝ) / (C * Real.log (2 * (N : ℝ))) ≤ (q : ℝ) ^ 3 := by
      rw [div_le_iff₀ hpos]
      unfold cubicCost at hq
      linarith
    have h0 : 0 ≤ (N : ℝ) / (C * Real.log (2 * (N : ℝ))) := by positivity
    have hroot : ((N : ℝ) / (C * Real.log (2 * (N : ℝ)))) ^ (1 / 3 : ℝ) ≤ q := by
      calc ((N : ℝ) / (C * Real.log (2 * (N : ℝ)))) ^ (1 / 3 : ℝ)
          ≤ ((q : ℝ) ^ 3) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow h0 hdiv (by norm_num)
        _ = q := by
            have := Real.pow_rpow_inv_natCast (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
              (by norm_num : (3 : ℕ) ≠ 0)
            simpa [one_div] using this
    exact Nat.floor_le_of_le hroot
  constructor
  · refine le_queryComplexity ?_
    rintro q ⟨W, hF, hD, T, hT⟩
    exact_mod_cast hfloor q ((h N hN₀).1 q W T hT)
  · refine le_queryComplexity ?_
    rintro q ⟨W, hF, hD, T, hT⟩
    exact_mod_cast hfloor q ((h N hN₀).2 q W T hT)

end

end CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower
