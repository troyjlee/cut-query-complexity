import CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower.Endpoint
import CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower.TradeoffEndpoint

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1600

/-! # The batched lower bound for simple global minimum cut

The batched form of Theorem 3 of [QGMC] (in preparation): an algorithm making `T` full
integer cut queries in `R` batches of positive widths, which finds with error at most `1/3` on every
connected simple graph on `N` vertices the exact minimum-cut value, or a minimum-cut shore, or a
minimum shore with its value, has `N ≤ C R T² log(2N)`, for one universal `C` and all large `N`.

1. `batch_decision_core`: an algorithm deciding the mark on the hard graphs has
   `N ≤ D R T (2T + λ) λ`, for `λ = log(2N)`. This is `batch_phase_decision_lower` applied to the
   model, good set and terminal diameter of the sequential proof, with `L = 2T` phase steps.
2. `batch_decision_bound`: for large `N` this is `N ≤ D' R T² λ`, because `R ≤ T`, so `T < λ` would
   give `N = O(λ⁴)`.
3. The value is compared to the marked value for free. A shore costs one further batch of one query,
   which reads its cut (`BatchAlg.postShore`).

* **`simpleGlobalMinCut_batched_lower : BatchedSimpleTarget`**;
* `simpleGood_batched_lower`: the same for the upper bound's relation `Good` at `W = 1`.
-/

open scoped Matrix
open CutQueryComplexity QuantumQueryComplexity
open CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower

namespace CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower

noncomputable section
open scoped Classical

variable {N : ℕ}

/-- The cost inequality `N ≤ C R T² log(2N)`. -/
def batchedCost (C : ℝ) (N R T : ℕ) : Prop :=
  (N : ℝ) ≤ C * R * (T : ℝ) ^ 2 * Real.log (2 * (N : ℝ))

/-- Every batched algorithm solving the relation `good` with error `1/3`, in `R` batches of positive
widths at most `B` and `T` queries in total, pays `batchedCost`. -/
def batchedRelBound (C : ℝ) (N : ℕ) {O : Type} (good : ConnectedInput N → O → Prop) : Prop :=
  ∀ (B R T : ℕ) (wd : ℕ → ℕ), (∀ r < R, 1 ≤ wd r ∧ wd r ≤ B) →
    ∑ r ∈ Finset.range R, wd r = T →
  ∀ (Work : Type) [Fintype Work] [DecidableEq Work]
    (A : BatchAlg (Finset (Fin N)) (CutAnswer N 1) O Work B),
    BatchSolves A wd R (read N) good (1 / 3 : ℝ) → batchedCost C N R T

/-- **The batched target**: one universal constant for the value and the shore problem. -/
def BatchedSimpleTarget : Prop :=
  ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ N ≥ N₀,
    batchedRelBound C N (valueGood N) ∧ batchedRelBound C N (shoreGood N)

/-- **The batched decision bound on the hard graphs.** -/
theorem batch_decision_core {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hC : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (p q : ℕ) [NeZero q], 2 ≤ q →
      ∀ (u v : ι → Fin p → ZMod q) (J : ℝ), 1 ≤ J →
      (∀ S : Finset ι, ∑ i ∈ S, ∑ j ∈ S,
        (if i ≠ j then ‖1 - (ZMod.stdAddChar (u i ⬝ᵥ v j) : ℂ)‖ ^ 2 else 0) ≤ J * S.card) →
      ∑ i, ‖1 - (ZMod.stdAddChar (u i ⬝ᵥ v i) : ℂ)‖ ^ 2 ≤ C₀ * J * p * Real.log q)
    (hN : 12 ≤ N) {B R T : ℕ} {wd : ℕ → ℕ} (hw : ∀ r < R, wd r ≤ B)
    (hsum : ∑ r ∈ Finset.range R, wd r = T) {Work : Type} [Fintype Work] [DecidableEq Work]
    (A : BatchAlg (Finset (Fin N)) (CutAnswer N 1) Bool Work B)
    (hA : ∀ (H : UPair (N / 6) → Fin 3) (c : Option (Fin (N / 6))),
      (2 / 3 : ℝ) ≤ A.prob (simpleRead (hardSimple N H c)) wd R c.isSome) :
    (N : ℝ) ≤ (37324800 * C₀) * R * T * (2 * (T : ℝ) + Real.log (2 * (N : ℝ))) *
      Real.log (2 * (N : ℝ)) := by
  have hq2 : 2 ≤ qS N := by
    have : 144 ≤ N * N := Nat.mul_le_mul hN hN
    simp only [qS, one_mul]
    omega
  have hcum : cumW wd R = T := hsum
  set lam := Real.log (2 * (N : ℝ)) with hlam
  have hlam1 : 1 ≤ lam := one_le_log_two_mul hN
  have hlogq0 : 0 ≤ Real.log (qS N : ℕ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ qS N))
  set K : ℝ := C₀ * (2592 * (((2 * T : ℕ) : ℝ) + lam)) * ((2 * ((2 * T) * 3) : ℕ) : ℝ) *
    Real.log (qS N : ℕ) with hK
  have hK0 : 0 ≤ K := by positivity
  have hmain := batch_phase_decision_lower (simpleModel N) gS (sum_normSq_gS hq2)
    (goodSet N (2 * T)) (mass_not_good (by omega) (2 * T)) A wd R hw
    (fun U hU c => by
      obtain ⟨H, rfl⟩ := exists_castH hU
      exact ⟨simpleRead (hardSimple N H c), inPhase_simple H c, hA H c⟩)
    hK0 (fun η z hz z' hz' => by
      rw [hcum] at hz hz'
      exact typical_diameter hC hN (2 * T) η hz hz')
  rw [Fintype.card_fin] at hmain
  have hNle : (N : ℝ) ≤ 12 * ((N / 6 : ℕ) : ℝ) := by
    have : N ≤ 12 * (N / 6) := by omega
    exact_mod_cast this
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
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
  have h2R : (((2 * R : ℕ) : ℝ)) = 2 * (R : ℝ) := by push_cast; ring
  calc (N : ℝ) ≤ 12 * ((N / 6 : ℕ) : ℝ) := hNle
    _ = 300 * (((N / 6 : ℕ) : ℝ) / 25) := by ring
    _ ≤ 300 * (((2 * R : ℕ) : ℝ) * K) := by linarith
    _ ≤ 300 * (2 * (R : ℝ) * (C₀ * (2592 * (2 * (T : ℝ) + lam)) * (12 * (T : ℝ)) * (2 * lam))) := by
        rw [h2R]
        have := mul_le_mul_of_nonneg_left hKle (by positivity : (0 : ℝ) ≤ 2 * (R : ℝ))
        linarith
    _ = (37324800 * C₀) * R * T * (2 * (T : ℝ) + lam) * lam := by ring

/-- The number of batches of positive width is at most the number of queries. -/
theorem batches_le_queries {B R T : ℕ} {wd : ℕ → ℕ} (hwd : ∀ r < R, 1 ≤ wd r ∧ wd r ≤ B)
    (hsum : ∑ r ∈ Finset.range R, wd r = T) : R ≤ T := by
  have : ∑ _r ∈ Finset.range R, 1 ≤ ∑ r ∈ Finset.range R, wd r :=
    Finset.sum_le_sum fun r hr => (hwd r (Finset.mem_range.mp hr)).1
  simpa [hsum] using this

/-- **The batched decision bound `N ≤ D R T² log(2N)`** for all large `N`. -/
theorem batch_decision_bound : ∃ (D : ℝ) (N₁ : ℕ), 0 < D ∧ 12 ≤ N₁ ∧
    (∀ N ≥ N₁, D * Real.log (2 * (N : ℝ)) ^ 4 < N) ∧
    ∀ N ≥ N₁, ∀ (B R T : ℕ) (wd : ℕ → ℕ), (∀ r < R, 1 ≤ wd r ∧ wd r ≤ B) →
      ∑ r ∈ Finset.range R, wd r = T →
    ∀ (Work : Type) [Fintype Work] [DecidableEq Work]
      (A : BatchAlg (Finset (Fin N)) (CutAnswer N 1) Bool Work B),
      (∀ (H : UPair (N / 6) → Fin 3) (c : Option (Fin (N / 6))),
        (2 / 3 : ℝ) ≤ A.prob (simpleRead (hardSimple N H c)) wd R c.isSome) →
      batchedCost D N R T := by
  obtain ⟨C₀, hC₀, hdiag⟩ := diagonal_phase_le
  set D₁ : ℝ := 37324800 * C₀ with hD₁
  have hD₁0 : 0 < D₁ := by positivity
  obtain ⟨N₁, hN₁⟩ := exists_log_four_lt (3 * D₁)
  refine ⟨3 * D₁, max N₁ 12, by positivity, le_max_right _ _,
    fun N hN => hN₁ N (le_trans (le_max_left _ _) hN), ?_⟩
  intro N hN B R T wd hwd hsum Work _ _ A hA
  have hN12 : 12 ≤ N := le_trans (le_max_right _ _) hN
  have hlarge := hN₁ N (le_trans (le_max_left _ _) hN)
  have hcore := batch_decision_core hC₀.le hdiag hN12 (fun r hr => (hwd r hr).2) hsum A hA
  have hRT : (R : ℝ) ≤ T := by exact_mod_cast batches_le_queries hwd hsum
  unfold batchedCost
  set lam := Real.log (2 * (N : ℝ)) with hlam
  have hlam1 : 1 ≤ lam := one_le_log_two_mul hN12
  have hl0 : 0 ≤ lam := by linarith
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  by_cases hTl : (T : ℝ) < lam
  · exfalso
    have h₁ : (R : ℝ) ≤ lam := by linarith
    have h₂ : 2 * (T : ℝ) + lam ≤ 3 * lam := by linarith
    have h₃ : D₁ * R * T * (2 * (T : ℝ) + lam) * lam ≤ D₁ * lam * lam * (3 * lam) * lam := by
      have hTle : (T : ℝ) ≤ lam := hTl.le
      gcongr
    have h₄ : D₁ * lam * lam * (3 * lam) * lam = 3 * D₁ * lam ^ 4 := by ring
    linarith
  · push Not at hTl
    have h₂ : 2 * (T : ℝ) + lam ≤ 3 * (T : ℝ) := by linarith
    calc (N : ℝ) ≤ D₁ * R * T * (2 * (T : ℝ) + lam) * lam := hcore
      _ ≤ D₁ * R * T * (3 * (T : ℝ)) * lam := by gcongr
      _ = 3 * D₁ * R * (T : ℝ) ^ 2 * lam := by ring

/-- Absorbing the further batch of one query. -/
theorem batchedCost_of_succ {D : ℝ} (hD : 0 < D) {R T : ℕ}
    (hlam1 : 1 ≤ Real.log (2 * (N : ℝ))) (hlarge : D * Real.log (2 * (N : ℝ)) ^ 4 < N)
    (hRT : R ≤ T) (hR0 : R = 0 → T = 0) (h : batchedCost D N (R + 1) (T + 1)) :
    batchedCost (8 * D) N R T := by
  unfold batchedCost at h ⊢
  set lam := Real.log (2 * (N : ℝ)) with hlam
  have hl0 : 0 ≤ lam := by linarith
  rcases Nat.eq_zero_or_pos R with rfl | hRpos
  · exfalso
    have hT : T = 0 := hR0 rfl
    subst hT
    norm_num at h
    have hpow : lam ≤ lam ^ 4 := le_self_pow₀ hlam1 (by norm_num)
    have := mul_le_mul_of_nonneg_left hpow hD.le
    linarith
  · have hTpos : 1 ≤ T := le_trans hRpos hRT
    have hRR : (1 : ℝ) ≤ R := by exact_mod_cast hRpos
    have hTT : (1 : ℝ) ≤ T := by exact_mod_cast hTpos
    have h₁ : ((R + 1 : ℕ) : ℝ) ≤ 2 * R := by
      push_cast
      linarith
    have h₂ : ((T + 1 : ℕ) : ℝ) ≤ 2 * T := by
      push_cast
      linarith
    calc (N : ℝ) ≤ D * ((R + 1 : ℕ) : ℝ) * ((T + 1 : ℕ) : ℝ) ^ 2 * lam := h
      _ ≤ D * (2 * R) * (2 * (T : ℝ)) ^ 2 * lam := by gcongr
      _ = 8 * D * R * (T : ℝ) ^ 2 * lam := by ring

/-- **All three batched solver bounds, with a common constant.** -/
theorem batched_simple_solvers : ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ N ≥ N₀,
    batchedRelBound C N (valueGood N) ∧ batchedRelBound C N (shoreGood N) ∧
    batchedRelBound C N (fun (G : ConnectedInput N) (out : Finset (Fin N) × CutAnswer N 1) =>
      WeightedGlobalMinCut.Good (CutQueryComplexity.SimpleGraph.toCapacity G.val) out) := by
  obtain ⟨D, N₁, hD, hN12, hlarge, hdec⟩ := batch_decision_bound
  have hmono : ∀ {N R T : ℕ}, 12 ≤ N → batchedCost D N R T → batchedCost (8 * D) N R T := by
    intro N R T hN h
    unfold batchedCost at h ⊢
    have hlam := one_le_log_two_mul hN
    have hX : 0 ≤ (R : ℝ) * (T : ℝ) ^ 2 * Real.log (2 * (N : ℝ)) := by positivity
    nlinarith
  refine ⟨8 * D, N₁, by positivity, fun N hN => ⟨?_, ?_, ?_⟩⟩
  · intro B R T wd hwd hsum Work _ _ A hA
    have hN12' : 12 ≤ N := le_trans hN12 hN
    have hn : 1 ≤ N / 6 := by omega
    refine hmono hN12' (hdec N hN B R T wd hwd hsum Work (A.relabel (decVal N)) fun H c => ?_)
    have hs : (1 - 1 / 3 : ℝ) ≤ goodProb A.readout (valueGood N (hardInput hn H c))
        (A.state (simpleRead (hardSimple N H c)) wd R) := hA (hardInput hn H c)
    have hle := A.goodProb_le_relabel (decVal N) (simpleRead (hardSimple N H c)) wd R
      (valueGood N (hardInput hn H c)) c.isSome (fun y hy => by
        refine decVal_eq ?_
        have hv : (y.val : ℝ) = (hardValue N c.isSome : ℝ) :=
          (show (y.val : ℝ) = _ from hy).trans (hardInput_mincutValue hn H c)
        exact_mod_cast hv)
    linarith
  · intro B R T wd hwd hsum Work _ _ A hA
    have hN12' : 12 ≤ N := le_trans hN12 hN
    have hn : 1 ≤ N / 6 := by omega
    let dec : Finset (Fin N) → Option (CutAnswer N 1) → Bool := fun _ ans =>
      match ans with
      | some y => decVal N y
      | none => false
    have hw' : ∀ r < R + 1, 1 ≤ postW wd R r ∧ postW wd R r ≤ B + 1 := by
      intro r _
      by_cases h : r < R
      · have := hwd r h
        simp only [postW, h, ite_true]
        omega
      · simp only [postW, h, ite_false]
        omega
    have hs' : ∑ r ∈ Finset.range (R + 1), postW wd R r = T + 1 := by
      rw [sum_postW, hsum]
    have hP := hdec N hN (B + 1) (R + 1) (T + 1) (postW wd R) hw' hs' Work
      (A.postShore id dec R) fun H c => by
        rw [BatchAlg.postShore_prob A id dec (fun r hr => (hwd r hr).2)]
        have hs : (1 - 1 / 3 : ℝ) ≤ goodProb A.readout (shoreGood N (hardInput hn H c))
            (A.state (simpleRead (hardSimple N H c)) wd R) := hA (hardInput hn H c)
        rw [goodProb_eq_sum_ite] at hs
        have hs2 : (2 / 3 : ℝ) ≤ ∑ h, if shoreGood N (hardInput hn H c) (A.readout h) then
            Complex.normSq (A.state (simpleRead (hardSimple N H c)) wd R h) else 0 := by
          linarith
        refine hs2.trans (Finset.sum_le_sum fun p _ => ?_)
        by_cases hp : shoreGood N (hardInput hn H c) (A.readout p)
        · have hval : (simpleRead (hardSimple N H c) (A.readout p)).val =
              hardValue N c.isSome := by
            rw [simpleRead_val]
            exact hardInput_isMinCut_value hn H c hp
          have hd : dec (A.readout p)
              (some (simpleRead (hardSimple N H c) (id (A.readout p)))) = c.isSome :=
            decVal_eq hval
          simp only [hp, ite_true, hd, le_refl]
        · simp only [hp, ite_false]
          split_ifs
          · exact Complex.normSq_nonneg _
          · exact le_rfl
    have hRT : R ≤ T := batches_le_queries hwd hsum
    have hR0 : R = 0 → T = 0 := by
      rintro rfl
      simpa using hsum.symm
    exact batchedCost_of_succ hD (one_le_log_two_mul hN12') (hlarge N hN) hRT hR0 hP
  · intro B R T wd hwd hsum Work _ _ A hA
    have hN12' : 12 ≤ N := le_trans hN12 hN
    have hn : 1 ≤ N / 6 := by omega
    refine hmono hN12' (hdec N hN B R T wd hwd hsum Work
      (A.relabel fun out => decVal N out.2) fun H c => ?_)
    have hs : (1 - 1 / 3 : ℝ) ≤ goodProb A.readout
        (WeightedGlobalMinCut.Good (CutQueryComplexity.SimpleGraph.toCapacity
          (hardInput hn H c).val))
        (A.state (simpleRead (hardSimple N H c)) wd R) := hA (hardInput hn H c)
    have hle := A.goodProb_le_relabel (fun out => decVal N out.2)
      (simpleRead (hardSimple N H c)) wd R
      (WeightedGlobalMinCut.Good (CutQueryComplexity.SimpleGraph.toCapacity
        (hardInput hn H c).val)) c.isSome (fun out hout => by
        refine decVal_eq ?_
        rw [hout.2]
        exact hardInput_isMinCut_value hn H c hout.1)
    linarith

/-- **The batched lower bound for simple global minimum cut.** There are universal `C > 0` and `N₀`
such that for all `N ≥ N₀`, every native batched quantum algorithm with any finite workspace that
finds, with error at most `1/3` on every connected simple graph on `N` vertices, the exact minimum
cut value, or a minimum-cut shore, using `T` queries in `R` batches of positive widths, has
`N ≤ C R T² log(2N)`. -/
theorem simpleGlobalMinCut_batched_lower : BatchedSimpleTarget := by
  obtain ⟨C, N₀, hC, h⟩ := batched_simple_solvers
  exact ⟨C, N₀, hC, fun N hN => ⟨(h N hN).1, (h N hN).2.1⟩⟩

/-- The same bound for the relation `Good` of the upper bound (a minimum shore and its exact value),
at capacity `1`, on connected simple graphs. -/
theorem simpleGood_batched_lower : ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ N ≥ N₀,
    batchedRelBound C N (fun (G : ConnectedInput N) (out : Finset (Fin N) × CutAnswer N 1) =>
      WeightedGlobalMinCut.Good (CutQueryComplexity.SimpleGraph.toCapacity G.val) out) := by
  obtain ⟨C, N₀, hC, h⟩ := batched_simple_solvers
  exact ⟨C, N₀, hC, fun N hN => (h N hN).2.2⟩

end

end CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower

#print axioms CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower.simpleGlobalMinCut_batched_lower
#print axioms CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower.simpleGood_batched_lower
