import CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower.BatchOracle

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! # The decision bound for batched algorithms

`batch_phase_decision_lower` is the batched form of the generic decision bound: for a unit amplitude
`g` on the torus and a set `G` missing at most `10⁻⁴` of the squared mass of its transform, a Boolean
batched algorithm that succeeds on the value tables of all inputs in the support of `g`, with `K` an
upper bound on the **squared** diagonal diameter of the elementary histories of length
`2 Σ_{r<R} wd r`, has `|ι| / 25 ≤ 2 R K`.

The success guarantee is used only on the support of `g`. The truncated start is compared to the
legal purification in norm, and the comparison multipliers act only on the torus register, which the
measurement does not touch (`measured_sep`).
-/

open scoped Matrix
open QuantumQueryComplexity

namespace CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower

noncomputable section
open scoped Classical

section Measure

variable {𝕋 X : Type} [Fintype 𝕋] [Fintype X] [DecidableEq X]
  (V : Matrix X X ℂ) (rd : X → Bool)

/-- The part of a state on `𝕋 × X` that a readout `rd` in the basis `V` announces as `true`. -/
def measR (Φ : 𝕋 → X → ℂ) : 𝕋 × X → ℂ :=
  fun x => if rd x.2 = true then (V *ᵥ Φ x.1) x.2 else 0

theorem qNormSq_measR (Φ : 𝕋 → X → ℂ) :
    qNormSq (measR V rd Φ) = ∑ η, qProb rd (V *ᵥ Φ η) true := by
  rw [qNormSq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [qProb]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [measR]
  split_ifs <;> simp

theorem measR_add (Φ Φ' : 𝕋 → X → ℂ) :
    measR V rd (Φ + Φ') = measR V rd Φ + measR V rd Φ' := by
  funext x
  simp only [measR, Pi.add_apply, Matrix.mulVec_add]
  split_ifs <;> simp

theorem qNormSq_measR_le (hV : V ∈ Matrix.unitaryGroup X ℂ) (Φ : 𝕋 → X → ℂ) :
    qNormSq (measR V rd Φ) ≤ ∑ η, qNormSq (Φ η) := by
  rw [qNormSq_measR]
  refine Finset.sum_le_sum fun η _ => ?_
  rw [← qNormSq_mulVec hV (Φ η)]
  refine Finset.sum_le_sum fun p _ => ?_
  split_ifs
  · exact le_rfl
  · exact Complex.normSq_nonneg _

theorem measR_contract (c : 𝕋 → ℂ) (hc : ∀ η, ‖c η‖ ≤ 1) (Φ : 𝕋 → X → ℂ) :
    qNormSq (measR V rd fun η => c η • Φ η) ≤ qNormSq (measR V rd Φ) := by
  refine Finset.sum_le_sum fun x _ => ?_
  have e : measR V rd (fun η => c η • Φ η) x = c x.1 * measR V rd Φ x := by
    simp only [measR, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [e, Complex.normSq_mul]
  have h₁ : Complex.normSq (c x.1) ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    have := hc x.1
    have h0 := norm_nonneg (c x.1)
    nlinarith
  have h₂ := Complex.normSq_nonneg (measR V rd Φ x)
  nlinarith

/-- **The final measurement separates a marked state from a multiple of the unmarked one.** If the
truncated states `Rtm`, `Rtn` are within `10⁻⁴` in squared norm of states measured `true` with
probability at least `2/3` and at most `1/3`, then `Rtm - c · Rtn` has squared norm at least `1/25`,
for every multiplier `c` of modulus at most one on `𝕋`. -/
theorem measured_sep (hV : V ∈ Matrix.unitaryGroup X ℂ) (Rm Rn Rtm Rtn : 𝕋 → X → ℂ) (c : 𝕋 → ℂ)
    (hc : ∀ η, ‖c η‖ ≤ 1)
    (hΔ₁ : ∑ η, qNormSq ((Rm - Rtm) η) ≤ 1 / 10000)
    (hΔ₂ : ∑ η, qNormSq ((Rtn - Rn) η) ≤ 1 / 10000)
    (hmarked : (2 / 3 : ℝ) ≤ ∑ η, qProb rd (V *ᵥ Rm η) true)
    (hunmarked : ∑ η, qProb rd (V *ᵥ Rn η) true ≤ 1 / 3) :
    (1 / 25 : ℝ) ≤ ∑ η, qNormSq (Rtm η - c η • Rtn η) := by
  rw [← qNormSq_measR] at hmarked hunmarked
  set E : 𝕋 → X → ℂ := fun η => Rtm η - c η • Rtn η with hE
  set Cn : 𝕋 → X → ℂ := fun η => c η • Rtn η with hCn
  have hdecomp : E + Cn + (Rm - Rtm) = Rm := by
    funext η x
    simp [hE, hCn]
  have hmv : measR V rd Rm = measR V rd E + measR V rd Cn + measR V rd (Rm - Rtm) := by
    rw [← measR_add, ← measR_add, hdecomp]
  have hsqrtle : ∀ {x : ℝ}, x ≤ 1 / 10000 → Real.sqrt x ≤ 1 / 100 := by
    intro x hx
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    calc x ≤ 1 / 10000 := hx
      _ = (1 / 100) ^ 2 := by norm_num
  have h₁ : Real.sqrt (qNormSq (measR V rd Rm)) ≤
      Real.sqrt (qNormSq (measR V rd E)) + Real.sqrt (qNormSq (measR V rd Cn)) +
        Real.sqrt (qNormSq (measR V rd (Rm - Rtm))) := by
    rw [hmv]
    calc Real.sqrt (qNormSq (measR V rd E + measR V rd Cn + measR V rd (Rm - Rtm)))
        ≤ Real.sqrt (qNormSq (measR V rd E + measR V rd Cn)) +
            Real.sqrt (qNormSq (measR V rd (Rm - Rtm))) := sqrt_qNormSq_add_le _ _
      _ ≤ _ := by
          have := sqrt_qNormSq_add_le (measR V rd E) (measR V rd Cn)
          linarith
  have h₂ : Real.sqrt (qNormSq (measR V rd E)) ≤ Real.sqrt (∑ η, qNormSq (E η)) :=
    Real.sqrt_le_sqrt (qNormSq_measR_le V rd hV E)
  have h₃ : Real.sqrt (qNormSq (measR V rd Cn)) ≤ Real.sqrt (qNormSq (measR V rd Rtn)) :=
    Real.sqrt_le_sqrt (measR_contract V rd c hc Rtn)
  have h₄ : Real.sqrt (qNormSq (measR V rd Rtn)) ≤
      Real.sqrt (qNormSq (measR V rd Rn)) + Real.sqrt (qNormSq (measR V rd (Rtn - Rn))) := by
    have e : measR V rd Rtn = measR V rd Rn + measR V rd (Rtn - Rn) := by
      rw [← measR_add]
      congr 1
      abel
    rw [e]
    exact sqrt_qNormSq_add_le _ _
  have h₅ : Real.sqrt (qNormSq (measR V rd Rn)) ≤ 0.58 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, hunmarked.trans (by norm_num)⟩
  have h₆ : Real.sqrt (qNormSq (measR V rd (Rtn - Rn))) ≤ 1 / 100 :=
    hsqrtle ((qNormSq_measR_le V rd hV _).trans hΔ₂)
  have h₇ : Real.sqrt (qNormSq (measR V rd (Rm - Rtm))) ≤ 1 / 100 :=
    hsqrtle ((qNormSq_measR_le V rd hV _).trans hΔ₁)
  have h₈ : (0.81 : ℝ) ≤ Real.sqrt (qNormSq (measR V rd Rm)) :=
    Real.le_sqrt_of_sq_le (le_trans (by norm_num) hmarked)
  set Y := Real.sqrt (∑ η, qNormSq (E η)) with hY
  have hYlow : (0.21 : ℝ) ≤ Y := by linarith
  have hYsq : Y ^ 2 = ∑ η, qNormSq (E η) :=
    Real.sq_sqrt (Finset.sum_nonneg fun η _ => qNormSq_nonneg' _)
  change (1 / 25 : ℝ) ≤ ∑ η, qNormSq (E η)
  rw [← hYsq]
  nlinarith

end Measure

section Decision

variable {I Work : Type} [Fintype I] [DecidableEq I] [Fintype Work] [DecidableEq Work]
  {q B : ℕ} [NeZero q]

/-- The measured mass of the batched run is the average of the measured mass on each input. -/
theorem meas_bRun {κ ι : Type} [Fintype κ] [DecidableEq κ]
    (D : PhaseModel (κ → ZMod q) (Option I × ZMod q) ι) (M : BatchAlg I (Fin q) Bool Work B)
    (wd : ℕ → ℕ) (g : (κ → ZMod q) → ℂ) (φ₀ : BBasis I (Fin q) Work B → ℂ) (c : Option ι)
    (k : ℕ) :
    ∑ η, qProb M.readout ((bF : Matrix (BBasis I (Fin q) Work B) _ ℂ)ᴴ *ᵥ
        D.bRun (compGateB M wd) (compW wd) (compLabB wd) c (fun ξ x => torusF g ξ * φ₀ x) k η)
        true =
      ∑ U, Complex.normSq (g U) * qProb M.readout ((bF : Matrix (BBasis I (Fin q) Work B) _ ℂ)ᴴ *ᵥ
        physB D (compGateB M wd) (compW wd) (compLabB wd) φ₀ U c k) true := by
  set Y : (κ → ZMod q) → BBasis I (Fin q) Work B → ℂ := fun U =>
    (bF : Matrix (BBasis I (Fin q) Work B) _ ℂ)ᴴ *ᵥ
      physB D (compGateB M wd) (compW wd) (compLabB wd) φ₀ U c k with hY
  have hpt : ∀ η p, ((bF : Matrix (BBasis I (Fin q) Work B) _ ℂ)ᴴ *ᵥ
      D.bRun (compGateB M wd) (compW wd) (compLabB wd) c (fun ξ x => torusF g ξ * φ₀ x) k η) p =
        torusF (fun U => g U * Y U p) η := by
    intro η p
    have hrun : D.bRun (compGateB M wd) (compW wd) (compLabB wd) c
        (fun ξ x => torusF g ξ * φ₀ x) k η =
        fun r => torusF
          (fun U => g U * physB D (compGateB M wd) (compW wd) (compLabB wd) φ₀ U c k r) η := by
      funext r
      exact (batch_transfer D _ _ _ φ₀ g c k η r).symm
    rw [hrun, torusF_mulVec]
    congr 1
    funext U
    have e : (fun r => g U * physB D (compGateB M wd) (compW wd) (compLabB wd) φ₀ U c k r) =
        g U • physB D (compGateB M wd) (compW wd) (compLabB wd) φ₀ U c k := rfl
    rw [e, Matrix.mulVec_smul]
    rfl
  simp only [qProb, hpt, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun U p => Complex.normSq (g U) *
      (if M.readout p = true then Complex.normSq (Y U p) else 0))]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : M.readout p = true
  · simp only [hp, ite_true]
    rw [torusF_parseval]
    exact Finset.sum_congr rfl fun U _ => Complex.normSq_mul _ _
  · simp [hp]

/-- **The batched decision bound.** Let `g` be a unit amplitude on the torus and let `G` miss at
most `10⁻⁴` of the squared mass of its transform. If on every input in the support of `g` and for
every mark `c`, the phases are those of a value table on which the Boolean batched algorithm outputs
`c.isSome` with probability at least `2/3` after `R` batches of widths `wd r ≤ B`, and the mark-phase
vectors of all elementary histories of length `2 Σ_{r<R} wd r` compatible with one point have squared
diameter at most `K`, then `|ι| / 25 ≤ 2 R K`. -/
theorem batch_phase_decision_lower {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    (D : PhaseModel (κ → ZMod q) (Option I × ZMod q) ι)
    (g : (κ → ZMod q) → ℂ) (hg : ∑ U, Complex.normSq (g U) = 1) (G : Set (κ → ZMod q))
    (hbad : ∑ η ∈ Finset.univ.filter (fun η => η ∉ G), Complex.normSq (torusF g η) ≤ 1 / 10000)
    (M : BatchAlg I (Fin q) Bool Work B) (wd : ℕ → ℕ) (R : ℕ) (hw : ∀ r < R, wd r ≤ B)
    (htbl : ∀ U, g U ≠ 0 → ∀ c : Option ι, ∃ a : I → Fin q,
      (∀ l, inPhase D U c l = phaseOf a l) ∧ (2 / 3 : ℝ) ≤ M.prob a wd R c.isSome)
    {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ η, ∀ z ∈ D.reach G (2 * cumW wd R) η, ∀ z' ∈ D.reach G (2 * cumW wd R) η,
      qNormSq (z - z') ≤ K) :
    (Fintype.card ι : ℝ) / 25 ≤ ((2 * R : ℕ) : ℝ) * K := by
  set gh := torusF g with hgh
  have hmass : ∑ η, Complex.normSq (gh η) = 1 := by
    rw [hgh, torusF_parseval, hg]
  set φ₀ : BBasis I (Fin q) Work B → ℂ := compInitB M with hφ₀
  have hφ : qNormSq φ₀ = 1 := isQState_compInitB M
  set ψ₀ : (κ → ZMod q) → BBasis I (Fin q) Work B → ℂ := fun η x => gh η * φ₀ x with hψ₀
  set ψt : (κ → ZMod q) → BBasis I (Fin q) Work B → ℂ := fun η x =>
    if η ∈ G then ψ₀ η x else 0 with hψt
  have hψ₀norm : ∀ η, qNormSq (ψ₀ η) = Complex.normSq (gh η) := by
    intro η
    simp only [qNormSq, hψ₀, Complex.normSq_mul, ← Finset.mul_sum]
    have : ∑ x, Complex.normSq (φ₀ x) = 1 := hφ
    rw [this, mul_one]
  have hsupp : ∀ η, η ∉ G → ψt η = 0 := by
    intro η hη
    funext x
    simp [hψt, hη]
  have hψtsum : ∑ η, qNormSq (ψt η) ≤ 1 := by
    rw [← hmass]
    refine Finset.sum_le_sum fun η _ => ?_
    by_cases h : η ∈ G
    · have : ψt η = ψ₀ η := by
        funext x
        simp [hψt, h]
      rw [this, hψ₀norm]
    · rw [hsupp η h]
      simpa [qNormSq] using Complex.normSq_nonneg _
  have hdiff : ∀ η, qNormSq ((ψ₀ - ψt) η) = if η ∉ G then Complex.normSq (gh η) else 0 := by
    intro η
    by_cases h : η ∈ G
    · have : (ψ₀ - ψt) η = 0 := by
        funext x
        simp [hψt, h]
      rw [this]
      simp [qNormSq, h]
    · have : (ψ₀ - ψt) η = ψ₀ η := by
        funext x
        simp [hψt, h]
      rw [this, hψ₀norm]
      simp [h]
  have hdiff' : ∀ η, qNormSq ((ψt - ψ₀) η) = qNormSq ((ψ₀ - ψt) η) := by
    intro η
    simp only [qNormSq, Pi.sub_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Complex.normSq_neg]
    simp
  have hdiffsum : ∑ η, qNormSq ((ψ₀ - ψt) η) ≤ 1 / 10000 := by
    simp only [hdiff]
    rw [← Finset.sum_filter]
    exact hbad
  have hdiffsum' : ∑ η, qNormSq ((ψt - ψ₀) η) ≤ 1 / 10000 := by
    simp only [hdiff']
    exact hdiffsum
  set gate := compGateB M wd with hgate
  have hU : ∀ k, gate k ∈ Matrix.unitaryGroup (BBasis I (Fin q) Work B) ℂ := compGateB_mem M wd
  set Rr : Option ι → (κ → ZMod q) → BBasis I (Fin q) Work B → ℂ :=
    fun c => D.bRun gate (compW wd) (compLabB wd) c ψ₀ (2 * R) with hRr
  set Rt : Option ι → (κ → ZMod q) → BBasis I (Fin q) Work B → ℂ :=
    fun c => D.bRun gate (compW wd) (compLabB wd) c ψt (2 * R) with hRt
  have hΔ₁ : ∀ c, ∑ η, qNormSq ((Rr c - Rt c) η) ≤ 1 / 10000 := by
    intro c
    have e : Rr c - Rt c = D.bRun gate (compW wd) (compLabB wd) c (ψ₀ - ψt) (2 * R) :=
      (PhaseModel.bRun_sub D gate _ _ c ψ₀ ψt (2 * R)).symm
    rw [e, D.sum_qNormSq_bRun gate _ _ hU]
    exact hdiffsum
  have hΔ₂ : ∀ c, ∑ η, qNormSq ((Rt c - Rr c) η) ≤ 1 / 10000 := by
    intro c
    have e : Rt c - Rr c = D.bRun gate (compW wd) (compLabB wd) c (ψt - ψ₀) (2 * R) :=
      (PhaseModel.bRun_sub D gate _ _ c ψt ψ₀ (2 * R)).symm
    rw [e, D.sum_qNormSq_bRun gate _ _ hU]
    exact hdiffsum'
  have hmeas : ∀ c, ∑ η, qProb M.readout
      ((bF : Matrix (BBasis I (Fin q) Work B) _ ℂ)ᴴ *ᵥ Rr c η) true =
        ∑ U, Complex.normSq (g U) * qProb M.readout
          ((bF : Matrix (BBasis I (Fin q) Work B) _ ℂ)ᴴ *ᵥ
            physB D gate (compW wd) (compLabB wd) φ₀ U c (2 * R)) true :=
    fun c => meas_bRun D M wd g φ₀ c (2 * R)
  have hstate : ∀ (c : Option ι) (U : κ → ZMod q), g U ≠ 0 → ∃ a : I → Fin q,
      (bF : Matrix (BBasis I (Fin q) Work B) _ ℂ)ᴴ *ᵥ
        physB D gate (compW wd) (compLabB wd) φ₀ U c (2 * R) = M.state a wd R ∧
        (2 / 3 : ℝ) ≤ M.prob a wd R c.isSome := by
    intro c U hgU
    obtain ⟨a, hph, hp⟩ := htbl U hgU c
    refine ⟨a, ?_, hp⟩
    rw [physB_even D M wd U c a hph R hw, Matrix.mulVec_mulVec, conj_mul_bF, Matrix.one_mulVec]
  have hmarked : ∀ i, (2 / 3 : ℝ) ≤ ∑ η, qProb M.readout
      ((bF : Matrix (BBasis I (Fin q) Work B) _ ℂ)ᴴ *ᵥ Rr (some i) η) true := by
    intro i
    rw [hmeas]
    calc (2 / 3 : ℝ) = ∑ U, Complex.normSq (g U) * (2 / 3) := by
          rw [← Finset.sum_mul, hg, one_mul]
      _ ≤ _ := by
          refine Finset.sum_le_sum fun U _ => ?_
          by_cases hgU : g U = 0
          · simp [hgU]
          · obtain ⟨a, hu, hp⟩ := hstate (some i) U hgU
            rw [hu]
            exact mul_le_mul_of_nonneg_left hp (Complex.normSq_nonneg _)
  have hunmarked : ∑ η, qProb M.readout
      ((bF : Matrix (BBasis I (Fin q) Work B) _ ℂ)ᴴ *ᵥ Rr none η) true ≤ 1 / 3 := by
    rw [hmeas]
    calc ∑ U, Complex.normSq (g U) * qProb M.readout
          ((bF : Matrix (BBasis I (Fin q) Work B) _ ℂ)ᴴ *ᵥ
            physB D gate (compW wd) (compLabB wd) φ₀ U none (2 * R)) true
        ≤ ∑ U, Complex.normSq (g U) * (1 / 3) := by
          refine Finset.sum_le_sum fun U _ => ?_
          by_cases hgU : g U = 0
          · simp [hgU]
          · obtain ⟨a, hu, hp⟩ := hstate none U hgU
            rw [hu]
            refine mul_le_mul_of_nonneg_left ?_ (Complex.normSq_nonneg _)
            have hfalse : (2 / 3 : ℝ) ≤ qProb M.readout (M.state a wd R) false := hp
            have hunit : qNormSq (M.state a wd R) = 1 := M.state_isQState _ _ _
            have hsum : qProb M.readout (M.state a wd R) true +
                qProb M.readout (M.state a wd R) false = qNormSq (M.state a wd R) := by
              simp only [qProb, qNormSq, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun p _ => ?_
              cases M.readout p <;> simp
            linarith
      _ = 1 / 3 := by rw [← Finset.sum_mul, hg, one_mul]
  have hK' : ∀ η, ∀ z ∈ D.reach G (cumW (compW wd) (2 * R)) η,
      ∀ z' ∈ D.reach G (cumW (compW wd) (2 * R)) η, qNormSq (z - z') ≤ K := by
    rw [cumW_compW]
    exact hK
  obtain ⟨c, hc, hhyb⟩ := batch_hybrid D gate (compW wd) (compLabB wd) G ψt hU hsupp (2 * R) K hK'
  have hsep : ∀ i, (1 / 25 : ℝ) ≤ ∑ η, qNormSq (Rt (some i) η - c η i • Rt none η) := fun i =>
    measured_sep _ M.readout bF_conj_mem (Rr (some i)) (Rr none) (Rt (some i)) (Rt none)
      (fun η => c η i) (fun η => hc η i) (hΔ₁ (some i)) (hΔ₂ none) (hmarked i) hunmarked
  have hlower : (Fintype.card ι : ℝ) / 25 ≤
      ∑ i, ∑ η, qNormSq (Rt (some i) η - c η i • Rt none η) := by
    calc (Fintype.card ι : ℝ) / 25 = ∑ _i : ι, (1 / 25 : ℝ) := by
          simp [Finset.card_univ]
          ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => hsep i
  have hR0 : (0 : ℝ) ≤ ((2 * R : ℕ) : ℝ) := Nat.cast_nonneg _
  calc (Fintype.card ι : ℝ) / 25
      ≤ ∑ i, ∑ η, qNormSq (Rt (some i) η - c η i • Rt none η) := hlower
    _ ≤ ((2 * R : ℕ) : ℝ) * K * ∑ η, qNormSq (ψt η) := hhyb
    _ ≤ ((2 * R : ℕ) : ℝ) * K * 1 :=
        mul_le_mul_of_nonneg_left hψtsum (mul_nonneg hR0 hK0)
    _ = ((2 * R : ℕ) : ℝ) * K := mul_one _

end Decision

end

end CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower
