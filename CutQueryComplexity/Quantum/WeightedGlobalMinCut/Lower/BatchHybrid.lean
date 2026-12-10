import CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower.ConvexHybrid

set_option autoImplicit false

/-! # The convex-hull hybrid for batched queries

A batch of width `w` is one step whose label is a `w`-tuple of labels of a `PhaseModel` `D`: it
translates by the sum of their shifts and multiplies by the product of their phases
(`PhaseModel.batchOf`). `bRun` runs such steps, of widths `wd 0, wd 1, …`, between arbitrary gates.

The centers are still those of `convex_hybrid`, the minimum-norm points of the hulls of the
**elementary** histories `D.reach G n η`, now read at the cumulative widths `n = cumW wd k`.
Appending a `w`-tuple maps the hull at time `n` into the hull at time `n + w` (`mem_reach_add`), so
the **squared distance** from the phase-transported old center to the new center is at most the drop
of the squared norm of the center (`pt_step_batch`). The potential therefore telescopes over the `R`
batches.

`batch_hybrid`: if the elementary histories of length `Σ_{r<R} wd r` reaching any one point have
squared diagonal diameter at most `K`, then `Σ_i ‖Ψ^{(i)}_R - c(·)_i Ψ_R‖² ≤ R K ‖ψ₀‖²`. The factor
is the number of **batches**.
-/

open scoped Matrix
open QuantumQueryComplexity

namespace CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower

noncomputable section
open scoped Classical

/-- The cumulative width of the first `k` batches. -/
def cumW (wd : ℕ → ℕ) (k : ℕ) : ℕ := ∑ r ∈ Finset.range k, wd r

theorem cumW_succ (wd : ℕ → ℕ) (k : ℕ) : cumW wd (k + 1) = cumW wd k + wd k :=
  Finset.sum_range_succ _ _

namespace PhaseModel

variable {𝕋 Lab ι X : Type} [AddCommGroup 𝕋]

/-- **A batch as one step.** A `w`-tuple of labels translates by the sum of the shifts and
multiplies by the product of the phases. -/
def batchOf (D : PhaseModel 𝕋 Lab ι) (w : ℕ) : PhaseModel 𝕋 (Fin w → Lab) ι where
  shift l := ∑ j, D.shift (l j)
  base l := ∏ j, D.base (l j)
  mark l i := ∏ j, D.mark (l j) i
  norm_base l := by simp [norm_prod, D.norm_base]
  norm_mark l i := by simp [norm_prod, D.norm_mark]

/-- The phase of a batch is the product of the phases of its labels. -/
theorem batchOf_phase (D : PhaseModel 𝕋 Lab ι) {w : ℕ} (l : Fin w → Lab) (c : Option ι) :
    (D.batchOf w).phase l c = ∏ j, D.phase (l j) c := by
  cases c with
  | none => rfl
  | some i =>
      simp only [phase, batchOf, Finset.prod_mul_distrib]

/-- Appending a `w`-tuple to a history of length `n` gives a history of length `n + w`. -/
theorem mem_reach_add (D : PhaseModel 𝕋 Lab ι) (G : Set 𝕋) {n : ℕ} {η : 𝕋} {z : ι → ℂ}
    (hz : z ∈ D.reach G n η) {w : ℕ} (l : Fin w → Lab) :
    (fun i => (D.batchOf w).mark l i * z i) ∈
      D.reach G (n + w) (η + (D.batchOf w).shift l) := by
  induction w with
  | zero =>
      have e : (fun i => (D.batchOf 0).mark l i * z i) = z := by
        funext i
        simp [batchOf]
      have e' : η + (D.batchOf 0).shift l = η := by simp [batchOf]
      rw [e, e']
      exact hz
  | succ w ih =>
      have hi := ih (fun j => l j.castSucc)
      have e : η + (D.batchOf (w + 1)).shift l - D.shift (l (Fin.last w)) =
          η + (D.batchOf w).shift (fun j => l j.castSucc) := by
        simp only [batchOf, Fin.sum_univ_castSucc]
        abel
      refine Set.mem_iUnion.mpr ⟨l (Fin.last w),
        (fun i => (D.batchOf w).mark (fun j => l j.castSucc) i * z i), ?_, ?_⟩
      · change _ ∈ D.reach G (n + w) _
        rw [e]
        exact hi
      · funext i
        simp only [batchOf, Fin.prod_univ_castSucc]
        ring

variable [Fintype Lab] [Fintype ι]

/-- **Appending a batch** maps the hull at time `n` into the hull at time `n + w`. -/
theorem mark_mul_pt_mem_batch (D : PhaseModel 𝕋 Lab ι) {G : Set 𝕋} {n : ℕ} {η : 𝕋}
    (h : (D.reach G n η).Nonempty) {w : ℕ} (l : Fin w → Lab) :
    (fun i => (D.batchOf w).mark l i * D.pt G n η i) ∈
      convexHull ℝ (D.reach G (n + w) (η + (D.batchOf w).shift l)) := by
  have hlin : IsLinearMap ℝ (fun (z : ι → ℂ) (i : ι) => (D.batchOf w).mark l i * z i) :=
    ⟨fun x y => by funext i; simp [mul_add],
     fun a x => by funext i; simp [mul_left_comm]⟩
  have hconv := (convex_convexHull ℝ
    (D.reach G (n + w) (η + (D.batchOf w).shift l))).is_linear_preimage hlin
  refine convexHull_min (fun z hz => ?_) hconv (D.pt_mem h)
  exact subset_convexHull ℝ _ (D.mem_reach_add G hz l)

/-- **The squared movement of the center across one batch is at most the drop of its squared
norm.** -/
theorem pt_step_batch (D : PhaseModel 𝕋 Lab ι) {G : Set 𝕋} {n : ℕ} {η : 𝕋}
    (h : (D.reach G n η).Nonempty) {w : ℕ} (l : Fin w → Lab) :
    qNormSq ((fun i => (D.batchOf w).mark l i * D.pt G n η i) -
        D.pt G (n + w) (η + (D.batchOf w).shift l)) ≤
      qNormSq (D.pt G n η) - qNormSq (D.pt G (n + w) (η + (D.batchOf w).shift l)) := by
  have hne : (D.reach G (n + w) (η + (D.batchOf w).shift l)).Nonempty := by
    obtain ⟨z, hz⟩ := h
    exact ⟨_, D.mem_reach_add G hz l⟩
  have := D.pt_var hne (D.mark_mul_pt_mem_batch h l)
  rwa [(D.batchOf w).qNormSq_mark_mul] at this

variable [Fintype 𝕋] [Fintype X] [DecidableEq X] (D : PhaseModel 𝕋 Lab ι)

/-- The state after `k` batches of widths `wd`, each followed by a gate on `X`. -/
def bRun (gate : ℕ → Matrix X X ℂ) (wd : ℕ → ℕ) (lab : ∀ k, X → Fin (wd k) → Lab)
    (c : Option ι) (ψ₀ : 𝕋 → X → ℂ) : ℕ → 𝕋 → X → ℂ
  | 0 => ψ₀
  | k + 1 => fun η => gate k *ᵥ (D.batchOf (wd k)).query (lab k) c (bRun gate wd lab c ψ₀ k) η

variable (gate : ℕ → Matrix X X ℂ) (wd : ℕ → ℕ) (lab : ∀ k, X → Fin (wd k) → Lab)

omit [Fintype Lab] [Fintype ι] in
/-- Batches and gates preserve the squared norm. -/
theorem sum_qNormSq_bRun (hgate : ∀ k, gate k ∈ Matrix.unitaryGroup X ℂ) (c : Option ι)
    (ψ₀ : 𝕋 → X → ℂ) (k : ℕ) :
    ∑ η, qNormSq (D.bRun gate wd lab c ψ₀ k η) = ∑ η, qNormSq (ψ₀ η) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [← ih]
      have h := (D.batchOf (wd k)).sum_weight_query (fun _ => 1) (lab k) c
        (D.bRun gate wd lab c ψ₀ k)
      simp only [one_mul] at h
      calc ∑ η, qNormSq (D.bRun gate wd lab c ψ₀ (k + 1) η)
          = ∑ η, qNormSq ((D.batchOf (wd k)).query (lab k) c (D.bRun gate wd lab c ψ₀ k) η) :=
            Finset.sum_congr rfl fun η _ => qNormSq_mulVec (hgate k) _
        _ = ∑ η, qNormSq (D.bRun gate wd lab c ψ₀ k η) := by
            rw [h]
            rfl

omit [Fintype 𝕋] [Fintype Lab] [Fintype ι] [DecidableEq X] in
/-- The unmarked state vanishes where no elementary history is compatible. -/
theorem bRun_none_eq_zero {G : Set 𝕋} {ψ₀ : 𝕋 → X → ℂ} (hψ₀ : ∀ η, η ∉ G → ψ₀ η = 0) (k : ℕ)
    (η : 𝕋) (h : ¬ (D.reach G (cumW wd k) η).Nonempty) : D.bRun gate wd lab none ψ₀ k η = 0 := by
  induction k generalizing η with
  | zero =>
      refine hψ₀ η fun hη => h ⟨1, hη, rfl⟩
  | succ k ih =>
      have hq : (D.batchOf (wd k)).query (lab k) none (D.bRun gate wd lab none ψ₀ k) η = 0 := by
        funext p
        have hempty : ¬ (D.reach G (cumW wd k) (η - (D.batchOf (wd k)).shift (lab k p))).Nonempty := by
          rintro ⟨z, hz⟩
          apply h
          rw [cumW_succ]
          have hm := D.mem_reach_add G hz (lab k p)
          rw [sub_add_cancel] at hm
          exact ⟨_, hm⟩
        simp [query, ih _ hempty]
      simp only [bRun, hq, Matrix.mulVec_zero]

variable (G : Set 𝕋) (ψ₀ : 𝕋 → X → ℂ)

/-- The potential `Φ_k = Σ_η ‖c(η)‖² ‖Ψ_k(η)‖²` of the unmarked state, with the centers of the
elementary histories of length `cumW wd k`. -/
def bPotential (k : ℕ) : ℝ :=
  ∑ η, qNormSq (D.pt G (cumW wd k) η) * qNormSq (D.bRun gate wd lab none ψ₀ k η)

/-- The error of the marked states against the center times the unmarked one, as one vector. -/
def bErrVec (k : ℕ) : ι × 𝕋 × X → ℂ := fun x =>
  D.bRun gate wd lab (some x.1) ψ₀ k x.2.1 x.2.2 -
    D.pt G (cumW wd k) x.2.1 x.1 * D.bRun gate wd lab none ψ₀ k x.2.1 x.2.2

/-- **One batch of the hybrid.** The potential does not increase, and its drop pays for the growth
of the error. -/
theorem bErrVec_step (hgate : ∀ k, gate k ∈ Matrix.unitaryGroup X ℂ)
    (hψ₀ : ∀ η, η ∉ G → ψ₀ η = 0) (k : ℕ) :
    0 ≤ D.bPotential gate wd lab G ψ₀ k - D.bPotential gate wd lab G ψ₀ (k + 1) ∧
    Real.sqrt (qNormSq (D.bErrVec gate wd lab G ψ₀ (k + 1))) ≤
      Real.sqrt (qNormSq (D.bErrVec gate wd lab G ψ₀ k)) +
        Real.sqrt (D.bPotential gate wd lab G ψ₀ k - D.bPotential gate wd lab G ψ₀ (k + 1)) := by
  set Ψ := D.bRun gate wd lab none ψ₀ k with hΨ
  set D' := D.batchOf (wd k) with hD'
  set s : X → 𝕋 := fun p => D'.shift (lab k p) with hs
  have hcum : cumW wd (k + 1) = cumW wd k + wd k := cumW_succ wd k
  -- before the gate
  set A : ι × 𝕋 × X → ℂ := fun x =>
    D'.query (lab k) (some x.1) (D.bRun gate wd lab (some x.1) ψ₀ k) x.2.1 x.2.2 -
      D.pt G (cumW wd (k + 1)) x.2.1 x.1 * D'.query (lab k) none Ψ x.2.1 x.2.2 with hA
  have hEA : qNormSq (D.bErrVec gate wd lab G ψ₀ (k + 1)) = qNormSq A := by
    rw [qNormSq_prod3, qNormSq_prod3]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun η _ => ?_
    have e : (fun p => D.bErrVec gate wd lab G ψ₀ (k + 1) (i, η, p)) =
        gate k *ᵥ (fun p => A (i, η, p)) := by
      have hsplit : (fun p => A (i, η, p)) =
          D'.query (lab k) (some i) (D.bRun gate wd lab (some i) ψ₀ k) η -
            D.pt G (cumW wd (k + 1)) η i • D'.query (lab k) none Ψ η := by
        funext p
        simp [hA]
      rw [hsplit, Matrix.mulVec_sub, Matrix.mulVec_smul]
      funext p
      simp [bErrVec, bRun, hΨ, hD']
    rw [e]
    exact qNormSq_mulVec (hgate k) _
  -- the two parts
  set B : ι × 𝕋 × X → ℂ := fun x =>
    D'.phase (lab k x.2.2) (some x.1) *
      D.bErrVec gate wd lab G ψ₀ k (x.1, x.2.1 - s x.2.2, x.2.2) with hB
  set Rm : ι × 𝕋 × X → ℂ := fun x =>
    D'.base (lab k x.2.2) *
      (D'.mark (lab k x.2.2) x.1 * D.pt G (cumW wd k) (x.2.1 - s x.2.2) x.1 -
        D.pt G (cumW wd (k + 1)) x.2.1 x.1) * Ψ (x.2.1 - s x.2.2) x.2.2 with hRm
  have hAB : A = B + Rm := by
    funext x
    simp only [hA, hB, hRm, Pi.add_apply, query, phase, bErrVec, hs, hΨ]
    ring
  have hBnorm : qNormSq B = qNormSq (D.bErrVec gate wd lab G ψ₀ k) := by
    rw [qNormSq_prod3, qNormSq_prod3]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [qNormSq, hB, Complex.normSq_mul, normSq_phase, one_mul]
    exact sum_sum_shift s (fun η p => Complex.normSq (D.bErrVec gate wd lab G ψ₀ k (i, η, p)))
  -- the potential before and after
  have hΦk : D.bPotential gate wd lab G ψ₀ k =
      ∑ η, ∑ p, qNormSq (D.pt G (cumW wd k) η) * Complex.normSq (Ψ η p) := by
    simp only [bPotential, qNormSq, Finset.mul_sum, hΨ]
  have hΦk1 : D.bPotential gate wd lab G ψ₀ (k + 1) =
      ∑ η, ∑ p, qNormSq (D.pt G (cumW wd (k + 1)) (η + s p)) * Complex.normSq (Ψ η p) := by
    have h := D'.sum_weight_query (fun η => qNormSq (D.pt G (cumW wd (k + 1)) η)) (lab k) none Ψ
    rw [← h]
    refine Finset.sum_congr rfl fun η _ => ?_
    congr 1
    exact qNormSq_mulVec (hgate k) _
  have hRle : qNormSq Rm ≤
      D.bPotential gate wd lab G ψ₀ k - D.bPotential gate wd lab G ψ₀ (k + 1) := by
    set N : 𝕋 → X → ℝ := fun ξ p => Complex.normSq (Ψ ξ p) *
      qNormSq ((fun i => D'.mark (lab k p) i * D.pt G (cumW wd k) ξ i) -
        D.pt G (cumW wd (k + 1)) (ξ + s p)) with hN
    have hReq : qNormSq Rm = ∑ η, ∑ p, N (η - s p) p := by
      rw [qNormSq_prod3, Finset.sum_comm]
      refine Finset.sum_congr rfl fun η _ => ?_
      simp only [qNormSq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [hN, hRm, qNormSq, Complex.normSq_mul, Pi.sub_apply, sub_add_cancel,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.normSq_eq_norm_sq (D'.base (lab k p)), D'.norm_base]
      ring
    rw [hReq, sum_sum_shift s N, hΦk, hΦk1, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun η _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases hne : (D.reach G (cumW wd k) η).Nonempty
    · have hstep := D.pt_step_batch hne (lab k p)
      rw [← hcum] at hstep
      have h0 := Complex.normSq_nonneg (Ψ η p)
      simp only [hN]
      calc Complex.normSq (Ψ η p) *
            qNormSq ((fun i => D'.mark (lab k p) i * D.pt G (cumW wd k) η i) -
              D.pt G (cumW wd (k + 1)) (η + s p))
          ≤ Complex.normSq (Ψ η p) *
              (qNormSq (D.pt G (cumW wd k) η) - qNormSq (D.pt G (cumW wd (k + 1)) (η + s p))) :=
            mul_le_mul_of_nonneg_left hstep h0
        _ = _ := by ring
    · have hzero : Ψ η = 0 := D.bRun_none_eq_zero gate wd lab hψ₀ k η hne
      simp [hN, hzero]
  have hRnn := qNormSq_nonneg' Rm
  refine ⟨by linarith, ?_⟩
  rw [hEA, hAB]
  calc Real.sqrt (qNormSq (B + Rm)) ≤ Real.sqrt (qNormSq B) + Real.sqrt (qNormSq Rm) :=
        sqrt_qNormSq_add_le B Rm
    _ ≤ _ := by
        rw [hBnorm]
        gcongr

/-- **The batched hybrid bound.** For an amplitude `ψ₀` supported on `G`, if the mark-phase vectors
of all elementary histories of length `Σ_{r<R} wd r` compatible with any one point have squared
diameter at most `K`, then there are multipliers `c η i` of modulus at most one, depending only on
the point `η`, with `Σ_i ‖Ψ^{(i)}_R - c(·)_i Ψ_R‖² ≤ R K ‖ψ₀‖²`, for the **number of batches** `R`. -/
theorem _root_.CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower.batch_hybrid
    (hgate : ∀ k, gate k ∈ Matrix.unitaryGroup X ℂ) (hψ₀ : ∀ η, η ∉ G → ψ₀ η = 0) (R : ℕ) (K : ℝ)
    (hK : ∀ η, ∀ z ∈ D.reach G (cumW wd R) η, ∀ z' ∈ D.reach G (cumW wd R) η,
      qNormSq (z - z') ≤ K) :
    ∃ c : 𝕋 → ι → ℂ, (∀ η i, ‖c η i‖ ≤ 1) ∧
      ∑ i, ∑ η, qNormSq (D.bRun gate wd lab (some i) ψ₀ R η -
        c η i • D.bRun gate wd lab none ψ₀ R η) ≤ R * K * ∑ η, qNormSq (ψ₀ η) := by
  refine ⟨D.pt G (cumW wd R), fun η i => D.pt_coord_le G _ η i, ?_⟩
  set Φ := D.bPotential gate wd lab G ψ₀ with hΦ
  set a : ℕ → ℝ := fun k => Real.sqrt (qNormSq (D.bErrVec gate wd lab G ψ₀ k)) with ha
  set x : ℕ → ℝ := fun k => Real.sqrt (Φ k - Φ (k + 1)) with hx
  have hstep := D.bErrVec_step gate wd lab G ψ₀ hgate hψ₀
  have hc0 : cumW wd 0 = 0 := rfl
  -- the initial error vanishes
  have ha0 : a 0 = 0 := by
    have hzero : D.bErrVec gate wd lab G ψ₀ 0 = 0 := by
      funext ⟨i, η, p⟩
      by_cases hη : η ∈ G
      · simp [bErrVec, bRun, hc0, D.pt_zero_of_mem hη]
      · simp [bErrVec, bRun, hψ₀ η hη]
    simp [ha, hzero, qNormSq]
  have hgrow : ∀ k, a k ≤ ∑ t ∈ Finset.range k, x t := by
    intro k
    induction k with
    | zero => simp [ha0]
    | succ k ih =>
        rw [Finset.sum_range_succ]
        have h : a (k + 1) ≤ a k + x k := (hstep k).2
        linarith
  have hxsq : ∀ t, x t ^ 2 = Φ t - Φ (t + 1) := fun t => Real.sq_sqrt (hstep t).1
  have hsumsq : (∑ t ∈ Finset.range R, x t) ^ 2 ≤ R * (Φ 0 - Φ R) := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.range R) (f := x)
    simp only [hxsq, Finset.card_range] at h
    rwa [Finset.sum_range_sub'] at h
  have hmass : ∀ k, ∑ η, qNormSq (D.bRun gate wd lab none ψ₀ k η) = ∑ η, qNormSq (ψ₀ η) :=
    D.sum_qNormSq_bRun gate wd lab hgate none ψ₀
  -- the two ends of the potential
  have hΦ0 : Φ 0 = (Fintype.card ι : ℝ) * ∑ η, qNormSq (ψ₀ η) := by
    simp only [hΦ, bPotential, bRun, hc0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ => ?_
    by_cases hη : η ∈ G
    · rw [D.pt_zero_of_mem hη]
      congr 1
      simp [qNormSq, Finset.card_univ]
    · simp [hψ₀ η hη, qNormSq]
  have hΦR : ((Fintype.card ι : ℝ) - K) * ∑ η, qNormSq (ψ₀ η) ≤ Φ R := by
    rw [← hmass R, Finset.mul_sum]
    refine Finset.sum_le_sum fun η _ => ?_
    by_cases hne : (D.reach G (cumW wd R) η).Nonempty
    · have hle := hull_normSq_ge (D.reach_norm G _ η) (hK η) (D.pt_mem hne)
      exact mul_le_mul_of_nonneg_right hle (qNormSq_nonneg' _)
    · have hzero := D.bRun_none_eq_zero gate wd lab hψ₀ R η hne
      simp [hzero, qNormSq]
  have hdrop : Φ 0 - Φ R ≤ K * ∑ η, qNormSq (ψ₀ η) := by
    rw [hΦ0]
    linarith
  have han : 0 ≤ a R := Real.sqrt_nonneg _
  have hsqle : a R ^ 2 ≤ R * (K * ∑ η, qNormSq (ψ₀ η)) := by
    calc a R ^ 2 ≤ (∑ t ∈ Finset.range R, x t) ^ 2 := pow_le_pow_left₀ han (hgrow R) 2
      _ ≤ R * (Φ 0 - Φ R) := hsumsq
      _ ≤ R * (K * ∑ η, qNormSq (ψ₀ η)) :=
          mul_le_mul_of_nonneg_left hdrop (Nat.cast_nonneg R)
  have hat : a R ^ 2 = qNormSq (D.bErrVec gate wd lab G ψ₀ R) := Real.sq_sqrt (qNormSq_nonneg' _)
  rw [hat, qNormSq_prod3] at hsqle
  calc ∑ i, ∑ η, qNormSq (D.bRun gate wd lab (some i) ψ₀ R η -
        D.pt G (cumW wd R) η i • D.bRun gate wd lab none ψ₀ R η)
      = ∑ i, ∑ η, qNormSq (fun p => D.bErrVec gate wd lab G ψ₀ R (i, η, p)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun η _ => ?_
        congr 1
    _ ≤ R * (K * ∑ η, qNormSq (ψ₀ η)) := hsqle
    _ = R * K * ∑ η, qNormSq (ψ₀ η) := by ring

omit [Fintype 𝕋] [Fintype Lab] [Fintype ι] [DecidableEq X] in
/-- The batched run is linear in its start. -/
theorem bRun_sub (c : Option ι) (ψ ψ' : 𝕋 → X → ℂ) (k : ℕ) :
    D.bRun gate wd lab c (ψ - ψ') k =
      D.bRun gate wd lab c ψ k - D.bRun gate wd lab c ψ' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      funext η
      simp only [bRun, Pi.sub_apply]
      rw [← Matrix.mulVec_sub]
      congr 1
      funext p
      simp only [query, ih, Pi.sub_apply, mul_sub]

end PhaseModel

end

end CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower
