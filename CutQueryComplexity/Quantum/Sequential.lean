import QuantumQueryComplexity.Quantum.SelectRoutine
import QuantumQueryComplexity.Quantum.HadamardTest
import QuantumQueryComplexity.Quantum.Relation

set_option autoImplicit false
set_option synthInstance.maxSize 1600

/-! # Running a second algorithm selected by the output of a first one

`seqAlg A q₁ B q₂ T h₀` is one quantum query algorithm, with no intermediate measurement:

1. bank 1 runs `A` for `q₁` queries (the pair compiler's first phase, `pairRoutine`);
2. a free unitary (`bankCtrl`) acts on bank 2 by `swapRefl blank (selectInit B h)`, where `h` is
   `A`'s readout of the basis state of bank 1: it exchanges a fixed blank vector with the initial
   vector of the sector `h` of the selection workspace `Σ h, CtrlWork ι (W₂ h)`;
3. bank 2 runs the coherent selection `selectPadded B q₂ T` (on the sector `h`, the algorithm
   `B h` run for its own `q₂ h ≤ T` queries and parked up to `T`), `T` queries;
4. the readout is the selection readout of bank 2.

The blank vector is the sector `h₀` with the control bit off, which is orthogonal to every
`selectInit B h` (control bit on). The sectors of bank 1 with different readouts are orthogonal,
so the measurement adds up over them:

* `seqAlg_prob` — **the exact law**: after `q₁ + T` queries, `Pr[o] = Σ_h Pr_A[h] · Pr_{B h}[o]`;
* `successProbOn_seqAlg`, `le_successProbOn_seqAlg` — the same for a relation, and the lower
  bound `p_A · p_B` when `A` lands in a set of outputs `h` with probability `≥ p_A` and every such
  `B h` succeeds with probability `≥ p_B`.
-/

namespace CutQueryComplexity.Quantum

open QuantumQueryComplexity
open scoped Matrix
open Matrix

variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
variable {O₁ O₂ : Type} [Fintype O₁] [DecidableEq O₁] [DecidableEq O₂]
variable {W₁ : Type} [Fintype W₁] [DecidableEq W₁]
variable {W₂ : O₁ → Type} [∀ h, Fintype (W₂ h)] [∀ h, DecidableEq (W₂ h)]

/-! ## Orthogonal sectors -/

theorem qInner_embedSig_self (ω : O₁) (ψ φ : QBasis ι σ (W₂ ω) → ℂ) :
    qInner (embedSig ω ψ) (embedSig ω φ) = qInner ψ φ := by
  rw [qInner_def, sum_sig, Finset.sum_eq_single ω, qInner_def]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [embedSig_symm, embedSig_symm, embedSig'_mk_self, embedSig'_mk_self]
  · intro ω' _ h
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [embedSig_symm, embedSig'_mk_ne _ _ _ _ h, star_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem qInner_embedSig_ne {ω ω' : O₁} (hne : ω ≠ ω') (ψ : QBasis ι σ (W₂ ω) → ℂ)
    (φ : QBasis ι σ (W₂ ω') → ℂ) : qInner (embedSig ω ψ) (embedSig ω' φ) = 0 := by
  rw [qInner_def, sum_sig]
  refine Finset.sum_eq_zero fun ω'' _ => Finset.sum_eq_zero fun q _ => ?_
  rw [embedSig_symm, embedSig_symm]
  by_cases h1 : ω'' = ω
  · subst h1
    rw [embedSig'_mk_ne _ _ _ _ hne, mul_zero]
  · rw [embedSig'_mk_ne _ _ _ _ h1, star_zero, zero_mul]

/-! ## Loading the selected initial state -/

section Load

variable (B : ∀ h, QAlg ι σ O₂ (W₂ h)) (h₀ : O₁)

/-- The blank second bank: the sector `h₀` with the control bit off. -/
def selBlank : QBasis ι σ (Σ h, CtrlWork ι (W₂ h)) → ℂ :=
  embedSig h₀ (embedCtrl false (B h₀).init)

omit [DecidableEq O₂] in
theorem isQState_selBlank : IsQState (selBlank B h₀) := by
  rw [IsQState, selBlank, qNormSq_embedSig]
  exact isQState_embedCtrl false (B h₀).init_isQState

omit [DecidableEq O₂] in
theorem qInner_selBlank_selectInit (h : O₁) : qInner (selBlank B h₀) (selectInit B h) = 0 := by
  rw [selBlank, selectInit]
  by_cases hh : h₀ = h
  · subst hh
    rw [qInner_embedSig_self, qInner_embedCtrl, ite_eq_right_iff.mpr (fun h => absurd h Bool.false_ne_true)]
  · exact qInner_embedSig_ne hh _ _

/-- The loader for the selector value `h`: exchange the blank bank with the initial vector of
the sector `h`. -/
noncomputable def selLoad (h : O₁) :
    Matrix (QBasis ι σ (Σ h, CtrlWork ι (W₂ h))) (QBasis ι σ (Σ h, CtrlWork ι (W₂ h))) ℂ :=
  swapRefl (selBlank B h₀) (selectInit B h)

theorem selLoad_mem_unitaryGroup (h : O₁) :
    selLoad B h₀ h ∈ Matrix.unitaryGroup (QBasis ι σ (Σ h, CtrlWork ι (W₂ h))) ℂ :=
  swapRefl_mem_unitaryGroup (isQState_selBlank B h₀) (isQState_selectInit B h)
    (qInner_selBlank_selectInit B h₀ h)

omit [DecidableEq O₂] in
theorem selLoad_mulVec (h : O₁) : selLoad B h₀ h *ᵥ selBlank B h₀ = selectInit B h :=
  swapRefl_mulVec (isQState_selBlank B h₀) (qInner_selBlank_selectInit B h₀ h)

end Load

/-! ## The composed algorithm -/

/-- The schedule of `A` as a routine of `q₁` queries. -/
def algRoutine (A : QAlg ι σ O₁ W₁) (q₁ : ℕ) : QRoutine ι σ W₁ :=
  ⟨q₁, A.step, A.step_unitary⟩

omit [Fintype O₁] in
theorem algRoutine_run_init (A : QAlg ι σ O₁ W₁) (q₁ : ℕ) (a : ι → σ) :
    (algRoutine A q₁).run a *ᵥ A.init = A.state a q₁ :=
  (state_eq_runUpto2 A q₁ a q₁).symm

/-- The workspace of the composed algorithm: bank 1 for `A`, bank 2 for the selection. -/
abbrev SeqWork (ι σ W₁ : Type) {O₁ : Type} (W₂ : O₁ → Type) : Type :=
  QBasis ι σ W₁ × QBasis ι σ (Σ h, CtrlWork ι (W₂ h))

/-- The workspace is finite (exported, so that clients need no large instance search). -/
instance SeqWork.instFintype : Fintype (SeqWork ι σ W₁ W₂) :=
  inferInstanceAs (Fintype (QBasis ι σ W₁ × QBasis ι σ (Σ h, CtrlWork ι (W₂ h))))

/-- The workspace has decidable equality (exported). -/
instance SeqWork.instDecidableEq : DecidableEq (SeqWork ι σ W₁ W₂) :=
  inferInstanceAs (DecidableEq (QBasis ι σ W₁ × QBasis ι σ (Σ h, CtrlWork ι (W₂ h))))

variable (A : QAlg ι σ O₁ W₁) (q₁ : ℕ) (B : ∀ h, QAlg ι σ O₂ (W₂ h)) (q₂ : O₁ → ℕ) (T : ℕ)
  (h₀ : O₁)

/-- Run `A` in bank 1; load bank 2 controlled by `A`'s readout; run the selection in bank 2. -/
noncomputable def seqRoutine : QRoutine ι σ (SeqWork ι σ W₁ W₂) :=
  (pairRoutine (algRoutine A q₁) QRoutine.identity).comp
    ((QRoutine.ofUnitary (bankCtrl A.readout (selLoad B h₀))
        (bankCtrl_mem_unitaryGroup A.readout (selLoad_mem_unitaryGroup B h₀))).comp
      (pairRoutine QRoutine.identity (selectPadded B q₂ T)))

theorem seqRoutine_len : (seqRoutine A q₁ B q₂ T h₀).len = q₁ + T := by
  rw [seqRoutine, QRoutine.comp_len, QRoutine.comp_len, pairRoutine_len, pairRoutine_len,
    QRoutine.ofUnitary_len, QRoutine.identity_len, QRoutine.identity_len, selectPadded_len]
  show q₁ + 0 + (0 + (0 + T)) = q₁ + T
  omega

/-- **The composed algorithm.** Initial state: `A`'s initial state in bank 1, the blank vector in
bank 2, blank global registers. Readout: the selection readout of bank 2. -/
noncomputable def seqAlg : QAlg ι σ O₂ (SeqWork ι σ W₁ W₂) :=
  (seqRoutine A q₁ B q₂ T h₀).toAlg (prodState blankReg A.init (selBlank B h₀))
    (isQState_prodState A.init_isQState (isQState_selBlank B h₀))
    (fun p => selectReadout B p.2.2.2)

variable {A q₁ B q₂ T h₀}

/-- The final state: the component of bank 1 with readout `h` is paired with the final state of
the sector `h` of the selection. -/
theorem seqAlg_state (a : ι → σ) :
    (seqAlg A q₁ B q₂ T h₀).state a (q₁ + T) =
      ∑ h, prodState blankReg (qRestrict A.readout h (A.state a q₁))
        ((selectPadded B q₂ T).run a *ᵥ selectInit B h) := by
  rw [seqAlg, ← seqRoutine_len A q₁ B q₂ T h₀, QRoutine.toAlg_state_len, seqRoutine,
    QRoutine.comp_run, QRoutine.comp_run, QRoutine.ofUnitary_run, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, pairRoutine_run_prodState, QRoutine.identity_run, Matrix.one_mulVec,
    algRoutine_run_init, bankCtrl_mulVec_prodState, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [selLoad_mulVec, pairRoutine_run_prodState, QRoutine.identity_run, Matrix.one_mulVec]

omit [DecidableEq ι] [DecidableEq σ] [DecidableEq W₁] in
/-- The measurement of bank 2 on a sum of product states whose bank-1 parts are the components of
one vector by readout value. -/
theorem qProb_sum_prodState {V O : Type} [Fintype V] [DecidableEq V] [DecidableEq O]
    (c : QBasis ι σ W₁ → O₁) (r : QBasis ι σ V → O) (χ : Option ι × Option σ → ℂ)
    (φ : QBasis ι σ W₁ → ℂ) (ξ : O₁ → QBasis ι σ V → ℂ) (o : O) :
    qProb (fun p : QBasis ι σ (QBasis ι σ W₁ × QBasis ι σ V) => r p.2.2.2)
        (∑ h, prodState χ (qRestrict c h φ) (ξ h)) o
      = (∑ k, Complex.normSq (χ k)) * ∑ h, qProb c φ h * qProb r (ξ h) o := by
  have hpt : ∀ p : QBasis ι σ (QBasis ι σ W₁ × QBasis ι σ V),
      (∑ h, prodState χ (qRestrict c h φ) (ξ h)) p
        = χ (p.1, p.2.1) * φ p.2.2.1 * ξ (c p.2.2.1) p.2.2.2 := by
    intro p
    rw [Finset.sum_apply, Finset.sum_eq_single (c p.2.2.1)]
    · simp only [prodState, qRestrict, ite_true]
    · intro h _ hne
      simp only [prodState, qRestrict, Ne.symm hne, ite_false, mul_zero, zero_mul]
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  have hq : ∀ h, qProb c φ h = ∑ y, if c y = h then Complex.normSq (φ y) else 0 := fun h => rfl
  have hy : ∑ h, qProb c φ h * qProb r (ξ h) o
      = ∑ y, Complex.normSq (φ y) * qProb r (ξ (c y)) o := by
    simp only [hq, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_ite_eq]
    exact ite_eq_left_iff.mpr fun h => absurd (Finset.mem_univ _) h
  rw [hy, qProb]
  calc (∑ p : QBasis ι σ (QBasis ι σ W₁ × QBasis ι σ V),
        if r p.2.2.2 = o then Complex.normSq ((∑ h, prodState χ (qRestrict c h φ) (ξ h)) p)
        else 0)
      = ∑ k : Option ι × Option σ, ∑ yb : QBasis ι σ W₁ × QBasis ι σ V,
          Complex.normSq (χ k) * (Complex.normSq (φ yb.1)
            * (if r yb.2 = o then Complex.normSq (ξ (c yb.1) yb.2) else 0)) := by
        rw [← Equiv.sum_comp
          (Equiv.prodAssoc (Option ι) (Option σ) (QBasis ι σ W₁ × QBasis ι σ V)),
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun yb _ => ?_
        rw [hpt]
        simp only [Equiv.prodAssoc_apply, Prod.mk.eta, Complex.normSq_mul]
        split_ifs <;> ring
    _ = (∑ k, Complex.normSq (χ k)) * ∑ y, Complex.normSq (φ y) * qProb r (ξ (c y)) o := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [qProb, Finset.mul_sum, Finset.mul_sum]

/-- **The composition rule, exact law**: after `q₁ + T` queries the composed algorithm announces
`o` with probability `Σ_h Pr_A[h after q₁ queries] · Pr_{B h}[o after q₂ h queries]`, for every
input `a` and outcome `o`. -/
theorem seqAlg_prob (hq : ∀ h, q₂ h ≤ T) (a : ι → σ) (o : O₂) :
    (seqAlg A q₁ B q₂ T h₀).prob a (q₁ + T) o = ∑ h, A.prob a q₁ h * (B h).prob a (q₂ h) o := by
  rw [QAlg.prob, seqAlg_state]
  change qProb (fun p : QBasis ι σ (SeqWork ι σ W₁ W₂) => selectReadout B p.2.2.2) _ o = _
  rw [qProb_sum_prodState, sum_normSq_blankReg, one_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [selectPadded_prob hq]
  rfl

variable {X : Type} [Fintype X]

omit [Fintype X] in
/-- The composition rule for a relation. -/
theorem successProbOn_seqAlg [Fintype O₂] (read : X → ι → σ) (Good : X → O₂ → Prop)
    [∀ x, DecidablePred (Good x)] (hq : ∀ h, q₂ h ≤ T) (x : X) :
    successProbOn (seqAlg A q₁ B q₂ T h₀) (q₁ + T) read Good x
      = ∑ h, A.prob (read x) q₁ h * successProbOn (B h) (q₂ h) read Good x := by
  have hS : successProbOn (seqAlg A q₁ B q₂ T h₀) (q₁ + T) read Good x
      = ∑ y, if Good x y then (seqAlg A q₁ B q₂ T h₀).prob (read x) (q₁ + T) y else 0 :=
    goodProb_eq_sum _ _ _
  have hB : ∀ h, successProbOn (B h) (q₂ h) read Good x
      = ∑ y, if Good x y then (B h).prob (read x) (q₂ h) y else 0 :=
    fun h => goodProb_eq_sum _ _ _
  rw [hS]
  simp only [hB, seqAlg_prob hq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hg : Good x y <;> simp [hg]

/-- **The composition rule, success bound**: if `A` lands in `Mid x` with probability at least
`pA` and every `B h` with `h ∈ Mid x` succeeds with probability at least `pB ≥ 0`, the composed
algorithm succeeds with probability at least `pA · pB`. -/
theorem le_successProbOn_seqAlg [Fintype O₂] (read : X → ι → σ) (Good : X → O₂ → Prop)
    [∀ x, DecidablePred (Good x)] (Mid : X → O₁ → Prop) [∀ x, DecidablePred (Mid x)]
    (hq : ∀ h, q₂ h ≤ T) (x : X) {pA pB : ℝ} (hpB : 0 ≤ pB)
    (hA : pA ≤ successProbOn A q₁ read Mid x)
    (hB : ∀ h, Mid x h → pB ≤ successProbOn (B h) (q₂ h) read Good x) :
    pA * pB ≤ successProbOn (seqAlg A q₁ B q₂ T h₀) (q₁ + T) read Good x := by
  rw [successProbOn_seqAlg read Good hq x]
  have hA' : successProbOn A q₁ read Mid x
      = ∑ h, if Mid x h then A.prob (read x) q₁ h else 0 := goodProb_eq_sum _ _ _
  calc pA * pB ≤ (∑ h, if Mid x h then A.prob (read x) q₁ h else 0) * pB := by
        rw [← hA']
        exact mul_le_mul_of_nonneg_right hA hpB
    _ = ∑ h, if Mid x h then A.prob (read x) q₁ h * pB else 0 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun h _ => ?_
        split_ifs <;> simp
    _ ≤ ∑ h, A.prob (read x) q₁ h * successProbOn (B h) (q₂ h) read Good x := by
        refine Finset.sum_le_sum fun h _ => ?_
        split_ifs with hm
        · exact mul_le_mul_of_nonneg_left (hB h hm) (A.prob_nonneg _ _ _)
        · exact mul_nonneg (A.prob_nonneg _ _ _) (successProbOn_nonneg _)

end CutQueryComplexity.Quantum
