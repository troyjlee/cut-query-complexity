import CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower.BatchLower
import CutQueryComplexity.Quantum.WeightedGlobalMinCut.Basic

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1600

/-! # The exports of the second milestone

From `weightedGlobalMinCut_batched_lower`:

* `sequentialTarget : SequentialTarget`, the width-one case;
* `batched_value_lower`, `batched_good_lower`, `batched_shore_lower`: `n ≤ C R T λ (1 + T λ / M²)` for
  a batched solver of the exact minimum-cut value, of a minimum shore with its value, and of a
  minimum shore alone. A shore solver makes one more batch of one query, which reads the cut of its
  output (`BatchAlg.postShore`, `BatchAlg.postShore_prob`), and the additive constants are absorbed
  for large `n`;
* `weightedGlobalMinCut_tradeoff_complexity`: the `quantumComplexity` of each of these relations at
  capacity `13 M` is at least `c · min(√(n/λ), (n M² / λ²)^{1/3})`;
* `weightedGlobalMinCut_complexity_quarter`: at `M = ⌈n^{1/4}⌉` it is `Ω(√n / λ^{2/3})`;
* `weightedGlobalMinCut_complexity_sqrt`: at `M = ⌈(n λ)^{1/4}⌉` it is `Ω(√(n / λ))`.
-/

open scoped Matrix Kronecker
open CutQueryComplexity QuantumQueryComplexity

namespace CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower

noncomputable section

/-! ### Relabeling the output -/

section Relabel

variable {I A O O' Work : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Fintype Work] [DecidableEq Work] {B : ℕ}

/-- The same circuit with its output passed through `f`. No query is added. -/
def BatchAlg.relabel (M : BatchAlg I A O Work B) (f : O → O') : BatchAlg I A O' Work B where
  init := M.init
  init_isQState := M.init_isQState
  step := M.step
  step_unitary := M.step_unitary
  readout := f ∘ M.readout

theorem BatchAlg.relabel_state (M : BatchAlg I A O Work B) (f : O → O') (a : I → A) (wd : ℕ → ℕ)
    (r : ℕ) : (M.relabel f).state a wd r = M.state a wd r := by
  induction r with
  | zero => rfl
  | succ r ih =>
      simp only [BatchAlg.state, ih]
      rfl

theorem BatchAlg.goodProb_le_relabel [DecidableEq O'] (M : BatchAlg I A O Work B) (f : O → O')
    (a : I → A) (wd : ℕ → ℕ) (R : ℕ) (P : O → Prop) [DecidablePred P] (b : O')
    (h : ∀ o, P o → f o = b) :
    goodProb M.readout P (M.state a wd R) ≤ (M.relabel f).prob a wd R b := by
  rw [goodProb_eq_sum_ite, BatchAlg.prob, BatchAlg.relabel_state, qProb]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases hp : P (M.readout p)
  · have hr : (M.relabel f).readout p = b := h _ hp
    simp [hp, hr]
  · simp only [hp, ite_false]
    split_ifs
    · exact Complex.normSq_nonneg _
    · exact le_rfl

end Relabel

/-! ### One further batch that reads the output -/

section Post

variable {I A O Work : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Fintype Work] [DecidableEq Work] {B : ℕ}

/-- The last register, split off. -/
def lastEquiv (I A Work : Type) (B : ℕ) :
    BBasis I A Work (B + 1) ≃ BBasis I A Work B × Slot I A where
  toFun p := ((fun j => p.1 j.castSucc, p.2), p.1 (Fin.last B))
  invFun x := (Fin.snoc (α := fun _ => Slot I A) x.1.1 x.2, x.1.2)
  left_inv := by
    rintro ⟨s, w⟩
    refine Prod.ext ?_ rfl
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp
    · simp
  right_inv := by
    rintro ⟨⟨s, w⟩, x⟩
    refine Prod.ext (Prod.ext ?_ rfl) ?_
    · funext j
      simp
    · simp

/-- The blank query register. -/
def blankSlot : Slot I A := (none, none, ())

/-- A state of the machine, with a fresh blank last register. -/
def padVec (φ : BBasis I A Work B → ℂ) : BBasis I A Work (B + 1) → ℂ :=
  fun p => if (lastEquiv I A Work B p).2 = blankSlot then φ (lastEquiv I A Work B p).1 else 0

/-- A gate of the machine, acting as the identity on the last register. -/
def padMat (N : Matrix (BBasis I A Work B) (BBasis I A Work B) ℂ) :
    Matrix (BBasis I A Work (B + 1)) (BBasis I A Work (B + 1)) ℂ :=
  (N ⊗ₖ (1 : Matrix (Slot I A) (Slot I A) ℂ)).submatrix (lastEquiv I A Work B)
    (lastEquiv I A Work B)

theorem padVec_symm (φ : BBasis I A Work B → ℂ) (c : BBasis I A Work B) (x : Slot I A) :
    padVec φ ((lastEquiv I A Work B).symm (c, x)) = if x = blankSlot then φ c else 0 := by
  simp [padVec]

theorem padMat_mem {N : Matrix (BBasis I A Work B) (BBasis I A Work B) ℂ}
    (h : N ∈ Matrix.unitaryGroup (BBasis I A Work B) ℂ) :
    padMat N ∈ Matrix.unitaryGroup (BBasis I A Work (B + 1)) ℂ :=
  submatrix_equiv_mem _ (Matrix.kronecker_mem_unitary h (one_mem _))

theorem padMat_mulVec (N : Matrix (BBasis I A Work B) (BBasis I A Work B) ℂ)
    (φ : BBasis I A Work B → ℂ) : padMat N *ᵥ padVec φ = padVec (N *ᵥ φ) := by
  funext p
  set e := lastEquiv I A Work B with he
  have hx : ∀ c, ∑ x, (N ⊗ₖ (1 : Matrix (Slot I A) (Slot I A) ℂ)) (e p) (c, x) *
      (if x = blankSlot then φ c else 0) =
        if (e p).2 = blankSlot then N (e p).1 c * φ c else 0 := by
    intro c
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e p).2]
    · by_cases h : (e p).2 = blankSlot <;> simp [h]
    · intro x _ hxne
      simp [Ne.symm hxne]
    · simp
  have hsum : (padMat N *ᵥ padVec φ) p =
      ∑ c, ∑ x, (N ⊗ₖ (1 : Matrix (Slot I A) (Slot I A) ℂ)) (e p) (c, x) *
        (if x = blankSlot then φ c else 0) := by
    simp only [Matrix.mulVec, dotProduct, padMat, Matrix.submatrix_apply]
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => ?_
    rw [Equiv.apply_symm_apply, he, padVec_symm]
  rw [hsum]
  simp only [hx]
  by_cases h : (e p).2 = blankSlot
  · simp [padVec, ← he, h, Matrix.mulVec, dotProduct]
  · simp [padVec, ← he, h]

theorem qNormSq_padVec (φ : BBasis I A Work B → ℂ) : qNormSq (padVec φ) = qNormSq φ := by
  simp only [qNormSq]
  rw [← Equiv.sum_comp (lastEquiv I A Work B).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single blankSlot]
  · simp only [padVec_symm, ↓reduceIte]
  · intro x _ hx
    simp [padVec_symm, hx]
  · simp

/-- The action of the batch oracle on a basis state. -/
def batchMap (a : I → A) (w : ℕ) (p : BBasis I A Work B) : BBasis I A Work B :=
  (fun j => if j.val < w then oracleMap a (p.1 j) else p.1 j, p.2)

theorem batchMap_invol (a : I → A) (w : ℕ) (p : BBasis I A Work B) :
    batchMap a w (batchMap a w p) = p := by
  refine Prod.ext ?_ rfl
  funext j
  by_cases h : j.val < w
  · simp [batchMap, h, oracleMap_involutive a (p.1 j)]
  · simp [batchMap, h]

theorem batchOracle_apply (a : I → A) (w : ℕ) (p p' : BBasis I A Work B) :
    (batchOracle a w : Matrix (BBasis I A Work B) _ ℂ) p p' =
      if p' = batchMap a w p then 1 else 0 := by
  obtain ⟨s, x⟩ := p
  obtain ⟨s', x'⟩ := p'
  have hj : ∀ j : Fin B, (if j.val < w then oracleMat a else (1 : Matrix (Slot I A) _ ℂ))
      (s j) (s' j) = if s' j = (if j.val < w then oracleMap a (s j) else s j) then 1 else 0 := by
    intro j
    by_cases h : j.val < w
    · simp only [h, ite_true, oracleMat_apply']
    · simp only [h, ite_false, Matrix.one_apply]
      by_cases he : s j = s' j
      · simp [he]
      · simp [he, Ne.symm he]
  simp only [batchOracle, liftB, Matrix.kroneckerMap_apply, tensMat, hj, Matrix.one_apply]
  rw [Finset.prod_ite_zero]
  by_cases h₁ : ∀ j : Fin B, s' j = if j.val < w then oracleMap a (s j) else s j
  · by_cases h₂ : x = x'
    · have : (s', x') = batchMap a w (s, x) := Prod.ext (funext h₁) h₂.symm
      simp [h₁, h₂, this]
    · have : (s', x') ≠ batchMap a w (s, x) := fun h => h₂ (congrArg Prod.snd h).symm
      simp [h₂, this]
  · have : (s', x') ≠ batchMap a w (s, x) := fun h => h₁ fun j => congrFun (congrArg Prod.fst h) j
    simp only [Finset.mem_univ, true_implies, h₁, ite_false, zero_mul, this]

theorem batchOracle_mulVec (a : I → A) (w : ℕ) (ψ : BBasis I A Work B → ℂ)
    (p : BBasis I A Work B) : (batchOracle a w *ᵥ ψ) p = ψ (batchMap a w p) := by
  simp only [Matrix.mulVec, dotProduct, batchOracle_apply]
  simp

/-- A batch of width at most `B` does not touch the fresh register. -/
theorem batchOracle_padVec (a : I → A) {w : ℕ} (hw : w ≤ B) (φ : BBasis I A Work B → ℂ) :
    batchOracle a w *ᵥ padVec φ = padVec (batchOracle a w *ᵥ φ) := by
  funext p
  rw [batchOracle_mulVec]
  have h₁ : (lastEquiv I A Work B (batchMap a w p)).2 = (lastEquiv I A Work B p).2 := by
    have hl : ¬ (Fin.last B).val < w := by simp only [Fin.val_last]; omega
    change (if (Fin.last B).val < w then oracleMap a (p.1 (Fin.last B)) else p.1 (Fin.last B)) =
      p.1 (Fin.last B)
    exact ite_eq_right hl
  have h₂ : (lastEquiv I A Work B (batchMap a w p)).1 =
      batchMap a w (lastEquiv I A Work B p).1 := by
    simp [lastEquiv, batchMap]
  simp only [padVec, h₁, h₂, batchOracle_mulVec]

variable (M : BatchAlg I A O Work B) (sel : O → I)

/-- Write the address `sel o` of the machine's output `o` into the address of the last register,
coherently: the blank address is swapped with `sel o`. -/
def writeMap (p : BBasis I A Work (B + 1)) : BBasis I A Work (B + 1) :=
  (lastEquiv I A Work B).symm ((lastEquiv I A Work B p).1,
    (Equiv.swap none (some (sel (M.readout (lastEquiv I A Work B p).1)))
      (lastEquiv I A Work B p).2.1, (lastEquiv I A Work B p).2.2))

theorem writeMap_invol : Function.Involutive (writeMap M sel) := by
  intro p
  simp only [writeMap, Equiv.apply_symm_apply, Equiv.swap_apply_self]
  exact (lastEquiv I A Work B).symm_apply_apply p

/-- `writeMap` as a permutation of the basis. -/
def writePerm : Equiv.Perm (BBasis I A Work (B + 1)) :=
  Function.Involutive.toPerm _ (writeMap_invol M sel)

/-- Exchange the first and the last register. -/
def regSwap : Equiv.Perm (BBasis I A Work (B + 1)) :=
  Function.Involutive.toPerm (fun p => (p.1 ∘ Equiv.swap 0 (Fin.last B), p.2)) (by
    rintro ⟨s, w⟩
    refine Prod.ext ?_ rfl
    funext j
    simp [Function.comp, Equiv.swap_apply_self])

/-- The readout after the further batch: undo the exchange of registers, then decode the machine's
output `o` and the answer in the last register. -/
def postRead (dec : O → Option A → Bool) (p : BBasis I A Work (B + 1)) : Bool :=
  dec (M.readout (lastEquiv I A Work B (regSwap p)).1) (lastEquiv I A Work B (regSwap p)).2.2.1

/-- **A further batch of one query at the address `sel o`** of the machine's output `o`. After `R`
batches the output's address is written to a fresh register, which is moved to position `0` and
queried. -/
def BatchAlg.postShore (dec : O → Option A → Bool) (R : ℕ) : BatchAlg I A Bool Work (B + 1) where
  init := padVec M.init
  init_isQState := by
    change qNormSq _ = 1
    rw [qNormSq_padVec]
    exact M.init_isQState
  step r := if r < R then padMat (M.step r)
    else if r = R then qPerm (regSwap * writePerm M sel) * padMat (M.step R) else 1
  step_unitary r := by
    split_ifs
    · exact padMat_mem (M.step_unitary r)
    · exact mul_mem (qPerm_mem_unitaryGroup _) (padMat_mem (M.step_unitary R))
    · exact one_mem _
  readout := postRead M dec

/-- The widths of the extended schedule: one more batch of width one. -/
def postW (wd : ℕ → ℕ) (R : ℕ) (r : ℕ) : ℕ := if r < R then wd r else 1

theorem sum_postW (wd : ℕ → ℕ) (R : ℕ) :
    ∑ r ∈ Finset.range (R + 1), postW wd R r = ∑ r ∈ Finset.range R, wd r + 1 := by
  rw [Finset.sum_range_succ]
  have h₁ : postW wd R R = 1 := by simp [postW]
  rw [h₁]
  congr 1
  exact Finset.sum_congr rfl fun r hr => by simp [postW, Finset.mem_range.mp hr]

theorem postShore_state_le (dec : O → Option A → Bool) {R : ℕ} {wd : ℕ → ℕ}
    (hw : ∀ r < R, wd r ≤ B) (a : I → A) : ∀ r ≤ R,
    (M.postShore sel dec R).state a (postW wd R) r =
      if r = R then qPerm (regSwap * writePerm M sel) *ᵥ padVec (M.state a wd r)
      else padVec (M.state a wd r) := by
  intro r
  induction r with
  | zero =>
      intro _
      by_cases hR : R = 0
      · subst hR
        simp only [BatchAlg.state, BatchAlg.postShore, lt_self_iff_false, ite_false, ite_true]
        rw [← Matrix.mulVec_mulVec, padMat_mulVec]
      · have h0 : 0 < R := Nat.pos_of_ne_zero hR
        simp only [BatchAlg.state, BatchAlg.postShore, h0, ite_true, Ne.symm hR, ite_false]
        rw [padMat_mulVec]
  | succ r ih =>
      intro hr
      have hrR : r < R := by omega
      have ih' := ih (by omega)
      rw [ite_eq_right (by omega : r ≠ R)] at ih'
      have hwr : postW wd R r = wd r := by simp [postW, hrR]
      have hstep : (M.postShore sel dec R).state a (postW wd R) (r + 1) =
          (M.postShore sel dec R).step (r + 1) *ᵥ
            padVec (batchOracle a (wd r) *ᵥ M.state a wd r) := by
        rw [BatchAlg.state, ih', hwr, batchOracle_padVec a (hw r hrR)]
      rw [hstep]
      by_cases hEq : r + 1 = R
      · have hs : (M.postShore sel dec R).step (r + 1) =
            qPerm (regSwap * writePerm M sel) * padMat (M.step (r + 1)) := by
          simp only [BatchAlg.postShore]
          rw [ite_eq_right (by omega), ite_eq_left hEq, hEq]
        rw [hs, ite_eq_left hEq, ← Matrix.mulVec_mulVec, padMat_mulVec]
        rfl
      · have hlt : r + 1 < R := by omega
        have hs : (M.postShore sel dec R).step (r + 1) = padMat (M.step (r + 1)) := by
          simp only [BatchAlg.postShore]
          rw [ite_eq_left hlt]
        rw [hs, ite_eq_right hEq, padMat_mulVec]
        rfl

/-- The readout on the final basis state reached from `(c, blank)`. -/
theorem postRead_final (dec : O → Option A → Bool) (a : I → A) (c : BBasis I A Work B) :
    postRead M dec (batchMap a 1 (regSwap (writeMap M sel
      ((lastEquiv I A Work B).symm (c, blankSlot))))) =
      dec (M.readout c) (some (a (sel (M.readout c)))) := by
  set s := sel (M.readout c) with hs
  have hwrite : writeMap M sel ((lastEquiv I A Work B).symm (c, blankSlot)) =
      (lastEquiv I A Work B).symm (c, ((some s, none, ()) : Slot I A)) := by
    simp [writeMap, blankSlot, hs]
  rw [hwrite]
  set l : Fin (B + 1) := Fin.last B with hl
  set f : Fin (B + 1) → Slot I A :=
    Fin.snoc (α := fun _ => Slot I A) c.1 ((some s, none, ()) : Slot I A) with hf
  have hfl : f l = (some s, none, ()) := by simp [hf, hl]
  have hfc : ∀ j : Fin B, f j.castSucc = c.1 j := fun j => by simp [hf]
  -- the state before the query
  have hbefore : regSwap ((lastEquiv I A Work B).symm (c, ((some s, none, ()) : Slot I A))) =
      (f ∘ Equiv.swap 0 l, c.2) := rfl
  rw [hbefore]
  -- the final registers, after undoing the exchange
  have hfinal : lastEquiv I A Work B (regSwap (batchMap a 1 (f ∘ Equiv.swap 0 l, c.2))) =
      (c, ((some s, some (a s), ()) : Slot I A)) := by
    refine Prod.ext (Prod.ext ?_ rfl) ?_
    · funext j
      change (batchMap a 1 (f ∘ Equiv.swap 0 l, c.2)).1 (Equiv.swap 0 l j.castSucc) = c.1 j
      by_cases h0 : (j.castSucc : Fin (B + 1)) = 0
      · have hlval : ¬ l.val < 1 := by
          have hjv : j.val = 0 := by simpa [Fin.ext_iff] using h0
          have := j.isLt
          simp only [hl, Fin.val_last]
          omega
        rw [h0, Equiv.swap_apply_left]
        simp only [batchMap, hlval, ite_false, Function.comp, Equiv.swap_apply_right]
        rw [← h0, hfc]
      · have hnl : (j.castSucc : Fin (B + 1)) ≠ l := by
          rw [hl]
          exact Fin.castSucc_ne_last j
        rw [Equiv.swap_apply_of_ne_of_ne h0 hnl]
        have hv : ¬ (j.castSucc : Fin (B + 1)).val < 1 := by
          intro h
          apply h0
          ext
          simp at h ⊢
          omega
        simp only [batchMap, hv, ite_false, Function.comp]
        rw [Equiv.swap_apply_of_ne_of_ne h0 hnl, hfc]
    · change (batchMap a 1 (f ∘ Equiv.swap 0 l, c.2)).1 (Equiv.swap 0 l l) = _
      rw [Equiv.swap_apply_right]
      have h01 : (0 : Fin (B + 1)).val < 1 := by simp
      simp only [batchMap, h01, ite_true, Function.comp, Equiv.swap_apply_left, hfl]
      simp [oracleMap]
  simp only [postRead, hfinal]

/-- **The output law of the further batch.** With `ψ` the machine's state after `R` batches, the
extended algorithm outputs `b` with probability
`Σ_c |ψ(c)|² [dec(o(c), a(sel o(c))) = b]`. -/
theorem BatchAlg.postShore_prob (dec : O → Option A → Bool) {R : ℕ} {wd : ℕ → ℕ}
    (hw : ∀ r < R, wd r ≤ B) (a : I → A) (b : Bool) :
    (M.postShore sel dec R).prob a (postW wd R) (R + 1) b =
      ∑ c, if dec (M.readout c) (some (a (sel (M.readout c)))) = b then
        Complex.normSq (M.state a wd R c) else 0 := by
  set ψ := M.state a wd R with hψ
  set E : Equiv.Perm (BBasis I A Work (B + 1)) := regSwap * writePerm M sel with hE
  have hpre := postShore_state_le M sel dec hw a R le_rfl
  rw [ite_eq_left rfl] at hpre
  have hwR : postW wd R R = 1 := by simp [postW]
  have hsucc : (M.postShore sel dec R).step (R + 1) = 1 := by
    simp only [BatchAlg.postShore]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hstate : (M.postShore sel dec R).state a (postW wd R) (R + 1) =
      batchOracle a 1 *ᵥ (qPerm E *ᵥ padVec ψ) := by
    rw [BatchAlg.state, hpre, hsucc, hwR, Matrix.one_mulVec]
  -- the map on basis states
  let bPerm : Equiv.Perm (BBasis I A Work (B + 1)) :=
    Function.Involutive.toPerm (batchMap a 1) (batchMap_invol a 1)
  let σ : Equiv.Perm (BBasis I A Work (B + 1)) := bPerm * E
  have hΨ : ∀ p', (batchOracle a 1 *ᵥ (qPerm E *ᵥ padVec ψ)) (σ p') = padVec ψ p' := by
    intro p'
    rw [batchOracle_mulVec, qPerm_mulVec_apply]
    have : batchMap a 1 (σ p') = E p' := batchMap_invol a 1 (E p')
    rw [this, Equiv.symm_apply_apply]
  simp only [BatchAlg.prob, hstate, qProb]
  rw [← Equiv.sum_comp σ, ← Equiv.sum_comp (lastEquiv I A Work B).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single blankSlot]
  · rw [hΨ, padVec_symm, ite_eq_left rfl]
    have hread : (M.postShore sel dec R).readout (σ ((lastEquiv I A Work B).symm (c, blankSlot))) =
        dec (M.readout c) (some (a (sel (M.readout c)))) :=
      postRead_final M sel dec a c
    rw [hread]
  · intro x _ hx
    rw [hΨ, padVec_symm, ite_eq_right hx]
    simp
  · simp

end Post

open scoped Classical

/-! ### Solvers of the minimum-cut relations -/

/-- A batched algorithm solves a relation on every input with error at most `ε`. -/
def BatchSolves {X I A O Work : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    [Fintype Work] [DecidableEq Work] {B : ℕ} (M : BatchAlg I A O Work B) (wd : ℕ → ℕ) (R : ℕ)
    (read : X → I → A) (Good : X → O → Prop) [∀ x, DecidablePred (Good x)] (ε : ℝ) : Prop :=
  ∀ x, 1 - ε ≤ goodProb M.readout (Good x) (M.state (read x) wd R)

/-- The output is the exact minimum-cut value. -/
def valueRel {n W : ℕ} (G : CapacityGraph (Fin n) W) (y : CutAnswer n W) : Prop :=
  (y.val : ℝ) = mincutValue G.toWeighted

/-- The output is a minimum-cut shore. -/
def shoreRel {n W : ℕ} (G : CapacityGraph (Fin n) W) (S : Finset (Fin n)) : Prop :=
  IsMinCut G.toWeighted S

/-- On the promise, the minimum-cut value is `d` or `d - 2`. -/
theorem deficit_minValue {n M : ℕ} (hn : 8 ≤ n) (hM : 1 ≤ M) {G : CapacityGraph (Fin n) (13 * M)}
    {b : Bool} (hG : DeficitPromise G b) :
    mincutValue G.toWeighted = ((if b then degree0 n M - 2 else degree0 n M : ℕ) : ℝ) := by
  have hcard : 2 ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    omega
  let v : Fin n := ⟨0, by omega⟩
  obtain ⟨S, hS, hval⟩ := exists_isMinCut G.toWeighted
    ⟨{v}, (mem_properShores _).mpr (properShore_singleton v hcard)⟩
  rw [← hval, CapacityGraph.toWeighted_cut, deficitPromise_minCut_value hn hM hG hS]

/-- The decoder of the deficit: is the value `d - 2`? -/
def decDeficit (n M y : ℕ) : Bool := decide (y = degree0 n M - 2)

theorem decDeficit_eq {n M : ℕ} (hn : 8 ≤ n) {b : Bool} {v : ℕ}
    (hv : v = if b then degree0 n M - 2 else degree0 n M) : decDeficit n M v = b := by
  have hd : 2 ≤ degree0 n M := by
    unfold degree0
    have h₁ : 7 ≤ n - 1 := by omega
    nlinarith
  cases b with
  | true => simp [decDeficit, hv]
  | false =>
      have : ¬ v = degree0 n M - 2 := by
        simp only [Bool.false_eq_true, ite_false] at hv
        omega
      simp [decDeficit, this]

theorem Paid.mono {C C' : ℝ} (hCC : C ≤ C') {n M R T : ℕ} (hlam : 0 ≤ logSize n)
    (h : Paid C n M R T) : Paid C' n M R T := by
  unfold Paid at h ⊢
  have hX : 0 ≤ (R : ℝ) * T * logSize n * (1 + T * logSize n / (M : ℝ) ^ 2) := by positivity
  calc (n : ℝ) ≤ C * R * T * logSize n * (1 + T * logSize n / (M : ℝ) ^ 2) := h
    _ = C * ((R : ℝ) * T * logSize n * (1 + T * logSize n / (M : ℝ) ^ 2)) := by ring
    _ ≤ C' * ((R : ℝ) * T * logSize n * (1 + T * logSize n / (M : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right hCC hX
    _ = _ := by ring

/-- Absorbing the further batch of one query. -/
theorem paid_of_succ {C : ℝ} (hC : 0 < C) {n M R T : ℕ} (hlam1 : 1 ≤ logSize n)
    (hlamM : logSize n ≤ M) (hRT : R ≤ T) (hR0 : R = 0 → T = 0)
    (hsmall : 2 * C * logSize n < n) (h : Paid C n M (R + 1) (T + 1)) : Paid (8 * C) n M R T := by
  set lam := logSize n with hlamdef
  have hMR : (1 : ℝ) ≤ M := by linarith
  have hM2 : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  unfold Paid at h ⊢
  rcases Nat.eq_zero_or_pos R with rfl | hRpos
  · exfalso
    have hT : T = 0 := hR0 rfl
    subst hT
    have hfrac : (1 : ℝ) * lam / (M : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one hM2]
      nlinarith
    norm_num at h hfrac
    have : C * lam * (1 + lam / (M : ℝ) ^ 2) ≤ C * lam * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  · have hTpos : 1 ≤ T := le_trans hRpos hRT
    have hRR : (1 : ℝ) ≤ R := by exact_mod_cast hRpos
    have hTT : (1 : ℝ) ≤ T := by exact_mod_cast hTpos
    have hfrac0 : 0 ≤ (T : ℝ) * lam / (M : ℝ) ^ 2 := by positivity
    have h₁ : ((T + 1 : ℕ) : ℝ) * lam / (M : ℝ) ^ 2 ≤ 2 * ((T : ℝ) * lam / (M : ℝ) ^ 2) := by
      have : ((T + 1 : ℕ) : ℝ) ≤ 2 * (T : ℝ) := by
        push_cast
        linarith
      calc ((T + 1 : ℕ) : ℝ) * lam / (M : ℝ) ^ 2 ≤ (2 * (T : ℝ)) * lam / (M : ℝ) ^ 2 := by
            gcongr
        _ = _ := by ring
    have h₂ : (1 : ℝ) + ((T + 1 : ℕ) : ℝ) * lam / (M : ℝ) ^ 2 ≤
        2 * (1 + (T : ℝ) * lam / (M : ℝ) ^ 2) := by linarith
    have h₃ : ((R + 1 : ℕ) : ℝ) ≤ 2 * R := by
      push_cast
      linarith
    have h₄ : ((T + 1 : ℕ) : ℝ) ≤ 2 * T := by
      push_cast
      linarith
    have hlam0 : 0 ≤ lam := by linarith
    calc (n : ℝ) ≤ C * ((R + 1 : ℕ) : ℝ) * ((T + 1 : ℕ) : ℝ) * lam *
          (1 + ((T + 1 : ℕ) : ℝ) * lam / (M : ℝ) ^ 2) := h
      _ ≤ C * (2 * R) * (2 * T) * lam * (2 * (1 + (T : ℝ) * lam / (M : ℝ) ^ 2)) := by
          gcongr
      _ = 8 * C * R * T * lam * (1 + (T : ℝ) * lam / (M : ℝ) ^ 2) := by ring

/-- **All three batched solver bounds, with common constants.** -/
theorem batched_solvers :
    ∃ (C c₀ : ℝ) (n₀ : ℕ), 1 ≤ C ∧ 1 ≤ c₀ ∧ 8 ≤ n₀ ∧
      ∀ (n M : ℕ), n₀ ≤ n → c₀ * logSize n ≤ M → M ≤ n →
      ∀ (B R T : ℕ) (wd : ℕ → ℕ), (∀ r < R, 1 ≤ wd r ∧ wd r ≤ B) →
        ∑ r ∈ Finset.range R, wd r = T →
      ∀ (Work : Type) [Fintype Work] [DecidableEq Work],
        (∀ A : BatchAlg (Finset (Fin n)) (CutAnswer n (13 * M)) (CutAnswer n (13 * M)) Work B,
          BatchSolves A wd R capacityRead valueRel (1 / 3) → Paid C n M R T) ∧
        (∀ A : BatchAlg (Finset (Fin n)) (CutAnswer n (13 * M))
            (Finset (Fin n) × CutAnswer n (13 * M)) Work B,
          BatchSolves A wd R capacityRead Good (1 / 3) → Paid C n M R T) ∧
        (∀ A : BatchAlg (Finset (Fin n)) (CutAnswer n (13 * M)) (Finset (Fin n)) Work B,
          BatchSolves A wd R capacityRead shoreRel (1 / 3) → Paid C n M R T) := by
  obtain ⟨C₁, c₁, n₁, hC₁, hc₁, hdec⟩ := weightedGlobalMinCut_batched_lower
  set C₂ : ℝ := max C₁ 1 with hC₂
  have hC₂1 : 1 ≤ C₂ := le_max_right _ _
  have hC₁₂ : C₁ ≤ C₂ := le_max_left _ _
  obtain ⟨n₂, hn₂⟩ := exists_log_six_lt (2 * C₂)
  refine ⟨8 * C₂, max c₁ 1, max (max n₁ n₂) 8, by linarith, le_max_right _ _, le_max_right _ _, ?_⟩
  intro n M hn hMlow hMn B R T wd hwd hsum Work _ _
  have hn8 : 8 ≤ n := le_trans (le_max_right _ _) hn
  have hn₁ : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn₂' : n₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hlam1 := one_le_logSize hn8
  have hlam0 : 0 ≤ logSize n := by linarith
  have hclam : c₁ * logSize n ≤ M :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hlam0).trans hMlow
  have hlamM : logSize n ≤ M := by
    have : 1 * logSize n ≤ max c₁ 1 * logSize n :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hlam0
    linarith
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ M := by linarith
    exact_mod_cast this
  have hpaid : ∀ (B' R' T' : ℕ) (wd' : ℕ → ℕ), (∀ r < R', 1 ≤ wd' r ∧ wd' r ≤ B') →
      ∑ r ∈ Finset.range R', wd' r = T' →
      ∀ A' : BatchAlg (Finset (Fin n)) (CutAnswer n (13 * M)) Bool Work B',
      (∀ (G : CapacityGraph (Fin n) (13 * M)) (b : Bool), DeficitPromise G b →
        (2 / 3 : ℝ) ≤ A'.prob (capacityRead G) wd' R' b) → Paid C₂ n M R' T' :=
    fun B' R' T' wd' hw' hs' A' hA' =>
      Paid.mono hC₁₂ hlam0 (hdec n M hn₁ hclam hMn B' R' T' wd' hw' hs' Work A' hA')
  have h8 : C₂ ≤ 8 * C₂ := by linarith
  refine ⟨fun A hA => ?_, fun A hA => ?_, fun A hA => ?_⟩
  · refine Paid.mono h8 hlam0 (hpaid B R T wd hwd hsum
      (A.relabel fun y => decDeficit n M y.val) fun G b hG => ?_)
    have hs := hA G
    have hle := A.goodProb_le_relabel (fun y => decDeficit n M y.val) (capacityRead G) wd R
      (valueRel G) b (fun y hy => by
        refine decDeficit_eq hn8 ?_
        have h₁ : (y.val : ℝ) = _ := hy.trans (deficit_minValue hn8 hM1 hG)
        exact_mod_cast h₁)
    linarith
  · refine Paid.mono h8 hlam0 (hpaid B R T wd hwd hsum
      (A.relabel fun y => decDeficit n M y.2.val) fun G b hG => ?_)
    have hs := hA G
    have hle := A.goodProb_le_relabel (fun y => decDeficit n M y.2.val) (capacityRead G) wd R
      (Good G) b (fun y hy => by
        refine decDeficit_eq hn8 ?_
        rw [hy.2]
        exact deficitPromise_minCut_value hn8 hM1 hG hy.1)
    linarith
  · -- one further batch reads the cut of the reported shore
    let dec : Finset (Fin n) → Option (CutAnswer n (13 * M)) → Bool := fun _ ans =>
      match ans with
      | some y => decDeficit n M y.val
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
    have hP := hpaid (B + 1) (R + 1) (T + 1) (postW wd R) hw' hs' (A.postShore id dec R)
      fun G b hG => by
        rw [BatchAlg.postShore_prob A id dec (fun r hr => (hwd r hr).2)]
        have hs := hA G
        rw [goodProb_eq_sum_ite] at hs
        have hs2 : (2 / 3 : ℝ) ≤ ∑ h, if shoreRel G (A.readout h) then
            Complex.normSq (A.state (capacityRead G) wd R h) else 0 := by linarith
        refine hs2.trans (Finset.sum_le_sum fun p _ => ?_)
        by_cases hp : shoreRel G (A.readout p)
        · have hval : (capacityRead G (A.readout p)).val =
              if b then degree0 n M - 2 else degree0 n M :=
            deficitPromise_minCut_value hn8 hM1 hG hp
          have hd : dec (A.readout p) (some (capacityRead G (id (A.readout p)))) = b :=
            decDeficit_eq hn8 hval
          simp only [hp, ite_true, hd, le_refl]
        · simp only [hp, ite_false]
          split_ifs
          · exact Complex.normSq_nonneg _
          · exact le_rfl
    have hRT : R ≤ T := by
      have : ∑ _r ∈ Finset.range R, 1 ≤ ∑ r ∈ Finset.range R, wd r :=
        Finset.sum_le_sum fun r hr => (hwd r (Finset.mem_range.mp hr)).1
      simpa [hsum] using this
    have hR0 : R = 0 → T = 0 := by
      rintro rfl
      simpa using hsum.symm
    have hsmall : 2 * C₂ * logSize n < n := by
      have h₁ := hn₂ n hn₂'
      have h₂ : logSize n ≤ logSize n ^ 6 := le_self_pow₀ hlam1 (by norm_num)
      have h₃ : 2 * C₂ * logSize n ≤ 2 * C₂ * logSize n ^ 6 :=
        mul_le_mul_of_nonneg_left h₂ (by linarith)
      exact lt_of_le_of_lt h₃ h₁
    exact paid_of_succ (by linarith) hlam1 hlamM hRT hR0 hsmall hP

/-- **The batched bound for the exact minimum-cut value.** -/
theorem batched_value_lower :
    ∃ (C c₀ : ℝ) (n₀ : ℕ), 0 < C ∧ 0 < c₀ ∧
      ∀ (n M : ℕ), n₀ ≤ n → c₀ * logSize n ≤ M → M ≤ n →
      ∀ (B R T : ℕ) (wd : ℕ → ℕ), (∀ r < R, 1 ≤ wd r ∧ wd r ≤ B) →
        ∑ r ∈ Finset.range R, wd r = T →
      ∀ (Work : Type) [Fintype Work] [DecidableEq Work]
        (A : BatchAlg (Finset (Fin n)) (CutAnswer n (13 * M)) (CutAnswer n (13 * M)) Work B),
        BatchSolves A wd R capacityRead valueRel (1 / 3) → Paid C n M R T := by
  obtain ⟨C, c₀, n₀, hC, hc₀, -, h⟩ := batched_solvers
  exact ⟨C, c₀, n₀, by linarith, by linarith, fun n M hn hl hu B R T wd hw hs Work _ _ A hA =>
    (h n M hn hl hu B R T wd hw hs Work).1 A hA⟩

/-- **The batched bound for a minimum shore with its value** (the relation `Good` of the upper
bound). -/
theorem batched_good_lower :
    ∃ (C c₀ : ℝ) (n₀ : ℕ), 0 < C ∧ 0 < c₀ ∧
      ∀ (n M : ℕ), n₀ ≤ n → c₀ * logSize n ≤ M → M ≤ n →
      ∀ (B R T : ℕ) (wd : ℕ → ℕ), (∀ r < R, 1 ≤ wd r ∧ wd r ≤ B) →
        ∑ r ∈ Finset.range R, wd r = T →
      ∀ (Work : Type) [Fintype Work] [DecidableEq Work]
        (A : BatchAlg (Finset (Fin n)) (CutAnswer n (13 * M))
          (Finset (Fin n) × CutAnswer n (13 * M)) Work B),
        BatchSolves A wd R capacityRead Good (1 / 3) → Paid C n M R T := by
  obtain ⟨C, c₀, n₀, hC, hc₀, -, h⟩ := batched_solvers
  exact ⟨C, c₀, n₀, by linarith, by linarith, fun n M hn hl hu B R T wd hw hs Work _ _ A hA =>
    (h n M hn hl hu B R T wd hw hs Work).2.1 A hA⟩

/-- **The batched bound for a minimum shore alone.** -/
theorem batched_shore_lower :
    ∃ (C c₀ : ℝ) (n₀ : ℕ), 0 < C ∧ 0 < c₀ ∧
      ∀ (n M : ℕ), n₀ ≤ n → c₀ * logSize n ≤ M → M ≤ n →
      ∀ (B R T : ℕ) (wd : ℕ → ℕ), (∀ r < R, 1 ≤ wd r ∧ wd r ≤ B) →
        ∑ r ∈ Finset.range R, wd r = T →
      ∀ (Work : Type) [Fintype Work] [DecidableEq Work]
        (A : BatchAlg (Finset (Fin n)) (CutAnswer n (13 * M)) (Finset (Fin n)) Work B),
        BatchSolves A wd R capacityRead shoreRel (1 / 3) → Paid C n M R T := by
  obtain ⟨C, c₀, n₀, hC, hc₀, -, h⟩ := batched_solvers
  exact ⟨C, c₀, n₀, by linarith, by linarith, fun n M hn hl hu B R T wd hw hs Work _ _ A hA =>
    (h n M hn hl hu B R T wd hw hs Work).2.2 A hA⟩

/-- **The plan's sequential target**, as the width-one case of the batched tradeoff. -/
theorem sequentialTarget : SequentialTarget := by
  obtain ⟨C, c₀, n₀, hC, hc₀, h⟩ := weightedGlobalMinCut_batched_lower
  refine ⟨C, c₀, n₀, hC, hc₀, ?_⟩
  intro n M hn hl hu T Work _ _ A hA
  exact h n M hn hl hu 1 T T (fun _ => 1) (fun _ _ => ⟨le_rfl, le_rfl⟩) (by simp) Work (ofQAlg A)
    fun G b hG => by
      rw [BatchAlg.prob_ofQAlg]
      exact hA G b hG

/-! ### Query complexity -/

theorem goodProb_ofQAlg {I A O W : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    [Fintype W] [DecidableEq W] (M : QAlg I A O W) (a : I → A) (T : ℕ) (P : O → Prop)
    [DecidablePred P] :
    goodProb (ofQAlg M).readout P ((ofQAlg M).state a (fun _ => 1) T) =
      goodProb M.readout P (M.state a T) := by
  rw [goodProb_eq_sum_ite, goodProb_eq_sum_ite, BatchAlg.state_ofQAlg]
  exact Equiv.sum_comp (oneEquiv I A W).symm fun p =>
    if P (M.readout p) then Complex.normSq (M.state a T p) else 0

/-- A library algorithm solving a relation is a width-one batched solver. -/
theorem batchSolves_ofQAlg {X I A O W : Type} [Fintype I] [DecidableEq I] [Fintype A]
    [DecidableEq A] [Fintype W] [DecidableEq W] {M : QAlg I A O W} {T : ℕ} {read : X → I → A}
    {Good : X → O → Prop} [∀ x, DecidablePred (Good x)] {ε : ℝ}
    (h : SolvesWithErrorOn M T read Good ε) :
    BatchSolves (ofQAlg M) (fun _ => 1) T read Good ε := fun x => by
  rw [goodProb_ofQAlg]
  exact h x

/-- The lower-bound profile `min(√(n / λ), (n M² / λ²)^{1/3})`. -/
def minBound (n M : ℕ) : ℝ :=
  min (Real.sqrt ((n : ℝ) / logSize n)) (((n : ℝ) * (M : ℝ) ^ 2 / logSize n ^ 2) ^ (1 / 3 : ℝ))

/-- The sequential inequality, solved for `T`. -/
theorem le_of_paid {C : ℝ} (hC : 1 ≤ C) {n M T : ℕ} (hlam : 0 < logSize n) (hM : 1 ≤ M)
    (h : Paid C n M T T) : (Real.sqrt (2 * C))⁻¹ * minBound n M ≤ T := by
  set lam := logSize n with hlamdef
  set s := Real.sqrt (2 * C) with hsdef
  have hs1 : 1 ≤ s := by
    rw [hsdef]
    exact Real.one_le_sqrt.mpr (by linarith)
  have hss : s ^ 2 = 2 * C := Real.sq_sqrt (by linarith)
  have hs0 : 0 < s := by linarith
  rw [inv_mul_le_iff₀ hs0]
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM2 : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hexp : (n : ℝ) ≤ C * (T : ℝ) ^ 2 * lam + C * ((T : ℝ) ^ 3 * lam ^ 2 / (M : ℝ) ^ 2) := by
    unfold Paid at h
    refine h.trans (le_of_eq ?_)
    rw [← hlamdef]
    field_simp
  by_cases hcase : (n : ℝ) / 2 ≤ C * (T : ℝ) ^ 2 * lam
  · refine (min_le_left _ _).trans ?_
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hlam, mul_pow, hss]
    nlinarith
  · push Not at hcase
    refine (min_le_right _ _).trans ?_
    set Y : ℝ := (n : ℝ) * (M : ℝ) ^ 2 / lam ^ 2 with hY
    have hY0 : 0 ≤ Y := by positivity
    have hlam2 : (0 : ℝ) < lam ^ 2 := by positivity
    have hYle : Y ≤ 2 * C * (T : ℝ) ^ 3 := by
      rw [hY, div_le_iff₀ hlam2]
      have h₁ : (n : ℝ) / 2 < C * ((T : ℝ) ^ 3 * lam ^ 2 / (M : ℝ) ^ 2) := by linarith
      have h₂ : C * ((T : ℝ) ^ 3 * lam ^ 2 / (M : ℝ) ^ 2) * (M : ℝ) ^ 2 =
          C * (T : ℝ) ^ 3 * lam ^ 2 := by
        field_simp
      have h₃ := mul_le_mul_of_nonneg_right h₁.le hM2.le
      rw [h₂] at h₃
      linarith
    set y : ℝ := Y ^ (1 / 3 : ℝ) with hy
    have hy0 : 0 ≤ y := Real.rpow_nonneg hY0 _
    have hy3 : y ^ 3 = Y := by
      rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hY0]
      norm_num
    by_contra hlt
    push Not at hlt
    have hpow : (s * (T : ℝ)) ^ 3 < y ^ 3 :=
      pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    have hs3 : 2 * C ≤ s ^ 3 := by
      rw [← hss]
      calc s ^ 2 = s ^ 2 * 1 := by ring
        _ ≤ s ^ 2 * s := mul_le_mul_of_nonneg_left hs1 (by positivity)
        _ = s ^ 3 := by ring
    have hT3 : (0 : ℝ) ≤ (T : ℝ) ^ 3 := by positivity
    have : 2 * C * (T : ℝ) ^ 3 ≤ (s * (T : ℝ)) ^ 3 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hs3 hT3
    linarith

/-- **The query complexity of the three relations** at capacity `13 M` is at least
`c · min(√(n/λ), (n M² / λ²)^{1/3})`, for all `c₀ λ ≤ M ≤ n`. -/
theorem weightedGlobalMinCut_tradeoff_complexity :
    ∃ (c c₀ : ℝ) (n₀ : ℕ), 0 < c ∧ 0 < c₀ ∧ ∀ n M : ℕ, n₀ ≤ n → c₀ * logSize n ≤ M → M ≤ n →
      ((⌈c * minBound n M⌉₊ : ℕ) : WithTop ℕ) ≤
        quantumComplexity (capacityRead (n := n) (W := 13 * M)) valueRel (1 / 3) ∧
      ((⌈c * minBound n M⌉₊ : ℕ) : WithTop ℕ) ≤
        quantumComplexity (capacityRead (n := n) (W := 13 * M)) shoreRel (1 / 3) ∧
      ((⌈c * minBound n M⌉₊ : ℕ) : WithTop ℕ) ≤
        quantumComplexity (capacityRead (n := n) (W := 13 * M)) Good (1 / 3) := by
  obtain ⟨C, c₀, n₀, hC, hc₀, hn8, h⟩ := batched_solvers
  refine ⟨(Real.sqrt (2 * C))⁻¹, c₀, n₀, ?_, by linarith, ?_⟩
  · have : 0 < Real.sqrt (2 * C) := Real.sqrt_pos.mpr (by linarith)
    positivity
  intro n M hn hl hu
  have hn8' : 8 ≤ n := le_trans hn8 hn
  have hlam1 := one_le_logSize hn8'
  have hM1 : 1 ≤ M := by
    have h₁ : (1 : ℝ) ≤ c₀ * logSize n := by nlinarith
    have : (1 : ℝ) ≤ M := h₁.trans hl
    exact_mod_cast this
  have hsched : ∀ q : ℕ, (∀ r < q, 1 ≤ (fun _ : ℕ => 1) r ∧ (fun _ : ℕ => 1) r ≤ 1) ∧
      ∑ r ∈ Finset.range q, (fun _ : ℕ => 1) r = q := fun q =>
    ⟨fun _ _ => ⟨le_rfl, le_rfl⟩, by simp⟩
  refine ⟨?_, ?_, ?_⟩
  · refine le_queryComplexity ?_
    rintro q ⟨W, hF, hD, T, hT⟩
    have hP := (h n M hn hl hu 1 q q (fun _ => 1) (hsched q).1 (hsched q).2 W).1 (ofQAlg T)
      (batchSolves_ofQAlg hT)
    exact_mod_cast Nat.ceil_le.mpr (le_of_paid hC (by linarith) hM1 hP)
  · refine le_queryComplexity ?_
    rintro q ⟨W, hF, hD, T, hT⟩
    have hP := (h n M hn hl hu 1 q q (fun _ => 1) (hsched q).1 (hsched q).2 W).2.2 (ofQAlg T)
      (batchSolves_ofQAlg hT)
    exact_mod_cast Nat.ceil_le.mpr (le_of_paid hC (by linarith) hM1 hP)
  · refine le_queryComplexity ?_
    rintro q ⟨W, hF, hD, T, hT⟩
    have hP := (h n M hn hl hu 1 q q (fun _ => 1) (hsched q).1 (hsched q).2 W).2.1 (ofQAlg T)
      (batchSolves_ofQAlg hT)
    exact_mod_cast Nat.ceil_le.mpr (le_of_paid hC (by linarith) hM1 hP)

/-! ### The two weight scales -/

/-- The weight scale `⌈n^{1/4}⌉`. -/
def quarterM (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (1 / 4 : ℝ)⌉₊

/-- The weight scale `⌈(n λ)^{1/4}⌉`. -/
def rootM (n : ℕ) : ℕ := ⌈((n : ℝ) * logSize n) ^ (1 / 4 : ℝ)⌉₊

/-- `K λ ≤ n^{1/4}` for all large `n`. -/
theorem exists_log_le_rpow (K : ℝ) :
    ∃ N₁ : ℕ, ∀ n ≥ N₁, K * logSize n ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
  have hlo := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)
  have hc : (0 : ℝ) < 1 / (2 * (|K| + 1)) := by positivity
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp (hlo.def hc)
  refine ⟨max ⌈a⌉₊ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hna : a ≤ n := (Nat.le_ceil a).trans (by exact_mod_cast le_trans (le_max_left _ _) hn)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h2 := ha (2 * (n : ℝ)) (by linarith)
  have hlam0 : 0 ≤ logSize n := Real.log_nonneg (by linarith)
  have hp0 : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have h2p : (2 * (n : ℝ)) ^ (1 / 4 : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (by linarith)]
    have : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_one] at this
    exact mul_le_mul_of_nonneg_right this hp0
  have hlam0' : 0 ≤ Real.log (2 * (n : ℝ)) := hlam0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlam0',
    abs_of_nonneg (by positivity : 0 ≤ (2 * (n : ℝ)) ^ (1 / 4 : ℝ))] at h2
  have hlam : logSize n ≤ (n : ℝ) ^ (1 / 4 : ℝ) / (|K| + 1) := by
    calc logSize n ≤ 1 / (2 * (|K| + 1)) * (2 * (n : ℝ)) ^ (1 / 4 : ℝ) := h2
      _ ≤ 1 / (2 * (|K| + 1)) * (2 * (n : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left h2p hc.le
      _ = (n : ℝ) ^ (1 / 4 : ℝ) / (|K| + 1) := by field_simp
  have hK0 : 0 ≤ |K| := abs_nonneg K
  calc K * logSize n ≤ |K| * logSize n := mul_le_mul_of_nonneg_right (le_abs_self K) hlam0
    _ ≤ |K| * ((n : ℝ) ^ (1 / 4 : ℝ) / (|K| + 1)) := mul_le_mul_of_nonneg_left hlam hK0
    _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]
        nlinarith

/-- A fourth root: `x ≤ M` gives `x⁴ ≤ M⁴`, and `(y^{1/4})⁴ = y`. -/
theorem le_pow_four_of_rpow_le {y : ℝ} (hy : 0 ≤ y) {M : ℕ} (h : y ^ (1 / 4 : ℝ) ≤ M) :
    y ≤ (M : ℝ) ^ 4 := by
  have h0 : 0 ≤ y ^ (1 / 4 : ℝ) := Real.rpow_nonneg hy _
  have hp := pow_le_pow_left₀ h0 h 4
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hy, show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num,
    Real.rpow_one] at hp

/-- `(Y^{1/3})` dominates any `x ≥ 0` with `x³ ≤ Y`. -/
theorem le_rpow_third {x Y : ℝ} (hx : 0 ≤ x) (hY : 0 ≤ Y) (h : x ^ 3 ≤ Y) :
    x ≤ Y ^ (1 / 3 : ℝ) := by
  set y := Y ^ (1 / 3 : ℝ) with hy
  have hy0 : 0 ≤ y := Real.rpow_nonneg hY _
  have hy3 : y ^ 3 = Y := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hY]
    norm_num
  by_contra hlt
  push Not at hlt
  have := pow_lt_pow_left₀ hlt hy0 (by norm_num : (3 : ℕ) ≠ 0)
  linarith

/-- At `M ≥ n^{1/4}` the profile is at least `√n / λ^{2/3}`. -/
theorem quarter_le_minBound {n M : ℕ} (hn : 8 ≤ n) (hM : (n : ℝ) ^ (1 / 4 : ℝ) ≤ M) :
    Real.sqrt n / logSize n ^ (2 / 3 : ℝ) ≤ minBound n M := by
  have hlam1 := one_le_logSize hn
  set lam := logSize n with hlamdef
  have hlam0 : 0 < lam := by linarith
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hp0 : 0 < lam ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hlam0 _
  have hsq0 := Real.sqrt_nonneg (n : ℝ)
  refine le_min ?_ ?_
  · rw [Real.sqrt_div hnR]
    refine div_le_div_of_nonneg_left hsq0 (Real.sqrt_pos.mpr hlam0) ?_
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hlam1 (by norm_num)
  · refine le_rpow_third (by positivity) (by positivity) ?_
    have h4 := le_pow_four_of_rpow_le hnR hM
    have hM2 : Real.sqrt n ≤ (M : ℝ) ^ 2 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      calc (n : ℝ) ≤ (M : ℝ) ^ 4 := h4
        _ = ((M : ℝ) ^ 2) ^ 2 := by ring
    have hp3 : (lam ^ (2 / 3 : ℝ)) ^ 3 = lam ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlam0.le, ← Real.rpow_natCast]
      norm_num
    have hsq3 : Real.sqrt n ^ 3 = (n : ℝ) * Real.sqrt n := by
      have := Real.sq_sqrt hnR
      calc Real.sqrt n ^ 3 = Real.sqrt n ^ 2 * Real.sqrt n := by ring
        _ = _ := by rw [this]
    rw [div_pow, hp3, hsq3]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM2 hnR) (by positivity)

/-- At `M ≥ (n λ)^{1/4}` the profile is at least `√(n / λ)`. -/
theorem sqrt_le_minBound {n M : ℕ} (hn : 8 ≤ n)
    (hM : ((n : ℝ) * logSize n) ^ (1 / 4 : ℝ) ≤ M) :
    Real.sqrt ((n : ℝ) / logSize n) ≤ minBound n M := by
  have hlam1 := one_le_logSize hn
  set lam := logSize n with hlamdef
  have hlam0 : 0 < lam := by linarith
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine le_min le_rfl ?_
  refine le_rpow_third (Real.sqrt_nonneg _) (by positivity) ?_
  set x := Real.sqrt ((n : ℝ) / lam)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x ^ 2 = (n : ℝ) / lam := Real.sq_sqrt (by positivity)
  have h4 := le_pow_four_of_rpow_le (by positivity) hM
  -- `x λ ≤ M²`
  have hxl : x * lam ≤ (M : ℝ) ^ 2 := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    calc (x * lam) ^ 2 = x ^ 2 * lam ^ 2 := by ring
      _ = (n : ℝ) * lam := by
          rw [hx2]
          field_simp
      _ ≤ (M : ℝ) ^ 4 := h4
      _ = ((M : ℝ) ^ 2) ^ 2 := by ring
  have hgoal : x ^ 3 = (n : ℝ) * (x * lam) / lam ^ 2 := by
    calc x ^ 3 = x ^ 2 * x := by ring
      _ = (n : ℝ) / lam * x := by rw [hx2]
      _ = _ := by field_simp
  rw [hgoal]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxl hnR) (by positivity)

/-- The admissibility of the scale `⌈n^{1/4}⌉`. -/
theorem quarterM_spec {n : ℕ} {c₀ : ℝ} (hn : 8 ≤ n) (h : c₀ * logSize n ≤ (n : ℝ) ^ (1 / 4 : ℝ)) :
    c₀ * logSize n ≤ quarterM n ∧ quarterM n ≤ n ∧ (n : ℝ) ^ (1 / 4 : ℝ) ≤ quarterM n := by
  have hnR : (1 : ℝ) ≤ n := by
    have : (8 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hc : (n : ℝ) ^ (1 / 4 : ℝ) ≤ quarterM n := Nat.le_ceil _
  refine ⟨h.trans hc, ?_, hc⟩
  refine Nat.ceil_le.mpr ?_
  calc (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)
    _ = n := Real.rpow_one _

/-- The admissibility of the scale `⌈(n λ)^{1/4}⌉`. -/
theorem rootM_spec {n : ℕ} {c₀ : ℝ} (hn : 8 ≤ n) (h : c₀ * logSize n ≤ (n : ℝ) ^ (1 / 4 : ℝ)) :
    c₀ * logSize n ≤ rootM n ∧ rootM n ≤ n ∧ ((n : ℝ) * logSize n) ^ (1 / 4 : ℝ) ≤ rootM n := by
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hlam1 := one_le_logSize hn
  have hc : ((n : ℝ) * logSize n) ^ (1 / 4 : ℝ) ≤ rootM n := Nat.le_ceil _
  have hmono : (n : ℝ) ^ (1 / 4 : ℝ) ≤ ((n : ℝ) * logSize n) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow hn0 (by nlinarith) (by norm_num)
  refine ⟨h.trans (hmono.trans hc), ?_, hc⟩
  refine Nat.ceil_le.mpr ?_
  have hlam : logSize n ≤ 2 * (n : ℝ) := Real.log_le_self (by linarith)
  have hle : (n : ℝ) * logSize n ≤ (n : ℝ) ^ 4 := by
    have h₁ : (n : ℝ) * logSize n ≤ n * (2 * n) := mul_le_mul_of_nonneg_left hlam hn0
    have h₂ : (2 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h₃ : (n : ℝ) * (2 * n) ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
      have : (n : ℝ) * (2 * n) = (n : ℝ) ^ 2 * 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left h₂ (by positivity)
    calc (n : ℝ) * logSize n ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := h₁.trans h₃
      _ = (n : ℝ) ^ 4 := by ring
  calc ((n : ℝ) * logSize n) ^ (1 / 4 : ℝ) ≤ ((n : ℝ) ^ 4) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by nlinarith) hle (by norm_num)
    _ = n := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]
        norm_num

/-- **At weights of order `n^{1/4}`** the three relations need `Ω(√n / λ^{2/3})` queries. -/
theorem weightedGlobalMinCut_complexity_quarter :
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧ ∀ n : ℕ, n₀ ≤ n →
      ((⌈c * (Real.sqrt n / logSize n ^ (2 / 3 : ℝ))⌉₊ : ℕ) : WithTop ℕ) ≤
        quantumComplexity (capacityRead (n := n) (W := 13 * quarterM n)) valueRel (1 / 3) ∧
      ((⌈c * (Real.sqrt n / logSize n ^ (2 / 3 : ℝ))⌉₊ : ℕ) : WithTop ℕ) ≤
        quantumComplexity (capacityRead (n := n) (W := 13 * quarterM n)) shoreRel (1 / 3) ∧
      ((⌈c * (Real.sqrt n / logSize n ^ (2 / 3 : ℝ))⌉₊ : ℕ) : WithTop ℕ) ≤
        quantumComplexity (capacityRead (n := n) (W := 13 * quarterM n)) Good (1 / 3) := by
  obtain ⟨c, c₀, n₀, hc, hc₀, h⟩ := weightedGlobalMinCut_tradeoff_complexity
  obtain ⟨N₁, hN₁⟩ := exists_log_le_rpow c₀
  refine ⟨c, max (max n₀ N₁) 8, hc, fun n hn => ?_⟩
  have hn₀ : n₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn8 : 8 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hl, hu, hM⟩ := quarterM_spec hn8 (hN₁ n hnN)
  obtain ⟨h₁, h₂, h₃⟩ := h n (quarterM n) hn₀ hl hu
  have hceil : ((⌈c * (Real.sqrt n / logSize n ^ (2 / 3 : ℝ))⌉₊ : ℕ) : WithTop ℕ) ≤
      ((⌈c * minBound n (quarterM n)⌉₊ : ℕ) : WithTop ℕ) := by
    exact_mod_cast Nat.ceil_le_ceil (mul_le_mul_of_nonneg_left (quarter_le_minBound hn8 hM) hc.le)
  exact ⟨hceil.trans h₁, hceil.trans h₂, hceil.trans h₃⟩

/-- **At weights of order `(n λ)^{1/4}`** the three relations need `Ω(√(n / λ))` queries. -/
theorem weightedGlobalMinCut_complexity_sqrt :
    ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧ ∀ n : ℕ, n₀ ≤ n →
      ((⌈c * Real.sqrt ((n : ℝ) / logSize n)⌉₊ : ℕ) : WithTop ℕ) ≤
        quantumComplexity (capacityRead (n := n) (W := 13 * rootM n)) valueRel (1 / 3) ∧
      ((⌈c * Real.sqrt ((n : ℝ) / logSize n)⌉₊ : ℕ) : WithTop ℕ) ≤
        quantumComplexity (capacityRead (n := n) (W := 13 * rootM n)) shoreRel (1 / 3) ∧
      ((⌈c * Real.sqrt ((n : ℝ) / logSize n)⌉₊ : ℕ) : WithTop ℕ) ≤
        quantumComplexity (capacityRead (n := n) (W := 13 * rootM n)) Good (1 / 3) := by
  obtain ⟨c, c₀, n₀, hc, hc₀, h⟩ := weightedGlobalMinCut_tradeoff_complexity
  obtain ⟨N₁, hN₁⟩ := exists_log_le_rpow c₀
  refine ⟨c, max (max n₀ N₁) 8, hc, fun n hn => ?_⟩
  have hn₀ : n₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn8 : 8 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hl, hu, hM⟩ := rootM_spec hn8 (hN₁ n hnN)
  obtain ⟨h₁, h₂, h₃⟩ := h n (rootM n) hn₀ hl hu
  have hceil : ((⌈c * Real.sqrt ((n : ℝ) / logSize n)⌉₊ : ℕ) : WithTop ℕ) ≤
      ((⌈c * minBound n (rootM n)⌉₊ : ℕ) : WithTop ℕ) := by
    exact_mod_cast Nat.ceil_le_ceil (mul_le_mul_of_nonneg_left (sqrt_le_minBound hn8 hM) hc.le)
  exact ⟨hceil.trans h₁, hceil.trans h₂, hceil.trans h₃⟩

end

end CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower
