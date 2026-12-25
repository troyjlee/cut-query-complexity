import CutQueryComplexity.Cut48.Precision.Bounds
import CutQueryComplexity.Cut48.Precision.Upper

/-!
# Native all-pairs precision lower bound with the standard cut answer register

The lower-bound family is realized literally in the same model as the
upper bound, including the larger public answer alphabet and exact
simultaneous minimizing shores. Only the used symbols enter the dimension
bound, even if the algorithm uses other register labels.
-/

namespace CutQueryComplexity.Cut48.Precision

open QuantumQueryComplexity Finset DirectedCertificate DirectedCertificate.Completion
open CutQueryComplexity.Quantum.DirectedReconstruction
open scoped Classical

noncomputable section

private def lab (a b : ℕ) : Vert a b ≃ Fin (a + b) := finSumFinEquiv

variable {a b W : ℕ}

private def pull (S : Finset (Fin (a + b))) : Finset (Vert a b) :=
  S.map (lab a b).symm.toEmbedding

private theorem pull_compl (S : Finset (Fin (a + b))) : pull Sᶜ = (pull S)ᶜ := by
  ext v
  simp [pull, Finset.mem_map_equiv]

private def nativeGraph (X : Bounded a b W) : DiGraph (Fin (a + b)) where
  c u v := match (lab a b).symm u, (lab a b).symm v with
    | .inl i, .inr j => (X i j).val
    | _, _ => 0
  diag v := by cases (lab a b).symm v <;> rfl

private theorem nativeGraph_bounded (X : Bounded a b W) (u v : Fin (a + b)) :
    (nativeGraph X).c u v ≤ W := by
  simp only [nativeGraph]
  split <;> first | exact Nat.zero_le _ | exact Nat.le_of_lt_succ (Fin.isLt _)

private theorem nativeGraph_out (X : Bounded a b W) (S : Finset (Fin (a + b))) :
    (realGraph (nativeGraph X)).out S = (graphOf X).out (pull S) := by
  unfold WeightedDiGraph.out
  rw [← pull_compl]
  simp only [pull, Finset.sum_map]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp only [realGraph, nativeGraph, graphOf, digraph]
  cases (lab a b).symm u <;> cases (lab a b).symm v <;> simp

private def widen (a b W : ℕ) (q : Fin (a * b * W + 1)) : CutAnswer (a + b) W :=
  ⟨q.val, by
    have h : a * b ≤ (a + b) * (a + b) := Nat.mul_le_mul (by omega) (by omega)
    have h₂ : a * b * W ≤ W * (a+b) * (a+b) := by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using Nat.mul_le_mul_right W h
    omega⟩

private theorem nativeRead_factor (X : Bounded a b W) :
    boundedRead W (nativeGraph X) (nativeGraph_bounded X) =
      widen a b W ∘ (fun S => code X (pull S)) := by
  funext S
  apply Fin.ext
  have he := (nativeGraph_out X S).trans (out_graphOf_eq_code X (pull S))
  rw [realGraph_out] at he
  change (nativeGraph X).out S = (code X (pull S)).val
  exact_mod_cast he

private abbrev ValueTable (n : ℕ) := Fin n → Fin n → ℝ

private def nativeValues (X : Bounded a b W) : ValueTable (a + b) :=
  terminalValue (realGraph (nativeGraph X))

private theorem nativeValue_cell (X : Bounded a b W) (i : Fin a) (j : Fin b) :
    nativeValues X (lab a b (Sum.inl i)) (lab a b (Sum.inr j)) = (X i j).val := by
  let U := (cellShore i j).map (lab a b).toEmbedding
  have hp : pull U = cellShore i j := by
    ext v
    simp [pull, U, Finset.mem_map_equiv]
  have hout : (realGraph (nativeGraph X)).out U = (X i j).val := by
    rw [nativeGraph_out, hp, graphOf, out_digraph, rectangle_cellShore]
  have hmin : IsTerminalMinCut (realGraph (nativeGraph X))
      (lab a b (Sum.inl i)) (lab a b (Sum.inr j)) U := by
    refine ⟨by simp [U], by simp [U], ?_⟩
    intro S hs ht
    rw [hout, nativeGraph_out, ← terminalValue_graphOf X i j]
    exact terminalValue_le _ (by simpa [pull, Finset.mem_map_equiv] using hs)
      (by simpa [pull, Finset.mem_map_equiv] using ht)
  exact hmin.out_eq_terminalValue.symm.trans hout

private theorem nativeValues_injective :
    Function.Injective (nativeValues (a := a) (b := b) (W := W)) := by
  intro X Y h
  funext i j
  apply Fin.ext
  have hv := congrFun (congrFun h (lab a b (Sum.inl i))) (lab a b (Sum.inr j))
  rw [nativeValue_cell, nativeValue_cell] at hv
  exact_mod_cast hv

private def valuesOf {n : ℕ} (o : CutQueryComplexity.AllPairs.Answers (Fin n)) : ValueTable n :=
  fun s t => (o s t).value

private theorem good_values {n : ℕ} (G : DiGraph (Fin n))
    (o : CutQueryComplexity.AllPairs.Answers (Fin n)) (h : AllPairsGood G o) :
    valuesOf o = terminalValue (realGraph G) := by
  funext s t
  by_cases he : s = t
  · subst t
    have hu := h s s
    simp only [TerminalGood, ite_true] at hu
    rw [valuesOf, hu]
    simp [zeroAnswer, terminalValue, terminalShores]
  · have hu := h s t
    simp only [TerminalGood, he, ite_false] at hu
    have hmin : IsTerminalMinCut (realGraph G) s t (o s t).shore := by
      refine ⟨hu.1, hu.2.1, fun S hs ht => ?_⟩
      simpa only [realGraph_out] using hu.2.2.2 S hs ht
    simpa only [valuesOf, realGraph_out, hu.2.2.1] using hmin.out_eq_terminalValue

/-- The native count for simultaneous shore-and-value solvers in the same
standard bounded outgoing-cut model as the upper program. -/
theorem capacity_allPairs_precision_count {Work : Type} [Fintype Work] [DecidableEq Work]
    (T : CutQAlg (a + b) W (CutQueryComplexity.AllPairs.Answers (Fin (a + b))) Work)
    (q : ℕ) (ε : ℝ)
    (hT : ∀ (G : DiGraph (Fin (a + b))) (hG : ∀ u v, G.c u v ≤ W),
      1 - ε ≤ goodProb T.readout (AllPairsGood G) (T.state (boundedRead W G hG) q)) :
    (1 - ε) * ((W + 1 : ℕ) : ℝ) ^ (a * b) ≤
      ((2 ^ (a + b) * (a * b * W + 1) + 1 : ℕ) : ℝ) ^ q := by
  classical
  let read := fun X : Bounded a b W => boundedRead W (nativeGraph X) (nativeGraph_bounded X)
  obtain ⟨P, hP, hdim⟩ := exists_common_state_space_on T (widen a b W) q
  have hmem (X : Bounded a b W) : T.state (read X) q ∈ P := by
    change T.state (boundedRead W (nativeGraph X) (nativeGraph_bounded X)) q ∈ P
    rw [nativeRead_factor]
    exact hP (fun S => code X (pull S))
  have hup := sum_correct_readout_le_finrank P
    (fun X : Bounded a b W => T.state (read X) q)
    hmem (fun X => T.state_isQState (read X) q)
    (valuesOf ∘ T.readout) nativeValues nativeValues_injective
  have hsuccess (X : Bounded a b W) :
      1 - ε ≤ qProb (valuesOf ∘ T.readout) (T.state (read X) q) (nativeValues X) := by
    refine (hT (nativeGraph X) (nativeGraph_bounded X)).trans ?_
    rw [goodProb_eq_sum_ite, qProb]
    refine sum_le_sum fun p _ => ?_
    by_cases h : AllPairsGood (nativeGraph X) (T.readout p)
    · simp only [ite_eq_left h, Function.comp_apply, good_values _ _ h, nativeValues, ite_true]
      exact le_rfl
    · simp only [ite_eq_right h]
      split
      · exact Complex.normSq_nonneg _
      · exact le_rfl
  have hlo : (1 - ε) * (Fintype.card (Bounded a b W) : ℝ) ≤
      ∑ X : Bounded a b W, qProb (valuesOf ∘ T.readout) (T.state (read X) q) (nativeValues X) := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset (Bounded a b W)))
        (fun X _ => hsuccess X))
  have hdim' : Module.finrank ℂ P ≤ (2 ^ (a+b) * (a*b*W+1) + 1) ^ q := by
    simpa only [Fintype.card_finset, Fintype.card_fin] using hdim
  rw [card_bounded, Nat.cast_pow] at hlo
  exact hlo.trans (hup.trans (by exact_mod_cast hdim'))

/-- Native matching precision lower bound for 2k vertices. -/
theorem capacity_allPairs_balanced_precision_lower {k W : ℕ} (hk : 0 < k) (hW : 0 < W)
    {Work : Type} [Fintype Work] [DecidableEq Work]
    (T : CutQAlg (k+k) W (CutQueryComplexity.AllPairs.Answers (Fin (k+k))) Work)
    (q : ℕ) (ε : ℝ) (hε : ε ≤ 1 / 3)
    (hT : ∀ (G : DiGraph (Fin (k+k))) (hG : ∀ u v, G.c u v ≤ W),
      1 - ε ≤ goodProb T.readout (AllPairsGood G) (T.state (boundedRead W G hG) q)) :
    min ((k : ℝ) * (Real.log ((W + 1 : ℕ) : ℝ) / Real.log 2)) ((k : ℝ)^2) ≤
      24 * (q : ℝ) :=
  balanced_min_le_of_quantum_count k W q ε hk hW hε (capacity_allPairs_precision_count T q ε hT)

private theorem clog_capacity_le (W : ℕ) (hW : 0 < W) :
    (Nat.clog 2 (2 * W + 1) : ℝ) ≤
      3 * (Real.log ((W + 1 : ℕ) : ℝ) / Real.log 2) := by
  let b := Nat.clog 2 (2 * W + 1)
  let L : ℝ := Real.log ((W + 1 : ℕ) : ℝ) / Real.log 2
  have hb : 1 ≤ b := Nat.clog_pos (by decide) (by omega)
  have hn := Nat.pow_pred_clog_lt_self (b := 2) (x := 2 * W + 1) (by decide) (by omega)
  change 2 ^ (b - 1) < 2 * W + 1 at hn
  have he : (2 ^ (b - 1) : ℝ) ≤ 2 * ((W + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 ^ (b - 1) ≤ 2 * (W + 1) by omega)
  have hp : (0 : ℝ) < 2 ^ (b - 1) := by positivity
  have hcl := Real.log_le_log hp he
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Nat.cast_sub hb] at hcl
  norm_num at hcl
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLeq : L * Real.log 2 = Real.log ((W + 1 : ℕ) : ℝ) := by
    dsimp [L]
    rw [div_mul_cancel₀ _ hlog2.ne']
  have hL1 : 1 ≤ L := by
    apply (le_div_iff₀ hlog2).2
    rw [one_mul]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ W+1 by omega))
  have hbL : (b : ℝ) ≤ L + 2 := by
    apply le_of_mul_le_mul_right _ hlog2
    rw [Nat.cast_add, Nat.cast_one] at hLeq
    linarith only [hcl, hLeq]
  change (b : ℝ) ≤ 3 * L
  linarith

/-- Native matching precision upper bound for 2k vertices in the same parameter
as the lower bound, with exact optimal shores and values. -/
theorem capacity_allPairs_balanced_precision_upper {k W : ℕ} (hk : 0 < k) (hW : 0 < W) :
    ∃ (Work : Type) (_ : Fintype Work) (_ : DecidableEq Work)
      (T : CutQAlg (k+k) W (CutQueryComplexity.AllPairs.Answers (Fin (k+k))) Work) (q : ℕ),
      (q : ℝ) ≤ 148 * min ((k : ℝ) * (Real.log ((W + 1 : ℕ) : ℝ) / Real.log 2)) ((k : ℝ)^2) ∧
      ∀ (G : DiGraph (Fin (k+k))) (hG : ∀ u v, G.c u v ≤ W),
        goodProb T.readout (AllPairsGood G) (T.state (boundedRead W G hG) q) = 1 := by
  let L : ℝ := Real.log ((W + 1 : ℕ) : ℝ) / Real.log 2
  have hL1 : 1 ≤ L :=
    (le_div_iff₀ (Real.log_pos (by norm_num))).2 (by
      rw [one_mul]
      exact Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ W+1 by omega)))
  obtain ⟨Work, wf, wd, T, q, hq, hc⟩ := capacity_allPairs_precision_upper (k+k) W
  refine ⟨Work, wf, wd, T, q, ?_, hc⟩
  have hq1 := hq.trans (min_le_left _ _)
  have hq2 := hq.trans (min_le_right _ _)
  have hq1r : (q : ℝ) ≤ ((k : ℝ)+k) * (24 * (Nat.clog 2 (2 * W + 1) : ℝ) + 2) := by
    exact_mod_cast hq1
  have hq2r : (q : ℝ) ≤ ((k : ℝ)+k) * ((k : ℝ)+k) + 2 * ((k : ℝ)+k) := by
    exact_mod_cast hq2
  change (q : ℝ) ≤ 148 * min ((k : ℝ)*L) ((k : ℝ)^2)
  by_cases h : (k : ℝ) * L ≤ (k : ℝ)^2
  · rw [min_eq_left h]
    have hclog := clog_capacity_le W hW
    change (Nat.clog 2 (2 * W + 1) : ℝ) ≤ 3 * L at hclog
    have hm := mul_le_mul_of_nonneg_left hclog (show 0 ≤ 48 * (k : ℝ) by positivity)
    have hLk := mul_le_mul_of_nonneg_left hL1 (show 0 ≤ 4 * (k : ℝ) by positivity)
    linarith only [hq1r, hm, hLk]
  · rw [min_eq_right (le_of_not_ge h)]
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hm := mul_le_mul_of_nonneg_left hk' (show 0 ≤ 4 * (k : ℝ) by positivity)
    nlinarith only [hq2r, hm, sq_nonneg (k : ℝ)]

#print axioms capacity_allPairs_balanced_precision_upper
#print axioms capacity_allPairs_precision_count
#print axioms capacity_allPairs_balanced_precision_lower

end
end CutQueryComplexity.Cut48.Precision
