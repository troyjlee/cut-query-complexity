import CutQueryComplexity.Quantum.Sequential
import CutQueryComplexity.Quantum.WeightedGlobalMinCut.ExactFromApprox
import CutQueryComplexity.Quantum.WeightedGlobalMinCut.ApproxNative

set_option autoImplicit false
set_option synthInstance.maxSize 1600

/-! # Theorem 1 of [QGMC]: weighted global minimum cut by native quantum cut queries

The end-to-end `Target` of `Basic.lean`. One native algorithm, fixed by `n` and `W`:

1. the second deliverable (`approxCuts_explicit`, `q₁ ≤ 2^84 √n logP^5` queries) produces a
   capacity graph `H` that approximates every cut of `G` with probability at least `99/100`;
2. for every capacity graph `H` the first deliverable (`exactFromApprox_explicit` for
   `H.toWeighted`, at most `(8192 · 83329 + 1) √n logP³` queries) returns a minimum proper shore
   and its exact value with probability at least `9/10` on every `G` that `H` approximates;
3. `seqAlg` (`Quantum/Sequential.lean`) runs the first, then, coherently controlled by its
   output register, the exact search of the output `H`, each padded to the largest budget `T`
   over all capacity graphs. `seqAlg_prob` gives `Pr[o] = Σ_H Pr₁[H] Pr_H[o]`.

The success probability is at least `(99/100)(9/10) = 891/1000`, so the error is at most
`11/100 < 1/3`.

* `weightedGlobalMinCut_explicit`: `q ≤ (2^84 + 8192 · 83329 + 1) √n logP(n, W)^5`, error
  `11/100`;
* **`weightedGlobalMinCut_upper : Target`**;
* `weightedGlobalMinCut_complexity`: the bound for `quantumComplexity capacityRead Good (1/3)`,
  from the same witness.
-/

open QuantumQueryComplexity

namespace CutQueryComplexity.Quantum.WeightedGlobalMinCut

noncomputable section
open scoped Classical

/-- **Theorem 1 with its constants.** For `n ≥ 2` and every `W`, one native algorithm with at most
`(2^84 + 8192 · 83329 + 1) √n logP(n, W)^5` cut queries returns, on every
`G : CapacityGraph (Fin n) W`, a minimum proper shore of `G` together with its exact cut value
(`Good`), except with probability at most `11/100`. -/
theorem weightedGlobalMinCut_explicit (n W : ℕ) (hn : 2 ≤ n) :
    ∃ (q : ℕ) (Work : Type) (_ : Fintype Work) (_ : DecidableEq Work)
      (T : CutQAlg n W (Finset (Fin n) × CutAnswer n W) Work),
      (q : ℝ) ≤ (2 ^ 84 + 8192 * 83329 + 1) * Real.sqrt n * (logP n W : ℝ) ^ 5 ∧
      SolvesWithErrorOn T q capacityRead Good (11 / 100) := by
  obtain ⟨q₁, Work₁, hF₁, hD₁, A, hq₁, hA⟩ := approxCuts_explicit n W hn
  choose q₂ Work₂ hF₂ hD₂ B hq₂ hB using
    fun H : CapacityGraph (Fin n) W => exactFromApprox_explicit n W hn H.toWeighted
  have hqT : ∀ H, q₂ H ≤ Finset.univ.sup q₂ := fun H => Finset.le_sup (Finset.mem_univ H)
  refine ⟨q₁ + Finset.univ.sup q₂, SeqWork (Finset (Fin n)) (CutAnswer n W) Work₁ Work₂,
    inferInstance, inferInstance, seqAlg A q₁ B q₂ (Finset.univ.sup q₂) ((zeroCap : CapacityGraph (Fin n) W)), ?_, ?_⟩
  · obtain ⟨H', -, hH'⟩ :=
      Finset.exists_mem_eq_sup Finset.univ ⟨(zeroCap : CapacityGraph (Fin n) W), Finset.mem_univ _⟩ q₂
    have hT : ((Finset.univ.sup q₂ : ℕ) : ℝ) ≤
        (8192 * 83329 + 1) * Real.sqrt n * (logP n W : ℝ) ^ 3 := by
      rw [hH']
      exact hq₂ H'
    have hL : (1 : ℝ) ≤ (logP n W : ℝ) := by exact_mod_cast one_le_logP n W
    have hsq : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    have h35 : (logP n W : ℝ) ^ 3 ≤ (logP n W : ℝ) ^ 5 := pow_le_pow_right₀ hL (by norm_num)
    push_cast
    calc (q₁ : ℝ) + ((Finset.univ.sup q₂ : ℕ) : ℝ)
        ≤ 2 ^ 84 * Real.sqrt n * (logP n W : ℝ) ^ 5 +
            (8192 * 83329 + 1) * Real.sqrt n * (logP n W : ℝ) ^ 3 := add_le_add hq₁ hT
      _ ≤ 2 ^ 84 * Real.sqrt n * (logP n W : ℝ) ^ 5 +
            (8192 * 83329 + 1) * Real.sqrt n * (logP n W : ℝ) ^ 5 := by gcongr
      _ = (2 ^ 84 + 8192 * 83329 + 1) * Real.sqrt n * (logP n W : ℝ) ^ 5 := by ring
  · intro G
    have h := le_successProbOn_seqAlg (A := A) (B := B) (h₀ := (zeroCap : CapacityGraph (Fin n) W)) capacityRead Good
      (fun G H => ApproximatesCuts G.toWeighted H.toWeighted) hqT G
      (pA := 99 / 100) (pB := 9 / 10) (by norm_num) (hA G) (fun H hH => hB H G hH)
    linarith

/-- **Theorem 1** (the plan's `Target`): there are universal `C > 0` and `d`
(`C = 2^84 + 8192 · 83329 + 1`, `d = 5`) such that for all `n ≥ 2` and `W` one native quantum
algorithm with `q ≤ C √n logP(n, W)^d` cut queries returns, with error at most `1/3` on every
`G : CapacityGraph (Fin n) W`, a minimum proper shore and its exact cut value. -/
theorem weightedGlobalMinCut_upper : Target :=
  ⟨2 ^ 84 + 8192 * 83329 + 1, 5, by norm_num, fun n W hn => by
    obtain ⟨q, Work, hF, hD, T, hq, hT⟩ := weightedGlobalMinCut_explicit n W hn
    exact ⟨q, Work, hF, hD, T, hq, hT.mono (by norm_num)⟩⟩

/-- **The quantum query complexity** of weighted global minimum cut (shore and value), from the
witness of `weightedGlobalMinCut_upper`: at most `C √n logP(n, W)^d` at error `1/3`. -/
theorem weightedGlobalMinCut_complexity :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ (n W : ℕ), 2 ≤ n →
      ∃ q : ℕ, (q : ℝ) ≤ C * Real.sqrt n * (logP n W : ℝ) ^ d ∧
        quantumComplexity (capacityRead (n := n) (W := W)) Good (1 / 3) ≤ q := by
  obtain ⟨C, d, hC, h⟩ := weightedGlobalMinCut_upper
  refine ⟨C, d, hC, fun n W hn => ?_⟩
  obtain ⟨q, Work, hF, hD, T, hq, hT⟩ := h n W hn
  exact ⟨q, hq, quantumComplexity_le hT⟩

end

end CutQueryComplexity.Quantum.WeightedGlobalMinCut
