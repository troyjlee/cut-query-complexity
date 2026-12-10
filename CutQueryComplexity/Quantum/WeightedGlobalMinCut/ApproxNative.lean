import CutQueryComplexity.Quantum.WeightedGlobalMinCut.ApproxTree
import CutQueryComplexity.StarContraction2022.Quantum.RandomizedCompiler
import CutQueryComplexity.StarContraction2022.Quantum.CutProduct

set_option autoImplicit false

/-! # The second deliverable: the approximate graph by native cut queries

`approxAlg n W = compileProductAlg n W (randomizedAlg (approxTree n W))`: the randomized product
tree of `ApproxTree.lean`, compiled exactly (the same output law) to native cut queries, `12
productBits n W` native queries per product.

* `budget_le`: `approxBudget n W · 12 productBits n W ≤ 2^83 (⌊√n⌋ + 1) logP(n, W)^5` for
  `n ≥ 2`. The bucket count `k = ⌊√n⌋ + 1` and the number of test columns `spCols n k` are
  `O(√n)`; the number of layers, the number of hashing passes, the number of hashes per pass,
  the grid exponent and the power-iteration count are `O(logP)`; the bit width of the numerators
  is `O(logP²)`; one product costs `12 productBits n W = O(logP)` native queries.
* `approxCuts_explicit`, **`approxCuts_upper`**: universal `C = 2^84`, `d = 5`: for all `n ≥ 2`
  and `W`, one native algorithm with `q ≤ C √n logP^d` queries outputs, on every `G`, a capacity
  graph `H` with `ApproximatesCuts G.toWeighted H.toWeighted` with probability at least `99/100`.

`approxWork.instDecidableEq` exports the workspace equality used by `approxAlg`, so that importing
modules (also under `open scoped Classical`) elaborate statements about `approxAlg` with the same
instance.
-/

open scoped ENNReal
open QuantumQueryComplexity
open CutQueryComplexity.StarContraction2022.Quantum
open CutQueryComplexity.Probability

namespace CutQueryComplexity.Quantum.WeightedGlobalMinCut

noncomputable section

/-! ## The budget -/

section Budget

variable {n W : ℕ}

theorem pow_logP_bounds (n W : ℕ) (hn : 1 ≤ n) :
    Nat.clog 2 n + 1 ≤ logP n W ∧ Nat.clog 2 (W * n + 1) + 1 ≤ logP n W ∧ n ≤ 2 ^ logP n W ∧
      2 ≤ logP n W := by
  have hle1 : n ≤ 2 * n * (W + 1) := by nlinarith
  have hle2 : W * n + 1 ≤ 2 * n * (W + 1) := by nlinarith
  have h1 := Nat.clog_mono_right 2 hle1
  have h2 := Nat.clog_mono_right 2 hle2
  have h3 := Nat.le_pow_clog (by norm_num : 1 < 2) (2 * n * (W + 1))
  have h4 : 1 ≤ Nat.clog 2 (2 * n * (W + 1)) := by
    by_contra hc
    have h0 : Nat.clog 2 (2 * n * (W + 1)) = 0 := by omega
    rw [h0] at h3
    nlinarith
  refine ⟨by unfold logP; omega, by unfold logP; omega, ?_, by unfold logP; omega⟩
  calc n ≤ 2 * n * (W + 1) := hle1
    _ ≤ 2 ^ Nat.clog 2 (2 * n * (W + 1)) := h3
    _ ≤ 2 ^ logP n W := Nat.pow_le_pow_right (by norm_num) (by unfold logP; omega)

theorem apxK_le (hn : 2 ≤ n) : apxK n ≤ n := by
  unfold apxK
  have h := Nat.sqrt_lt_self (show 1 < n by omega)
  omega

theorem ceil_div_apxK_le (n : ℕ) : (n + apxK n - 1) / apxK n ≤ apxK n := by
  unfold apxK
  have h := Nat.lt_succ_sqrt n
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  rw [Nat.succ_eq_add_one] at h
  generalize (n.sqrt + 1) * (n.sqrt + 1) = t at h ⊢
  omega

theorem spCols_le (n : ℕ) : spCols n (apxK n) ≤ 2 ^ 37 * apxK n := by
  unfold spCols
  have h := ceil_div_apxK_le n
  have hk := apxK_pos n
  calc (8 * ((n + apxK n - 1) / apxK n) + 1) * 10 ^ 10 ≤ (8 * apxK n + 1) * 10 ^ 10 := by gcongr
    _ ≤ 9 * apxK n * 10 ^ 10 := by nlinarith
    _ ≤ 2 ^ 37 * apxK n := by nlinarith

theorem budget_le (hn : 2 ≤ n) :
    approxBudget n W * (12 * productBits n W) ≤ 2 ^ 83 * apxK n * logP n W ^ 5 := by
  obtain ⟨hcn, hcw, hn2, hL2⟩ := pow_logP_bounds n W (by omega)
  set L := logP n W with hLdef
  have hR1 : 1 ≤ apxK n := apxK_pos n
  have hRL : apxK n ≤ 2 ^ L := (apxK_le hn).trans hn2
  have hLL : L ≤ 2 ^ L := (Nat.lt_two_pow_self).le
  have hL1 : 1 ≤ L := by omega
  -- the number of layers and passes
  have hm : layerCount n ≤ 4000000 * L := by rw [layerCount_eq]; omega
  have hhp : hashPasses n W ≤ L := by unfold hashPasses; omega
  -- hashes per pass
  have hT : apxT n W ≤ 20 * L := by
    have hb : 200 * layerCount n * hashPasses n W * n ^ 2 ≤ 2 ^ (30 + 4 * L) := by
      calc 200 * layerCount n * hashPasses n W * n ^ 2 ≤ 2 ^ 8 * (2 ^ 22 * 2 ^ L) * 2 ^ L * (2 ^ L) ^ 2 := by
            gcongr
            · norm_num
            · calc layerCount n ≤ 4000000 * L := hm
                _ ≤ 2 ^ 22 * 2 ^ L := by gcongr; norm_num
            · exact hhp.trans hLL
        _ = 2 ^ (30 + 4 * L) := by ring
    have := Nat.clog_le_of_le_pow hb
    unfold apxT; omega
  -- the grid exponent
  have hcols := spCols_le n
  have hK : apxKappa n ≤ 37 * L := by
    have hb : 200 * layerCount n * n * spCols n (apxK n) ≤ 2 ^ (67 + 3 * L) := by
      calc 200 * layerCount n * n * spCols n (apxK n) ≤ 2 ^ 8 * (2 ^ 22 * 2 ^ L) * 2 ^ L * (2 ^ 37 * 2 ^ L) := by
            gcongr
            · norm_num
            · calc layerCount n ≤ 4000000 * L := hm
                _ ≤ 2 ^ 22 * 2 ^ L := by gcongr; norm_num
            · exact hcols.trans (by gcongr)
        _ = 2 ^ (67 + 3 * L) := by ring
    have := Nat.clog_le_of_le_pow hb
    unfold apxKappa; omega
  have hσ : spSigma n W ≤ 4 * L := by unfold spSigma; omega
  have hcl : Nat.clog 2 (spCols n (apxK n)) ≤ 37 + L := by
    apply Nat.clog_le_of_le_pow
    calc spCols n (apxK n) ≤ 2 ^ 37 * (apxK n) := hcols
      _ ≤ 2 ^ 37 * 2 ^ L := by gcongr
      _ = 2 ^ (37 + L) := by ring
  have hit : spIters n W (apxK n) (apxKappa n) ≤ 87 * L := by unfold spIters; omega
  have hbits : ∀ s ≤ spIters n W (apxK n) (apxKappa n), spBits n W (apxKappa n) s ≤ 739 * L ^ 2 := by
    intro s hs
    unfold spBits
    have h1 : (2 * s + 1) * spSigma n W ≤ (175 * L) * (4 * L) := Nat.mul_le_mul (by omega) hσ
    have hLsq : L ≤ L ^ 2 := Nat.le_self_pow two_ne_zero L
    have h2 : (175 * L) * (4 * L) = 700 * L ^ 2 := by ring
    omega
  have hcol : colCost n W (apxK n) (apxKappa n) ≤ 2 ^ 18 * L ^ 3 := by
    unfold colCost
    calc ∑ s ∈ Finset.range (spIters n W (apxK n) (apxKappa n) + 1), 4 * spBits n W (apxKappa n) s
        ≤ ∑ _s ∈ Finset.range (spIters n W (apxK n) (apxKappa n) + 1), 4 * (739 * L ^ 2) :=
          Finset.sum_le_sum fun s hs => by
            have := hbits s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)); omega
      _ = (spIters n W (apxK n) (apxKappa n) + 1) * (4 * (739 * L ^ 2)) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ (88 * L) * (4 * (739 * L ^ 2)) := by gcongr; omega
      _ = 260128 * L ^ 3 := by ring
      _ ≤ 2 ^ 18 * L ^ 3 := by gcongr; norm_num
  have hspec : specBudget n W (apxK n) (apxKappa n) ≤ 2 ^ 56 * (apxK n * L ^ 3) := by
    unfold specBudget
    have h1 : spCols n (apxK n) * colCost n W (apxK n) (apxKappa n) ≤
        (2 ^ 37 * apxK n) * (2 ^ 18 * L ^ 3) := Nat.mul_le_mul hcols hcol
    have h2 : 1 ≤ apxK n * L ^ 3 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h3 : (2 ^ 37 * apxK n) * (2 ^ 18 * L ^ 3) = 2 ^ 55 * (apxK n * L ^ 3) := by ring
    omega
  have hhash : hashPasses n W * (apxT n W * apxK n + 1) ≤ 21 * (apxK n * L ^ 3) := by
    have h1 : apxT n W * apxK n + 1 ≤ 21 * L * apxK n := by nlinarith
    calc hashPasses n W * (apxT n W * apxK n + 1) ≤ L * (21 * L * apxK n) := Nat.mul_le_mul hhp h1
      _ = 21 * (apxK n * L ^ 2) := by ring
      _ ≤ 21 * (apxK n * L ^ 3) := by gcongr; omega
  have hlayer : layerBudget n W ≤ 2 ^ 57 * (apxK n * L ^ 3) := by
    unfold layerBudget
    omega
  have hpb : productBits n W ≤ L := by unfold productBits; omega
  calc approxBudget n W * (12 * productBits n W)
      ≤ (4000000 * L * (2 ^ 57 * (apxK n * L ^ 3))) * (12 * L) := by
        unfold approxBudget
        exact Nat.mul_le_mul (Nat.mul_le_mul hm hlayer) (by omega)
    _ = (4000000 * 12 * 2 ^ 57) * (apxK n * L ^ 5) := by ring
    _ ≤ 2 ^ 83 * (apxK n * L ^ 5) := by gcongr; norm_num
    _ = 2 ^ 83 * apxK n * L ^ 5 := by ring

end Budget

/-! ## The native algorithm -/

/-- Capacity graphs are compared through their tables. -/
instance capacityGraphDecidableEq {V : Type} [Fintype V] [DecidableEq V] {W : ℕ} :
    DecidableEq (CapacityGraph V W) :=
  fun G H => decidable_of_iff (G.w = H.w) ⟨fun h => CapacityGraph.ext h, fun h => h ▸ rfl⟩

local instance productAnswerInhabited (n W : ℕ) : Inhabited (ProductAnswer n W) :=
  ⟨productZero n W⟩

local instance qBasisDecidableEq {I A D : Type} [DecidableEq I] [DecidableEq A] [DecidableEq D] :
    DecidableEq (QBasis I A D) :=
  inferInstanceAs (DecidableEq (Option I × Option A × D))

local instance approxWorkDecidableEq {I A D : Type} [DecidableEq I] [DecidableEq A]
    [DecidableEq D] : DecidableEq (QBasis I A D × A) :=
  inferInstanceAs (DecidableEq ((Option I × Option A × D) × A))

/-- The workspace of the compiled approximation. -/
abbrev approxWork (n W : ℕ) : Type :=
  QBasis (Finset (Fin n)) (ProductAnswer n W) (randomizedWork (approxTree n W)) × ProductAnswer n W

/-- The workspace equality of the compiled approximation, exported. -/
instance approxWork.instDecidableEq (n W : ℕ) : DecidableEq (approxWork n W) :=
  approxWorkDecidableEq

/-- **The native approximation algorithm**: `approxTree`, compiled exactly. It depends on `n, W`
only. -/
def approxAlg (n W : ℕ) : CutQAlg n W (CapacityGraph (Fin n) W) (approxWork n W) :=
  compileProductAlg n W (randomizedAlg (approxTree n W)) (approxBudget n W)

theorem approxAlg_prob {n W : ℕ} (G : CapacityGraph (Fin n) W) (o : CapacityGraph (Fin n) W) :
    (approxAlg n W).prob (capacityRead G) (approxBudget n W * (12 * productBits n W)) o =
      (((RTree.run (productRead G) (approxTree n W)).map Prod.fst) o).toReal := by
  rw [approxAlg, compileProductAlg_prob, randomizedAlg_prob]

open scoped Classical in
/-- The compiled algorithm succeeds with the tree's probability. -/
theorem approxAlg_success {n W : ℕ} (G : CapacityGraph (Fin n) W) :
    99 / 100 ≤ successProbOn (approxAlg n W) (approxBudget n W * (12 * productBits n W))
      capacityRead (fun G H => ApproximatesCuts G.toWeighted H.toWeighted) G := by
  have hsucc : successProbOn (approxAlg n W) (approxBudget n W * (12 * productBits n W))
      capacityRead (fun G H => ApproximatesCuts G.toWeighted H.toWeighted) G =
      (mass ((approxTree n W).eval (productRead G))
        (fun H => ApproximatesCuts G.toWeighted H.toWeighted)).toReal := by
    unfold successProbOn
    rw [goodProb_eq_sum]
    change (∑ o, if ApproximatesCuts G.toWeighted o.toWeighted then
      (approxAlg n W).prob (capacityRead G) (approxBudget n W * (12 * productBits n W)) o
        else 0) = _
    simp_rw [approxAlg_prob]
    rw [← RandomizedCompiler.pmf_event_toReal]
    rfl
  rw [hsucc]
  have h := success_of_failure_le ((approxTree n W).eval (productRead G))
    (fun H => ApproximatesCuts G.toWeighted H.toWeighted) (ε := 1 / 100) (by norm_num) (by
      refine (approxTree_spec n W G).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      simp)
  linarith

/-- The query count of `approxAlg`: at most `2^84 √n logP(n, W)^5` for `n ≥ 2`. -/
theorem approxAlg_queries_le {n W : ℕ} (hn : 2 ≤ n) :
    ((approxBudget n W * (12 * productBits n W) : ℕ) : ℝ) ≤
      2 ^ 84 * Real.sqrt n * (logP n W : ℝ) ^ 5 := by
  have h := budget_le (W := W) hn
  have h' : ((approxBudget n W * (12 * productBits n W) : ℕ) : ℝ) ≤
      2 ^ 83 * (apxK n : ℝ) * (logP n W : ℝ) ^ 5 := by exact_mod_cast h
  have hsq : (1 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    exact_mod_cast (show 1 ≤ n by omega)
  have hR : (apxK n : ℝ) ≤ 2 * Real.sqrt n := by
    unfold apxK
    push_cast
    have h1 := Real.nat_sqrt_le_real_sqrt (a := n)
    linarith
  have hL : (0 : ℝ) ≤ (logP n W : ℝ) ^ 5 := by positivity
  calc ((approxBudget n W * (12 * productBits n W) : ℕ) : ℝ)
      ≤ 2 ^ 83 * (apxK n : ℝ) * (logP n W : ℝ) ^ 5 := h'
    _ ≤ 2 ^ 83 * (2 * Real.sqrt n) * (logP n W : ℝ) ^ 5 := by gcongr
    _ = 2 ^ 84 * Real.sqrt n * (logP n W : ℝ) ^ 5 := by ring

open scoped Classical in
/-- The second deliverable with its constants `C = 2^84`, `d = 5` (`approxCuts_upper`). -/
theorem approxCuts_explicit (n W : ℕ) (hn : 2 ≤ n) :
    ∃ (q : ℕ) (Work : Type) (_ : Fintype Work) (_ : DecidableEq Work)
      (T : CutQAlg n W (CapacityGraph (Fin n) W) Work),
      (q : ℝ) ≤ 2 ^ 84 * Real.sqrt n * (logP n W : ℝ) ^ 5 ∧
      ∀ G : CapacityGraph (Fin n) W,
        99 / 100 ≤ successProbOn T q capacityRead
          (fun G H => ApproximatesCuts G.toWeighted H.toWeighted) G :=
  ⟨approxBudget n W * (12 * productBits n W), approxWork n W, _, _, approxAlg n W,
    approxAlg_queries_le hn, fun G => approxAlg_success G⟩

open scoped Classical in
/-- **The second deliverable.** There are universal `C > 0` and `d` (`C = 2^84`, `d = 5`) such
that for all `n ≥ 2` and `W` one native algorithm `T`, fixed by `n, W`, with
`q ≤ C √n logP(n, W)^d` cut queries outputs, on every `G : CapacityGraph (Fin n) W`, a capacity
graph `H` with `ApproximatesCuts G.toWeighted H.toWeighted` (`97 c_G ≤ 100 c_H ≤ 103 c_G` on
every shore) with probability at least `99/100`. -/
theorem approxCuts_upper :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ (n W : ℕ), 2 ≤ n →
      ∃ (q : ℕ) (Work : Type) (_ : Fintype Work) (_ : DecidableEq Work)
        (T : CutQAlg n W (CapacityGraph (Fin n) W) Work),
        (q : ℝ) ≤ C * Real.sqrt n * (logP n W : ℝ) ^ d ∧
        ∀ G : CapacityGraph (Fin n) W,
          99 / 100 ≤ successProbOn T q capacityRead
            (fun G H => ApproximatesCuts G.toWeighted H.toWeighted) G :=
  ⟨2 ^ 84, 5, by positivity, approxCuts_explicit⟩

end

end CutQueryComplexity.Quantum.WeightedGlobalMinCut
