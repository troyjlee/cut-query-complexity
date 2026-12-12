import CutQueryComplexity.MatVecLowerBound.Endpoint
import CutQueryComplexity.Probability.Truncation

/-!
# Theorem 45 with expected cost

`Target` counts queries in the worst case over the coins: some run of positive probability makes at
least `κ n / log n` queries. `TargetExpected` asks for more: the expected number of queries
(`RTree.expectedQueries`, the library's expected actual query count) is at least `κ n / log n` on some
graph of the family. The family, its facts and the hypothesis on the algorithm are those of `Target`.
`target_of_targetExpected` shows that the expected form implies `Target`, since the expected cost is at
most the cost of some run of positive probability (`RTree.exists_mem_support_expectedQueries_le`).

An `RTree` has a finite worst-case budget `q`. `TargetExpected` covers every such algorithm, for every
`q`, and its bound does not depend on `q`; an algorithm with no worst-case budget at all is outside the
model.

**Proof** (`disjFamily_lower_expected`). Let `T` have error at most `1/3` on `disjFamily m e`, let `B` be
the largest expected cost of `T` over the family, which is finite, and let `k = ⌊10 B⌋`. Truncating `T` at
`k` queries (`RTree.truncate`) and reading an abort as the output `0` adds at most `1/10` to the error,
by Markov's inequality with the denominator `k + 1 > 10 B` (`RTree.successProb_truncate_getD`). The
truncated tree has budget `k` and error at most `1/3 + 1/10 = 13/30`. The reduction at error `13/30`
(`exists_cost_publicCoin_of_error`) gives a public-coin protocol for disjointness on `m²` bits with error
`13/30` and cost at most `k · 12 m L`, with `L = ⌈log₂(m + 1)⌉`, and majority over `109` runs brings the
error back to `1/3` (`hasPublicCoin_amplify_thirteen_thirtieths`). So `a m² ≤ 109 · 12 k m L`, and since
`k ≤ 10 B`, `a m ≤ 13080 B L`. As in `disjFamily_lower`, `L log 2 ≤ log n` and `n ≤ 4m`, so with
`κ = a log 2 / 52320`,

`κ n ≤ a m log 2 / 13080 ≤ B L log 2 ≤ B log n`.
-/

namespace CutQueryComplexity

open Probability
open scoped ENNReal

namespace RTree

variable {I A O : Type} {q : ℕ}

/-- The expected number of queries is at most the number of queries of some run of positive
probability. -/
theorem exists_mem_support_expectedQueries_le (T : RTree I A O q) (read : I → A) :
    ∃ p ∈ (T.run read).support, (T.expectedQueries read).toReal ≤ (p.2 : ℝ) := by
  obtain ⟨k, -, hk, hatt⟩ := exists_maxCost T (fun (_ : Unit) => read) {()}
  have hE : T.expectedQueries read ≤ (k : ℝ≥0∞) := by
    calc T.expectedQueries read
        ≤ ∑' p, T.run read p * (k : ℝ≥0∞) := by
          refine ENNReal.tsum_le_tsum fun p => ?_
          by_cases hp : p ∈ (T.run read).support
          · exact mul_le_mul le_rfl (by exact_mod_cast hk () (Finset.mem_singleton_self _) p hp)
              (by positivity) (by positivity)
          · have hz : T.run read p = 0 := by
              simpa only [PMF.mem_support_iff, not_not] using hp
            simp [hz]
      _ = (k : ℝ≥0∞) := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hEr : (T.expectedQueries read).toReal ≤ k := by
    simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top k) hE
  rcases hatt with h0 | ⟨_, -, p, hp, hpk⟩
  · obtain ⟨p, hp⟩ := (T.run read).support_nonempty
    exact ⟨p, hp, hEr.trans (by simp [h0])⟩
  · exact ⟨p, hp, hEr.trans (by rw [hpk])⟩

/-- **Truncation by Markov's inequality.** If `T` succeeds with probability at least `1 - δ` and its
expected number of queries is at most `(k + 1) η`, then `T` truncated at `k` queries, with an abort read
as the output `o₀`, succeeds with probability at least `1 - (δ + η)`. -/
theorem successProb_truncate_getD (T : RTree I A O q) (k : ℕ) (read : I → A) (Good : O → Prop)
    (o₀ : O) {δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hT : 1 - δ ≤ T.successProb read Good)
    (hcost : T.expectedQueries read ≤ ENNReal.ofReal ((k + 1) * η)) :
    1 - (δ + η) ≤ ((T.truncate k).map fun o => o.getD o₀).successProb read Good := by
  rw [successProb_eq, eval_map]
  apply success_of_failure_le _ _ (add_nonneg hδ hη)
  rw [mass_map]
  have hg := failure_le_of_success (T.eval read) Good hδ
    (by simpa only [mass, ← successProb_eq] using hT)
  have hc : T.expectedQueries read ≤ (k + 1 : ℝ≥0∞) * ENNReal.ofReal η := by
    refine hcost.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  rw [ENNReal.ofReal_add hδ hη]
  refine le_trans (mass_mono _ fun o ho => ?_) (truncate_failure_le T k read Good hg hc)
  cases o with
  | none => simp
  | some v => simpa using ho

end RTree

namespace MatVecLowerBound

open Finset CommunicationComplexity CommunicationComplexity.Examples

/-- **Theorem 45, expected cost.** `Target` with the expected number of queries in place of the
number of queries of a run of positive probability: the expected number of queries of every algorithm
that is correct with probability `2/3` on every graph of the family is at least `κ n / log n` on some
graph of the family. -/
def TargetExpected : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ (W : ℕ) (𝒢 : Set (CapacityGraph (Fin n) W)) (L : Finset (Finset (Fin n)))
      (H : CapacityGraph (Fin n) W),
      W ≤ 76 * n ^ 2 ∧ FamilyFacts 𝒢 L H ∧
      ∀ (q : ℕ) (T : MVTree n q),
        T.SolvesWithError (fun G : 𝒢 => matVecRead G.1)
          (fun G o => (o : ℝ) = mincutValue G.1.toWeighted) (1 / 3) →
        ∃ G ∈ 𝒢, κ * (n : ℝ) ≤ (T.expectedQueries (matVecRead G)).toReal * Real.log n

/-- `TargetExpected` with `FamilyFacts`, `matVecRead` and `RTree.expectedQueries` unfolded. -/
theorem targetExpected_iff_unfolded : TargetExpected ↔
    ∃ κ : ℝ, 0 < κ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ (W : ℕ) (𝒢 : Set (CapacityGraph (Fin n) W)) (L : Finset (Finset (Fin n)))
        (H : CapacityGraph (Fin n) W),
        W ≤ 76 * n ^ 2 ∧
        (2 * L.card ≤ n ∧ (∀ S ∈ L, S.card = 2) ∧ H.toWeighted.edgeCount ≤ 2 * n ∧
          ∀ G ∈ 𝒢, G.toWeighted.support.Connected ∧
            (∀ S, IsMinCut G.toWeighted S → S ∈ L ∨ Sᶜ ∈ L) ∧
            ∀ X, 99 * H.cut X ≤ 100 * G.cut X ∧ G.cut X ≤ H.cut X) ∧
        ∀ (q : ℕ) (T : RTree (Finset (Fin n)) (Fin n → ℕ) ℕ q),
          T.SolvesWithError (fun (G : 𝒢) (x : Finset (Fin n)) (v : Fin n) => ∑ u ∈ x, (G.1.w u v : ℕ))
            (fun G o => (o : ℝ) = mincutValue G.1.toWeighted) (1 / 3) →
          ∃ G ∈ 𝒢, κ * (n : ℝ) ≤
            (∑' p, T.run (fun x v => ∑ u ∈ x, (G.w u v : ℕ)) p * (p.2 : ℝ≥0∞)).toReal * Real.log n :=
  Iff.rfl

/-- **The expected form implies `Target`**, with the same `κ` and `n₀`: the expected number of queries
is at most the number of queries of some run of positive probability. -/
theorem target_of_targetExpected (h : TargetExpected) : Target := by
  obtain ⟨κ, hκ, n₀, hn⟩ := h
  refine ⟨κ, hκ, n₀, fun n hn₀ => ?_⟩
  obtain ⟨W, 𝒢, L, H, hW, hF, hT⟩ := hn n hn₀
  refine ⟨W, 𝒢, L, H, hW, hF, fun q T hsolve => ?_⟩
  obtain ⟨G, hG, hE⟩ := hT q T hsolve
  obtain ⟨p, hp, hle⟩ := RTree.exists_mem_support_expectedQueries_le T (matVecRead G)
  exact ⟨G, hG, p, hp, hE.trans (mul_le_mul_of_nonneg_right hle (Real.log_natCast_nonneg n))⟩

/-- **Amplification from `13/30` to `1/3`**: majority of `109` runs, since
`2 · 13/30 · (221/225)^54 ≤ 1/3` (the communication library's `HasPublicCoinProtocol.amplify`). -/
theorem hasPublicCoin_amplify_thirteen_thirtieths {X Y : Type*} {P : Problem X Y} {c : ℕ}
    (h : HasPublicCoinProtocol P (13 / 30) c) : HasPublicCoinProtocol P (1 / 3) (109 * c) := by
  refine (h.amplify (by norm_num) (by norm_num) 54).mono ?_ (by norm_num)
  norm_num

/-- **Theorem 45 with expected cost, for the explicit family.** For `m ≥ m₀` and `e ≤ 1`, the expected
number of matrix-vector queries of every randomized algorithm that computes the minimum cut value with
probability at least `2/3` on every graph of `disjFamily m e` is at least `κ n / log n` on some graph of
the family, where `n = 2m + 1 + e`. -/
theorem disjFamily_lower_expected : ∃ κ : ℝ, 0 < κ ∧ ∃ m₀ : ℕ, ∀ m e : ℕ, m₀ ≤ m → e ≤ 1 →
    ∀ (q : ℕ) (T : MVTree (2 * m + 1 + e) q),
      T.SolvesWithError (fun G : disjFamily m e => matVecRead G.1)
        (fun G o => (o : ℝ) = mincutValue G.1.toWeighted) (1 / 3) →
      ∃ G ∈ disjFamily m e,
        κ * ((2 * m + 1 + e : ℕ) : ℝ) ≤
          (T.expectedQueries (matVecRead G)).toReal * Real.log ((2 * m + 1 + e : ℕ) : ℝ) := by
  classical
  obtain ⟨a, ha, N₀, hdisj⟩ := disjointness_publicCoin_linear
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨a * Real.log 2 / 52320, div_pos (mul_pos ha hlog2) (by norm_num), N₀ + 1,
    fun m e hm0 he q T hT => ?_⟩
  have hm : 1 ≤ m := by omega
  have hmN : N₀ ≤ m * m := (show N₀ ≤ m by omega).trans (Nat.le_mul_of_pos_left m hm)
  -- The graph of the family with the largest expected cost `B`.
  let E : BoolMat m × BoolMat m → ℝ := fun Y =>
    (T.expectedQueries (matVecRead (finGadget m e (prodMat Y.1 Y.2) (admissible_prodMat _ _)))).toReal
  obtain ⟨Y, -, hY⟩ := Finset.exists_max_image univ E univ_nonempty
  have hB0 : 0 ≤ E Y := ENNReal.toReal_nonneg
  -- Truncate at `k = ⌊10 B⌋`; the expected cost is at most `B < (k + 1) / 10`.
  have hcost : ∀ G ∈ disjFamily m e, T.expectedQueries (matVecRead G) ≤
      ENNReal.ofReal ((⌊10 * E Y⌋₊ + 1) * (1 / 10)) := by
    rintro G ⟨Ya, Yb, rfl⟩
    have hfin := ne_top_of_le_ne_top (ENNReal.natCast_ne_top q)
      (RTree.expectedQueries_le_budget T (matVecRead (finGadget m e (prodMat Ya Yb)
        (admissible_prodMat Ya Yb))))
    rw [← ENNReal.ofReal_toReal hfin]
    refine ENNReal.ofReal_le_ofReal ((hY (Ya, Yb) (mem_univ _)).trans ?_)
    have := Nat.lt_floor_add_one (10 * E Y)
    linarith
  set k := ⌊10 * E Y⌋₊ with hk
  let T' : MVTree (2 * m + 1 + e) k := (T.truncate k).map fun o => o.getD 0
  have hT' : T'.SolvesWithError (fun G : disjFamily m e => matVecRead G.1)
      (fun G o => (o : ℝ) = mincutValue G.1.toWeighted) (13 / 30) := fun G =>
    le_trans (by norm_num) (RTree.successProb_truncate_getD T k (matVecRead G.1) _ 0
      (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 10) (hT G) (hcost G.1 G.2))
  -- The reduction at error `13/30`, then amplification back to `1/3`.
  obtain ⟨k', -, hk'att, hpc⟩ := exists_cost_publicCoin_of_error hm T' hT'
  have hk'k : k' ≤ k := by
    rcases hk'att with h0 | ⟨G, -, p, hp, rfl⟩
    · omega
    · exact RTree.cost_le T' _ hp
  have hlin := hdisj (m * m) hmN _ (hasPublicCoin_amplify_thirteen_thirtieths hpc)
  push_cast at hlin
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hkB : (k' : ℝ) ≤ 10 * E Y :=
    (Nat.cast_le.mpr hk'k).trans (Nat.floor_le (by positivity))
  have hL0 : (0 : ℝ) ≤ bitLen m := Nat.cast_nonneg _
  have h1 : a * m ≤ 13080 * E Y * bitLen m := by
    refine le_of_mul_le_mul_right ?_ hm'
    calc a * m * m = a * ((m : ℝ) * m) := by ring
      _ ≤ 109 * (k' * (12 * m * bitLen m)) := hlin
      _ ≤ 109 * (10 * E Y * (12 * m * bitLen m)) := by gcongr
      _ = 13080 * E Y * bitLen m * m := by ring
  refine ⟨_, ⟨Y.1, Y.2, rfl⟩, ?_⟩
  change a * Real.log 2 / 52320 * _ ≤ E Y * _
  have hn4 : ((2 * m + 1 + e : ℕ) : ℝ) ≤ 4 * m := by
    have : 2 * m + 1 + e ≤ 4 * m := by omega
    exact_mod_cast this
  have hL := bitLen_mul_log_two_le hm (show 2 * m + 1 ≤ 2 * m + 1 + e by omega)
  have h2 := mul_le_mul_of_nonneg_right h1 hlog2.le
  calc a * Real.log 2 / 52320 * ((2 * m + 1 + e : ℕ) : ℝ)
      ≤ a * Real.log 2 / 52320 * (4 * m) :=
        mul_le_mul_of_nonneg_left hn4 (div_pos (mul_pos ha hlog2) (by norm_num)).le
    _ ≤ E Y * (bitLen m * Real.log 2) := by nlinarith
    _ ≤ E Y * Real.log ((2 * m + 1 + e : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hL hB0

/-- **Theorem 45 with expected cost.** The expected number of matrix-vector queries of every
randomized algorithm that computes the minimum cut value with probability at least `2/3` on every graph
of the family is at least `κ n / log n` on some graph of the family. The witnesses are those of
`matVec_lower_bound`: for `n = 2m + 1 + e` with `e ≤ 1`, the family `disjFamily m e`, the list
`finPairs m e` and the graph `finH m e` (`disjFamily_lower_expected`). -/
theorem matVec_lower_bound_expected : TargetExpected := by
  obtain ⟨κ, hκ, m₀, hlow⟩ := disjFamily_lower_expected
  refine ⟨κ, hκ, 2 * m₀ + 4, fun n hn => ?_⟩
  obtain ⟨m, e, he, rfl⟩ : ∃ m e, e ≤ 1 ∧ n = 2 * m + 1 + e :=
    ⟨(n - 1) / 2, n - 1 - 2 * ((n - 1) / 2), by omega, by omega⟩
  have hm : 1 ≤ m := by omega
  exact ⟨301 * m ^ 2, disjFamily m e, finPairs m e, finH m e, weightBound_le m e,
    familyFacts_disj hm, fun q T hT => hlow m e (by omega) he q T hT⟩

end MatVecLowerBound

end CutQueryComplexity
