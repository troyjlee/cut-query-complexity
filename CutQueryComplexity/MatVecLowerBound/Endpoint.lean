import CutQueryComplexity.MatVecLowerBound.Reduction
import CommunicationComplexity.Examples.RandomizedDisjointness
import CutQueryComplexity.Primitive.Learn

/-!
# Theorem 45: the randomized matrix-vector lower bound for minimum cut

`matVec_lower_bound : Target`. Take the constants `a > 0` and `N₀` of the communication library's
randomized disjointness bound (`disjointness_publicCoin_linear`: every public-coin protocol for
disjointness on `N ≥ N₀` bits with error `1/3` has cost at least `a N`), and put
`κ = a log 2 / 48`, `m₀ = N₀ + 1` and `n₀ = 2 m₀ + 4`. For `n ≥ n₀`, write `n = 2m + 1 + e` with
`m = ⌊(n − 1)/2⌋` and `e ≤ 1`, so `m ≥ m₀`. The family is `disjFamily m e`, with the pairs `finPairs m e`, the graph
`finH m e` and capacities at most `W = 301 m² ≤ 76 n²`.

Let `T` have error at most `1/3` on the family, and let `k` be its largest query count of positive
probability. By the reduction (`exists_cost_publicCoin`), disjointness on `m²` bits has a public-coin
protocol of cost `k · 12 m L` with `L = ⌈log₂(m + 1)⌉`, so `a m² ≤ 12 k m L`, that is
`a m ≤ 12 k L`. In particular `k ≠ 0`, so some graph of the family has a run of positive probability
with exactly `k` queries. Since `2^L ≤ n` (`two_pow_bitLen_le`), `L log 2 ≤ log n`, and with `n ≤ 4m`,

`κ n = a log 2 · n / 48 ≤ a m log 2 / 12 ≤ k L log 2 ≤ k log n`.

`disjFamily_lower` states the bound for the explicit family `disjFamily m e`, indexed by `m ≥ m₀` and
`e ≤ 1`; `matVec_lower_bound` derives `Target` from it. `exists_exact_solver` shows that the hypothesis
of `Target` can be met: on every family of capacity graphs on `Fin n`, the deterministic tree
`singletonSolver n` queries the `n` singletons, which reveals every capacity, and outputs the minimum
cut of the learned graph with error `0`. So the bound is tight up to the factor `log n`.
-/

namespace CutQueryComplexity.MatVecLowerBound

open Finset CommunicationComplexity CommunicationComplexity.Examples

/-- `2^{⌈log₂(m + 1)⌉} ≤ n` when `m ≥ 1` and `2m + 1 ≤ n`. -/
theorem two_pow_bitLen_le {m n : ℕ} (hm : 1 ≤ m) (hn : 2 * m + 1 ≤ n) : 2 ^ bitLen m ≤ n := by
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (show 1 < m + 1 by omega)
  have hpos := Nat.clog_pos (b := 2) (by norm_num) (show 1 < m + 1 by omega)
  unfold bitLen
  obtain ⟨L, hL⟩ : ∃ L, Nat.clog 2 (m + 1) = L + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  rw [hL] at h ⊢
  have h' : 2 ^ L < m + 1 := by simpa using h
  rw [pow_succ]
  omega

/-- `⌈log₂(m + 1)⌉ · log 2 ≤ log n` when `m ≥ 1` and `2m + 1 ≤ n`. -/
theorem bitLen_mul_log_two_le {m n : ℕ} (hm : 1 ≤ m) (hn : 2 * m + 1 ≤ n) :
    (bitLen m : ℝ) * Real.log 2 ≤ Real.log n := by
  have h : ((2 ^ bitLen m : ℕ) : ℝ) ≤ n := by exact_mod_cast two_pow_bitLen_le hm hn
  push_cast at h
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) h

/-- **Theorem 45 for the explicit family.** For `m ≥ m₀` and `e ≤ 1`, some run of every randomized
algorithm that computes the minimum cut value with probability at least `2/3` on every graph of
`disjFamily m e` makes at least `κ n / log n` matrix-vector queries on some graph of the family, where
`n = 2m + 1 + e`. -/
theorem disjFamily_lower : ∃ κ : ℝ, 0 < κ ∧ ∃ m₀ : ℕ, ∀ m e : ℕ, m₀ ≤ m → e ≤ 1 →
    ∀ (q : ℕ) (T : MVTree (2 * m + 1 + e) q),
      T.SolvesWithError (fun G : disjFamily m e => matVecRead G.1)
        (fun G o => (o : ℝ) = mincutValue G.1.toWeighted) (1 / 3) →
      ∃ G ∈ disjFamily m e, ∃ p ∈ (T.run (matVecRead G)).support,
        κ * ((2 * m + 1 + e : ℕ) : ℝ) ≤ (p.2 : ℝ) * Real.log ((2 * m + 1 + e : ℕ) : ℝ) := by
  obtain ⟨a, ha, N₀, hdisj⟩ := disjointness_publicCoin_linear
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨a * Real.log 2 / 48, div_pos (mul_pos ha hlog2) (by norm_num), N₀ + 1,
    fun m e hm0 he q T hT => ?_⟩
  have hm : 1 ≤ m := by omega
  have hmN : N₀ ≤ m * m := (show N₀ ≤ m by omega).trans (Nat.le_mul_of_pos_left m hm)
  obtain ⟨k, -, hk, hpc⟩ := exists_cost_publicCoin hm T hT
  have hlin := hdisj (m * m) hmN _ hpc
  push_cast at hlin
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : a * m ≤ 12 * k * bitLen m := by nlinarith
  rcases hk with h0 | ⟨G, hG, p, hp, hpk⟩
  · subst h0
    have : (0 : ℝ) < a * m := by positivity
    simp at h1
    linarith
  refine ⟨G, hG, p, hp, ?_⟩
  rw [hpk]
  have hn4 : ((2 * m + 1 + e : ℕ) : ℝ) ≤ 4 * m := by
    have : 2 * m + 1 + e ≤ 4 * m := by omega
    exact_mod_cast this
  have hL := bitLen_mul_log_two_le hm (show 2 * m + 1 ≤ 2 * m + 1 + e by omega)
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have h2 := mul_le_mul_of_nonneg_right h1 hlog2.le
  calc a * Real.log 2 / 48 * ((2 * m + 1 + e : ℕ) : ℝ)
      ≤ a * Real.log 2 / 48 * (4 * m) :=
        mul_le_mul_of_nonneg_left hn4 (div_pos (mul_pos ha hlog2) (by norm_num)).le
    _ ≤ k * (bitLen m * Real.log 2) := by nlinarith
    _ ≤ k * Real.log ((2 * m + 1 + e : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hL hk0

/-- **Theorem 45.** Some run of every randomized algorithm that computes the minimum cut value with
probability at least `2/3` on every graph of the family makes at least `κ n / log n`
matrix-vector queries on some graph of the family. For `n = 2m + 1 + e` with `e ≤ 1`, the family is
`disjFamily m e`, the list `finPairs m e` and the graph `finH m e` (`disjFamily_lower`). -/
theorem matVec_lower_bound : Target := by
  obtain ⟨κ, hκ, m₀, hlow⟩ := disjFamily_lower
  refine ⟨κ, hκ, 2 * m₀ + 4, fun n hn => ?_⟩
  obtain ⟨m, e, he, rfl⟩ : ∃ m e, e ≤ 1 ∧ n = 2 * m + 1 + e :=
    ⟨(n - 1) / 2, n - 1 - 2 * ((n - 1) / 2), by omega, by omega⟩
  have hm : 1 ≤ m := by omega
  exact ⟨301 * m ^ 2, disjFamily m e, finPairs m e, finH m e, weightBound_le m e,
    familyFacts_disj hm, fun q T hT => hlow m e (by omega) he q T hT⟩

/-! ### The hypothesis can be met -/

/-- The minimum cut value of the graph with capacities `M u v`, as a natural number. -/
noncomputable def rowsMinCut {n : ℕ} (M : Fin n → Fin n → ℕ) : ℕ :=
  if h : (properShores (Fin n)).Nonempty then
    (properShores (Fin n)).inf' h fun S => ∑ u ∈ S, ∑ v ∈ Sᶜ, M u v
  else 0

theorem rowsMinCut_eq {n W : ℕ} (G : CapacityGraph (Fin n) W) :
    ((rowsMinCut fun u v => (G.w u v : ℕ)) : ℝ) = mincutValue G.toWeighted := by
  unfold rowsMinCut mincutValue
  split_ifs with h
  · rw [Finset.apply_inf'_eq_inf'_comp h (Nat.cast : ℕ → ℝ) Nat.mono_cast.map_inf]
    refine Finset.inf'_congr h rfl fun S _ => ?_
    rw [Function.comp_apply, CapacityGraph.toWeighted_cut]
    rfl
  · simp

/-- The singleton solver: query `{u}` for every vertex `u` (`DTree.queryAll`), which reveals every
capacity `w(u, v)`, then output the minimum cut value of the learned graph. -/
noncomputable def singletonSolver (n : ℕ) : DTree (Finset (Fin n)) (Fin n → ℕ) ℕ n :=
  ((DTree.queryAll (fun u : Fin n => ({u} : Finset (Fin n))) (fun _ _ => 0)).map
    rowsMinCut).cast (Fintype.card_fin n)

/-- The singleton solver makes exactly `n` queries and outputs the minimum cut value as a natural
number. -/
theorem singletonSolver_run {n W : ℕ} (G : CapacityGraph (Fin n) W) :
    (singletonSolver n).run (matVecRead G) = (rowsMinCut fun u v => (G.w u v : ℕ), n) := by
  rw [singletonSolver, DTree.run_cast, DTree.run_map, DTree.queryAll_run, Fintype.card_fin]
  congr 2

/-- **The hypothesis of Theorem 45 can be met.** On every family of capacity graphs on `Fin n`, the
deterministic tree that queries the `n` singletons `{u}`, which reveals every capacity `w(u, v)`, and
outputs the minimum cut value of the learned graph has error `0`. -/
theorem exists_exact_solver {n W : ℕ} (𝒢 : Set (CapacityGraph (Fin n) W)) :
    ∃ T : MVTree n n, T.SolvesWithError (fun G : 𝒢 => matVecRead G.1)
      (fun G o => (o : ℝ) = mincutValue G.1.toWeighted) 0 := by
  refine ⟨RTree.ofDeterministic (singletonSolver n), RTree.ofDeterministic_solves fun G => ?_⟩
  change (((singletonSolver n).run (matVecRead G.1)).1 : ℝ) = mincutValue G.1.toWeighted
  rw [singletonSolver_run]
  exact rowsMinCut_eq G.1

end CutQueryComplexity.MatVecLowerBound
