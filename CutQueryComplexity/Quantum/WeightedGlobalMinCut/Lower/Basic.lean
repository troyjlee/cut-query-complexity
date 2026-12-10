import CutQueryComplexity.Quantum.Model
import CutQueryComplexity.Problem.Basic

set_option autoImplicit false

/-! # Quantum lower bound for weighted global minimum cut: statements

The statements of `docs/QUANTUM_WEIGHTED_GLOBAL_MINCUT_LOWER_PLAN.md` (Theorem 2 of
[QGMC], in preparation). A graph with the *deficit promise* is a complete graph with edge
weights at least `8M` and capacities at most `13M` whose vertices all have weighted degree
`d = (10M+1)(n-1)`, except that a *marked* graph has exactly one vertex of degree `d - 2`.

`SequentialTarget` is the plan's full tradeoff in the weight scale `M`. It is stated here and proved
by `sequentialTarget` in `TradeoffEndpoint.lean`, as the width-one case of the batched tradeoff.

`deficitPromise_minCut_value`: for `n ≥ 8`, `M ≥ 1`, every minimum cut of a promised graph has value
`d` (unmarked) or `d - 2` (marked), because a shore with two vertices on each side already cuts at
least `16M(n-2) > d`.
-/

open CutQueryComplexity QuantumQueryComplexity

namespace CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower

noncomputable section
open scoped Classical

/-- The common weighted degree of an unmarked hard graph. -/
def degree0 (n M : ℕ) : ℕ := (10 * M + 1) * (n - 1)

/-- The deficit promise: edges at least `8M`, and all weighted degrees `degree0 n M`, except for
exactly one vertex of degree `degree0 n M - 2` when `marked`. -/
def DeficitPromise {n M : ℕ} (G : CapacityGraph (Fin n) (13 * M))
    (marked : Bool) : Prop :=
  (∀ u v, u ≠ v → 8 * M ≤ (G.w u v).val) ∧
  (if marked then
    ∃ u, G.cut {u} = degree0 n M - 2 ∧
      ∀ v, v ≠ u → G.cut {v} = degree0 n M
   else ∀ v, G.cut {v} = degree0 n M)

/-- The logarithm `λ = log (2n)` of the plan. -/
def logSize (n : ℕ) : ℝ := Real.log (2 * (n : ℝ))

/-- The plan's cost inequality for `T` queries in `R` batches at weight scale `M`. -/
def Paid (C : ℝ) (n M R T : ℕ) : Prop :=
  (n : ℝ) ≤ C * R * T * logSize n * (1 + T * logSize n / (M : ℝ) ^ 2)

/-- The plan's sequential tradeoff, proved by `sequentialTarget` in `TradeoffEndpoint.lean`. -/
def SequentialTarget : Prop :=
  ∃ (C c₀ : ℝ) (n₀ : ℕ), 0 < C ∧ 0 < c₀ ∧
    ∀ (n M : ℕ), n₀ ≤ n → c₀ * logSize n ≤ M → M ≤ n →
    ∀ (T : ℕ) (Work : Type) [Fintype Work] [DecidableEq Work]
      (A : CutQAlg n (13 * M) Bool Work),
      (∀ (G : CapacityGraph (Fin n) (13 * M)) (b : Bool),
        DeficitPromise G b → (2 / 3 : ℝ) ≤ A.prob (capacityRead G) T b) →
      Paid C n M T T

/-- A shore with at least two vertices on each side of a graph with all edges at least `8M` cuts
at least `16M(n-2)`. -/
theorem cut_ge_of_two_le {n M : ℕ} (G : CapacityGraph (Fin n) (13 * M))
    (hedge : ∀ u v, u ≠ v → 8 * M ≤ (G.w u v).val) {S : Finset (Fin n)}
    (h₁ : 2 ≤ S.card) (h₂ : 2 ≤ Sᶜ.card) : 16 * M * (n - 2) ≤ G.cut S := by
  have hcard : S.card + Sᶜ.card = n := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  have hprod : 2 * (n - 2) ≤ S.card * Sᶜ.card := by
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le h₁
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le h₂
    rw [ha, hb] at hcard ⊢
    have : n - 2 = 2 + a + b := by omega
    rw [this]
    nlinarith [Nat.zero_le (a * b)]
  have hlow : S.card * (Sᶜ.card * (8 * M)) ≤ G.cut S := by
    unfold CapacityGraph.cut
    calc S.card * (Sᶜ.card * (8 * M))
        = ∑ _u ∈ S, ∑ _v ∈ Sᶜ, 8 * M := by simp
      _ ≤ ∑ u ∈ S, ∑ v ∈ Sᶜ, (G.w u v : ℕ) := by
          refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
          refine hedge u v ?_
          rintro rfl
          exact (Finset.mem_compl.mp hv) hu
  calc 16 * M * (n - 2) = (2 * (n - 2)) * (8 * M) := by ring
    _ ≤ (S.card * Sᶜ.card) * (8 * M) := Nat.mul_le_mul_right _ hprod
    _ = S.card * (Sᶜ.card * (8 * M)) := by ring
    _ ≤ G.cut S := hlow

/-- `16M(n-2) > d` for `n ≥ 8`, `M ≥ 1`. -/
theorem degree0_lt {n M : ℕ} (hn : 8 ≤ n) (hM : 1 ≤ M) : degree0 n M < 16 * M * (n - 2) := by
  unfold degree0
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨M', rfl⟩ := Nat.exists_eq_add_of_le hM
  have h₁ : 8 + k - 1 = 7 + k := by omega
  have h₂ : 8 + k - 2 = 6 + k := by omega
  rw [h₁, h₂]
  nlinarith [Nat.zero_le (M' * k)]

/-- A proper shore that is not a singleton on either side has two vertices on each side, or its
complement is a singleton. -/
theorem properShore_cases {n : ℕ} {S : Finset (Fin n)} (hS : ProperShore S) :
    (∃ v, S = {v}) ∨ (∃ v, Sᶜ = {v}) ∨ (2 ≤ S.card ∧ 2 ≤ Sᶜ.card) := by
  obtain ⟨hne, hnu⟩ := hS
  have h₁ : 1 ≤ S.card := Finset.card_pos.mpr hne
  have h₂ : 1 ≤ Sᶜ.card := by
    refine Finset.card_pos.mpr ?_
    by_contra h
    exact hnu (Finset.compl_eq_empty_iff _ |>.mp (Finset.not_nonempty_iff_eq_empty.mp h))
  by_cases hs : S.card = 1
  · exact Or.inl (Finset.card_eq_one.mp hs)
  by_cases hc : Sᶜ.card = 1
  · exact Or.inr (Or.inl (Finset.card_eq_one.mp hc))
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

/-- Complementary shores have the same cut. -/
theorem cut_compl {n W : ℕ} (G : CapacityGraph (Fin n) W) (S : Finset (Fin n)) :
    G.cut Sᶜ = G.cut S := by
  unfold CapacityGraph.cut
  rw [compl_compl, Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [G.symm]

/-- **Minimum-cut values on the promise.** For `n ≥ 8` and `M ≥ 1`, every minimum cut of a graph
with the deficit promise has value `degree0 n M` (unmarked) or `degree0 n M - 2` (marked). -/
theorem deficitPromise_minCut_value {n M : ℕ} (hn : 8 ≤ n) (hM : 1 ≤ M)
    {G : CapacityGraph (Fin n) (13 * M)} {b : Bool} (hG : DeficitPromise G b)
    {S : Finset (Fin n)} (hS : IsMinCut G.toWeighted S) :
    G.cut S = if b then degree0 n M - 2 else degree0 n M := by
  obtain ⟨hedge, hdeg⟩ := hG
  obtain ⟨hproper, hmin⟩ := hS
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hsingle : ∀ v : Fin n, ProperShore ({v} : Finset (Fin n)) := fun v =>
    properShore_singleton v (by omega)
  have hle : ∀ T, ProperShore T → G.cut S ≤ G.cut T := fun T hT => by
    have := hmin T hT
    simpa only [CapacityGraph.toWeighted_cut, Nat.cast_le] using this
  have hd : degree0 n M < 16 * M * (n - 2) := degree0_lt hn hM
  have hdpos : 2 ≤ degree0 n M := by
    unfold degree0
    have : 7 ≤ n - 1 := by omega
    nlinarith
  -- every singleton has value at least the target, so does every proper shore
  have hlow : ∀ T, ProperShore T → (if b then degree0 n M - 2 else degree0 n M) ≤ G.cut T := by
    intro T hT
    have hsing : ∀ v : Fin n, (if b then degree0 n M - 2 else degree0 n M) ≤ G.cut {v} := by
      intro v
      cases b with
      | false => simpa using le_of_eq (hdeg v).symm
      | true =>
          obtain ⟨u, hu, hv⟩ := (by simpa using hdeg :
            ∃ u, G.cut {u} = degree0 n M - 2 ∧ ∀ v, v ≠ u → G.cut {v} = degree0 n M)
          by_cases h : v = u
          · subst h; simp [hu]
          · simp [hv v h]
    rcases properShore_cases hT with ⟨v, rfl⟩ | ⟨v, hv⟩ | ⟨h₁, h₂⟩
    · exact hsing v
    · rw [← cut_compl, hv]
      exact hsing v
    · have := cut_ge_of_two_le G hedge h₁ h₂
      split_ifs <;> omega
  -- and some singleton attains it
  have hat : ∃ v : Fin n, G.cut {v} = if b then degree0 n M - 2 else degree0 n M := by
    cases b with
    | false => exact ⟨⟨0, by omega⟩, by simpa using hdeg _⟩
    | true =>
        obtain ⟨u, hu, -⟩ := (by simpa using hdeg :
          ∃ u, G.cut {u} = degree0 n M - 2 ∧ ∀ v, v ≠ u → G.cut {v} = degree0 n M)
        exact ⟨u, by simpa using hu⟩
  obtain ⟨v, hv⟩ := hat
  exact le_antisymm (hv ▸ hle _ (hsingle v)) (hlow S hproper)

end

end CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower
