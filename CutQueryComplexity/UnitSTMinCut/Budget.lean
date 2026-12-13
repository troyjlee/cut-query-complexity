import CutQueryComplexity.UnitSTMinCut.WeightedPhase

/-! # Halving the deficit and the query total of Theorem 2(c) (det-sparsifier.tex, Section 8)

The proof of Theorem 2(c) (`thm:exact`(c)) runs phases (Lemma 34, `WeightedPhase.phase`) while
the learned graph `J` has `λ_J < f`, each with the current deficit `k = f − λ_J`. This module
gives that loop, its correctness, its cost summed over the phases, and the final total.

* **The paper's sums.** For deficits that at least halve (`Halving`: `2 k_{i+1} ≤ k_i`),
  `Σ √k ≤ 4 √k₀` (`sum_sqrt_le`, by domination by the schedule of `CanonicalST.sqrtSum` and
  `CanonicalST.sqrtSum_le`), and for positive deficits, summing backwards from the last phase,
  `Σ 1/√k ≤ 4` (`sum_inv_sqrt_le`: the deficit `j` phases before the last is at least `2^j`, so
  the sum is dominated by `CanonicalST.reciprocalSqrtSum` on `2^j, …, 2, 1`, and
  `CanonicalST.reciprocalSqrtSum_le` applies).
* **The loop.** `deficit A s t f P = f − ⌊λ_J⌋₊` is computed offline from the explicit learned
  graph; for a unit graph with `λ_J ≤ f` it is exactly `f − λ_J` (`deficit_cast_eq`).
  `halving A s t D f r P` runs at most `r` phases, each with the current deficit;
  `deficitProgram` uses `r = ⌈log₂ n⌉`, enough because `k₀ ≤ f < n` and the deficits halve. On
  honest runs it returns `success` with `λ_{J'} ≥ f`, or `refuted` with `λ_G < f`
  (`halving_correct`); for `f ≤ λ_G` it succeeds (`deficitProgram_correct`), and for `f = λ_G`
  the learned graph reaches `λ_{J'} = λ_G` (`deficitProgram_learned_eq`).
* **The cost.** On every oracle the loop costs at most the sum of the phase budgets over the
  deficits it actually uses (`trace`, `halving_cost_le_trace`). On honest runs these deficits
  are positive and halve (`trace_spec`), and with
  `phaseBudget ≤ 2^19 (n²L²/D · 1/√k + nL√k)` (`WeightedPhase.phaseBudget_le_split`) the two sums
  give `cost ≤ 2^21 (n²L²/D + nL√k₀)` (`halving_cost_le`, for `2 ≤ D ≤ n`). When `n < D` the
  core is empty, the deficit is zero and no phase runs (`deficit_eq_zero_of_card_lt`,
  `halving_cost_eq_zero`); so for every `D ≥ 2` the phases cost at most
  `2^21 (n²L²/D + nL√n)` (`deficitProgram_cost_le`).
* **The total.** For `√n L ≤ D ≤ √n L + 1` (in particular `D = ⌈√n L⌉`, the preprocessing
  parameter), `n²L²/D ≤ n^{3/2} L` (`sq_div_le`) and `nD ≤ 2 n^{3/2} L` (`mul_le_of_le`), so the
  phases cost at most `2^22 n^{3/2} L` (`deficitProgram_cost_three_halves`), and
  `O(n^{3/2}√L + nD + n²L²/D + n^{3/2}L) = O(n^{3/2}L)` with explicit constants (`total_le`; the
  first term is the all-pairs call of Theorem 2(b), taken as an input bound).
-/

set_option autoImplicit false

namespace CutQueryComplexity.UnitSTMinCut.Budget

open Finset WeightedGraph CanonicalST
open scoped Classical
noncomputable section

/-! ### The sums over halving deficits -/

/-- Deficits that at least halve from one phase to the next: `2 k_{i+1} ≤ k_i`. -/
def Halving (ks : List ℕ) : Prop := ks.IsChain (fun a b => 2 * b ≤ a)

theorem sqrtSum_zero (r : ℕ) : sqrtSum r 0 = 0 := by
  cases r <;> simp [sqrtSum]

/-- A halving sequence is dominated termwise by the exact schedule `m, ⌊m/2⌋, ⌊m/4⌋, …` of
`CanonicalST.sqrtSum`. -/
theorem sum_sqrt_le_sqrtSum : ∀ (ks : List ℕ), Halving ks → ∀ m : ℕ, ks.headD 0 ≤ m →
    (ks.map fun k : ℕ => Real.sqrt (k : ℝ)).sum ≤ sqrtSum ks.length m
  | [], _, m, _ => by simp [sqrtSum]
  | k :: ks, h, m, hm => by
      have htail : Halving ks := (List.isChain_cons.mp h).2
      have hhead : ks.headD 0 ≤ m / 2 := by
        cases ks with
        | nil => simp
        | cons b l =>
            have hb : 2 * b ≤ k := (List.isChain_cons_cons.mp h).1
            simp only [List.headD_cons] at hm ⊢
            omega
      have ih := sum_sqrt_le_sqrtSum ks htail (m / 2) hhead
      simp only [List.headD_cons] at hm
      simp only [List.map_cons, List.sum_cons, List.length_cons, sqrtSum]
      by_cases hm0 : m = 0
      · subst hm0
        have hk : k = 0 := by omega
        simp only [Nat.zero_div, sqrtSum_zero] at ih
        simp only [hk, ↓reduceIte, Nat.cast_zero, Real.sqrt_zero]
        linarith
      · rw [ite_eq_right hm0]
        have hs : Real.sqrt (k : ℝ) ≤ Real.sqrt (m : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast hm)
        linarith

/-- **`Σ √k = O(√n)`**: over deficits that at least halve, `Σ √k ≤ 4 √k₀`. -/
theorem sum_sqrt_le (ks : List ℕ) (h : Halving ks) :
    (ks.map fun k : ℕ => Real.sqrt (k : ℝ)).sum ≤ 4 * Real.sqrt (ks.headD 0) :=
  (sum_sqrt_le_sqrtSum ks h _ le_rfl).trans (sqrtSum_le _ _)

/-- Summing backwards from the last phase: the deficit `j` phases before the last is at least
`2^j`, so the sum is dominated by `CanonicalST.reciprocalSqrtSum` on `2^j, …, 2, 1`. -/
theorem sum_inv_sqrt_le_reciprocalSqrtSum : ∀ (k : ℕ) (ks : List ℕ), Halving (k :: ks) →
    (∀ x ∈ k :: ks, 1 ≤ x) →
    2 ^ ks.length ≤ k ∧
      ((k :: ks).map fun x : ℕ => 1 / Real.sqrt (x : ℝ)).sum ≤
        reciprocalSqrtSum (ks.length + 1) (2 ^ ks.length)
  | k, [], _, hpos => by
      have hk : 1 ≤ k := hpos k (List.mem_singleton_self k)
      have hs := sqrt_nat_one_le hk
      refine ⟨by simpa using hk, ?_⟩
      have hk1 : 1 / Real.sqrt (k : ℝ) ≤ 1 := by
        rw [div_le_one (by linarith)]
        exact hs
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_nil,
        pow_zero, reciprocalSqrtSum, one_ne_zero, ite_false, Nat.cast_one,
        Real.sqrt_one, div_one]
      linarith
  | k, b :: l, h, hpos => by
      have hb : 2 * b ≤ k := (List.isChain_cons_cons.mp h).1
      have htail : Halving (b :: l) := (List.isChain_cons.mp h).2
      have ih := sum_inv_sqrt_le_reciprocalSqrtSum b l htail
        (fun x hx => hpos x (List.mem_cons_of_mem k hx))
      have hpow : 2 ^ (b :: l).length ≤ k := by
        simp only [List.length_cons, pow_succ]
        omega
      refine ⟨hpow, ?_⟩
      have hp0 : (0 : ℝ) < Real.sqrt ((2 ^ (b :: l).length : ℕ) : ℝ) :=
        Real.sqrt_pos.mpr (by positivity)
      have hle : 1 / Real.sqrt (k : ℝ) ≤ 1 / Real.sqrt ((2 ^ (b :: l).length : ℕ) : ℝ) :=
        one_div_le_one_div_of_le hp0 (Real.sqrt_le_sqrt (by exact_mod_cast hpow))
      have hrec : reciprocalSqrtSum ((b :: l).length + 1) (2 ^ (b :: l).length) =
          1 / Real.sqrt ((2 ^ (b :: l).length : ℕ) : ℝ) +
            reciprocalSqrtSum (l.length + 1) (2 ^ l.length) := by
        rw [reciprocalSqrtSum, ite_eq_right (by positivity)]
        congr 2
        simp only [List.length_cons, pow_succ]
        omega
      rw [hrec, List.map_cons, List.sum_cons]
      linarith [ih.2]

/-- **`Σ 1/√k = O(1)`**: over positive deficits that at least halve, `Σ 1/√k ≤ 4`. -/
theorem sum_inv_sqrt_le (ks : List ℕ) (h : Halving ks) (hpos : ∀ k ∈ ks, 1 ≤ k) :
    (ks.map fun k : ℕ => 1 / Real.sqrt (k : ℝ)).sum ≤ 4 := by
  cases ks with
  | nil => simp
  | cons k ks =>
      exact (sum_inv_sqrt_le_reciprocalSqrtSum k ks h hpos).2.trans (reciprocalSqrtSum_le _ _)

/-- The two sums together: `Σ (a/√k + b√k) ≤ 4a + 4b√k₀` over positive halving deficits. -/
theorem sum_phase_shape_le (ks : List ℕ) (h : Halving ks) (hpos : ∀ k ∈ ks, 1 ≤ k)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (ks.map fun k : ℕ => a * (1 / Real.sqrt (k : ℝ)) + b * Real.sqrt (k : ℝ)).sum ≤
      4 * a + 4 * b * Real.sqrt (ks.headD 0) := by
  rw [List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left]
  have hinv := sum_inv_sqrt_le ks h hpos
  have hsq := sum_sqrt_le ks h
  nlinarith [mul_le_mul_of_nonneg_left hinv ha, mul_le_mul_of_nonneg_left hsq hb]

/-! ### The deficit-halving loop -/

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The deficit `f − λ_J` of the explicit learned graph `J = K + L`, a natural number computed
offline (`⌊λ_J⌋₊ = λ_J` for a unit graph). -/
def deficit (A : CoreData V) (s t : V) (f : ℕ) (P : Phase.State V) : ℕ :=
  f - ⌊Augmentation.terminalValue (P.graph A) s t⌋₊

/-- **Halving the deficit** (proof of Theorem 2(c)): while `λ_J < f`, run a phase
(Lemma 34) with `k = f − λ_J`; at most `r` phases. -/
def halving (A : CoreData V) (s t : V) (D f : ℕ) :
    ℕ → Phase.State V → Search.Comp (Finset V) ℝ (Phase.Result V)
  | 0, P => .pure ⟨P, if deficit A s t f P = 0 then .success else .pending⟩
  | r + 1, P =>
      if deficit A s t f P = 0 then .pure ⟨P, .success⟩
      else
        (WeightedPhase.phase A s t D f (deficit A s t f P) P).bind fun res =>
          match res.outcome with
          | .success => halving A s t D f r res.state
          | _ => .pure res

/-- The loop with its public number of phases, `Decision.rounds V = ⌈log₂ n⌉`. -/
def deficitProgram (A : CoreData V) (s t : V) (D f : ℕ) (P : Phase.State V) :
    Search.Comp (Finset V) ℝ (Phase.Result V) :=
  halving A s t D f (Decision.rounds V) P

/-- The deficits of the phases that `halving r P` runs on the oracle `o`, in order. -/
def trace (A : CoreData V) (s t : V) (D f : ℕ) (o : Finset V → ℝ) :
    ℕ → Phase.State V → List ℕ
  | 0, _ => []
  | r + 1, P =>
      if deficit A s t f P = 0 then []
      else
        deficit A s t f P ::
          match ((WeightedPhase.phase A s t D f (deficit A s t f P) P).eval o).outcome with
          | .success =>
              trace A s t D f o r
                ((WeightedPhase.phase A s t D f (deficit A s t f P) P).eval o).state
          | _ => []

/-- On every oracle, the loop costs at most the phase budgets of the deficits it uses. -/
theorem halving_cost_le_trace (A : CoreData V) (s t : V) (D f : ℕ) (o : Finset V → ℝ)
    (r : ℕ) (P : Phase.State V) :
    (halving A s t D f r P).cost o ≤
      ((trace A s t D f o r P).map (WeightedPhase.phaseBudget V D)).sum := by
  induction r generalizing P with
  | zero => simp [halving]
  | succ r ih =>
      by_cases hk : deficit A s t f P = 0
      · simp [halving, trace, hk]
      · rw [halving, ite_eq_right hk, Search.Comp.cost_bind, trace, ite_eq_right hk,
          List.map_cons, List.sum_cons]
        have h1 := WeightedPhase.phase_cost_le A s t D f (deficit A s t f P) P o
        generalize (WeightedPhase.phase A s t D f (deficit A s t f P) P).eval o = res
        cases ho : res.outcome with
        | success =>
            have h2 := ih res.state
            simp only
            omega
        | refuted => simp only [Search.Comp.cost_pure, List.map_nil, List.sum_nil]; omega
        | pending => simp only [Search.Comp.cost_pure, List.map_nil, List.sum_nil]; omega
        | invalid => simp only [Search.Comp.cost_pure, List.map_nil, List.sum_nil]; omega

theorem deficit_le (A : CoreData V) (s t : V) (f : ℕ) (P : Phase.State V) :
    deficit A s t f P ≤ f := Nat.sub_le _ _

/-- The deficit is a valid phase parameter: `λ_J ≥ f − k` for `k = deficit`. -/
theorem lower_deficit (A : CoreData V) (s t : V) (f : ℕ) (P : Phase.State V) :
    Phase.Lower A P s t f (deficit A s t f P) := by
  unfold Phase.Lower deficit
  have hl := Augmentation.terminalValue_nonneg (P.graph A) s t
  have hfl := Nat.floor_le hl
  by_cases hle : ⌊Augmentation.terminalValue (P.graph A) s t⌋₊ ≤ f
  · rw [Nat.cast_sub hle]
    linarith
  · have hlt : f < ⌊Augmentation.terminalValue (P.graph A) s t⌋₊ := not_le.mp hle
    rw [Nat.sub_eq_zero_of_le hlt.le, Nat.cast_zero, sub_zero]
    have hR : (f : ℝ) < ⌊Augmentation.terminalValue (P.graph A) s t⌋₊ := by exact_mod_cast hlt
    linarith

theorem le_of_deficit_eq_zero {A : CoreData V} {s t : V} {f : ℕ} {P : Phase.State V}
    (h : deficit A s t f P = 0) : (f : ℝ) ≤ Augmentation.terminalValue (P.graph A) s t := by
  have hl := lower_deficit A s t f P
  rw [h] at hl
  simpa [Phase.Lower] using hl

/-- After a successful phase with parameter `k`, the new deficit is at most `⌊k/2⌋`. -/
theorem deficit_le_half {A : CoreData V} {s t : V} {f k : ℕ} {P : Phase.State V}
    (hl : ((f - k / 2 : ℕ) : ℝ) ≤ Augmentation.terminalValue (P.graph A) s t) :
    deficit A s t f P ≤ k / 2 := by
  have h := Nat.le_floor hl
  unfold deficit
  omega

/-- For a unit learned graph with `λ_J ≤ f`, the deficit is exactly the paper's `k = f − λ_J`
(`λ_J` is an integer). -/
theorem deficit_cast_eq {A : CoreData V} {s t : V} {f : ℕ} {P : Phase.State V}
    (hunit : AllPairsAudit.Unweighted (P.graph A))
    (hle : Augmentation.terminalValue (P.graph A) s t ≤ f) :
    (deficit A s t f P : ℝ) = f - Augmentation.terminalValue (P.graph A) s t := by
  obtain ⟨z, hz⟩ := Augmentation.terminalValue_integer hunit s t
  have h0 := Augmentation.terminalValue_nonneg (P.graph A) s t
  have hz0 : 0 ≤ z := by
    rw [hz] at h0
    exact_mod_cast h0
  have hcast : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
    have hz' : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz0
    calc ((z.toNat : ℕ) : ℝ) = (((z.toNat : ℕ) : ℤ) : ℝ) := (Int.cast_natCast _).symm
      _ = (z : ℝ) := by rw [hz']
  have hfl : ⌊Augmentation.terminalValue (P.graph A) s t⌋₊ = z.toNat := by
    rw [hz, ← hcast]
    exact Nat.floor_natCast _
  have hzf : z.toNat ≤ f := by
    have h : ((z.toNat : ℕ) : ℝ) ≤ f := by
      rw [hcast, ← hz]
      exact hle
    exact_mod_cast h
  unfold deficit
  rw [hfl, Nat.cast_sub hzf, hcast, hz]

/-- **Correctness of the loop** on honest runs: with `deficit < 2^r` it ends with `success` and
`λ_{J'} ≥ f`, or `refuted` with `λ_G < f` (`Decision.Spec`); the learned graph only grows and
stays inside `G`. -/
theorem halving_correct {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G)
    {D : ℕ} {A : CoreData V} (hA : CoreSpec G D A) (hD : 2 ≤ D) {s t : V} (hst : s ≠ t)
    {f : ℕ} (hfn : f ≤ Fintype.card V - 1) (r : ℕ) :
    ∀ {P : Phase.State V}, Phase.Invariant G A P → deficit A s t f P < 2 ^ r →
      Decision.Spec G A s t f P ((halving A s t D f r P).eval G.cut) := by
  induction r with
  | zero =>
      intro P hP hr
      have hk : deficit A s t f P = 0 := by simpa using hr
      simp only [halving, hk, ↓reduceIte, Search.Comp.eval_pure]
      exact ⟨hP, fun _ _ => le_rfl, le_of_deficit_eq_zero hk⟩
  | succ r ih =>
      intro P hP hr
      by_cases hk : deficit A s t f P = 0
      · rw [halving, ite_eq_left hk, Search.Comp.eval_pure]
        exact ⟨hP, fun _ _ => le_rfl, le_of_deficit_eq_zero hk⟩
      · have hk1 : 1 ≤ deficit A s t f P := Nat.one_le_iff_ne_zero.mpr hk
        have hspec := WeightedPhase.phase_correct hG hA hD hP hst hk1 (deficit_le A s t f P)
          hfn (lower_deficit A s t f P)
        rw [halving, ite_eq_right hk, Search.Comp.eval_bind]
        generalize (WeightedPhase.phase A s t D f (deficit A s t f P) P).eval G.cut = res
          at hspec ⊢
        cases ho : res.outcome with
        | success =>
            have hl : ((f - deficit A s t f P / 2 : ℕ) : ℝ) ≤
                Augmentation.terminalValue (res.state.graph A) s t := by
              simpa only [ho] using hspec.result
            have hhalf := deficit_le_half hl
            have hr' : deficit A s t f res.state < 2 ^ r := by
              rw [pow_succ] at hr
              omega
            have hi := ih hspec.invariant hr'
            exact ⟨hi.invariant, fun u v => (hspec.grows u v).trans (hi.grows u v), hi.result⟩
        | refuted =>
            rw [Search.Comp.eval_pure]
            exact ⟨hspec.invariant, hspec.grows, by simpa only [ho] using hspec.result⟩
        | pending => exact False.elim (by simpa only [ho] using hspec.result)
        | invalid => exact False.elim (by simpa only [ho] using hspec.result)

/-- On honest runs the deficits used are positive, at most the initial deficit, and at least
halve from one phase to the next. -/
theorem trace_spec {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G)
    {D : ℕ} {A : CoreData V} (hA : CoreSpec G D A) (hD : 2 ≤ D) {s t : V} (hst : s ≠ t)
    {f : ℕ} (hfn : f ≤ Fintype.card V - 1) (r : ℕ) :
    ∀ {P : Phase.State V}, Phase.Invariant G A P →
      Halving (trace A s t D f G.cut r P) ∧
        ∀ k ∈ trace A s t D f G.cut r P, 1 ≤ k ∧ k ≤ deficit A s t f P := by
  induction r with
  | zero =>
      intro P _
      exact ⟨List.isChain_nil, by simp [trace]⟩
  | succ r ih =>
      intro P hP
      by_cases hk : deficit A s t f P = 0
      · rw [trace, ite_eq_left hk]
        exact ⟨List.isChain_nil, by simp⟩
      · have hk1 : 1 ≤ deficit A s t f P := Nat.one_le_iff_ne_zero.mpr hk
        have hspec := WeightedPhase.phase_correct hG hA hD hP hst hk1 (deficit_le A s t f P)
          hfn (lower_deficit A s t f P)
        rw [trace, ite_eq_right hk]
        generalize (WeightedPhase.phase A s t D f (deficit A s t f P) P).eval G.cut = res
          at hspec ⊢
        cases ho : res.outcome with
        | success =>
            have hl : ((f - deficit A s t f P / 2 : ℕ) : ℝ) ≤
                Augmentation.terminalValue (res.state.graph A) s t := by
              simpa only [ho] using hspec.result
            have hhalf := deficit_le_half hl
            obtain ⟨hchain, hmem⟩ := ih hspec.invariant
            simp only
            refine ⟨List.IsChain.cons hchain ?_, ?_⟩
            · intro y hy
              have hy' := (hmem y (List.mem_of_mem_head? hy)).2
              omega
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact ⟨hk1, le_rfl⟩
              · have := hmem x hx
                omega
        | refuted =>
            simp only
            exact ⟨List.isChain_singleton _, by simp [hk1]⟩
        | pending =>
            simp only
            exact ⟨List.isChain_singleton _, by simp [hk1]⟩
        | invalid =>
            simp only
            exact ⟨List.isChain_singleton _, by simp [hk1]⟩

/-- **The cost of the loop** on honest runs, for `2 ≤ D ≤ n`: the phase budgets summed over
halving deficits, `≤ 2^19 (4 n²L²/D + 4 nL√k₀) = 2^21 (n²L²/D + nL√k₀)`. -/
theorem halving_cost_le {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G)
    {D : ℕ} {A : CoreData V} (hA : CoreSpec G D A) (hD : 2 ≤ D) (hDn : D ≤ Fintype.card V)
    {s t : V} (hst : s ≠ t) {f : ℕ} (hfn : f ≤ Fintype.card V - 1)
    (hn : 2 ≤ Fintype.card V) (r : ℕ) {P : Phase.State V} (hP : Phase.Invariant G A P) :
    ((halving A s t D f r P).cost G.cut : ℝ) ≤
      2 ^ 21 * ((Fintype.card V : ℝ) ^ 2 * (logFactor (Fintype.card V) : ℝ) ^ 2 / D +
        (Fintype.card V : ℝ) * logFactor (Fintype.card V) *
          Real.sqrt (deficit A s t f P)) := by
  obtain ⟨hchain, hmem⟩ := trace_spec hG hA hD hst hfn r hP
  have hcost := halving_cost_le_trace A s t D f G.cut r P
  have hcostR : ((halving A s t D f r P).cost G.cut : ℝ) ≤
      ((trace A s t D f G.cut r P).map fun k => (WeightedPhase.phaseBudget V D k : ℝ)).sum := by
    have h := (Nat.cast_le (α := ℝ)).mpr hcost
    rwa [Nat.cast_list_sum, List.map_map] at h
  set a : ℝ := (Fintype.card V : ℝ) ^ 2 * (logFactor (Fintype.card V) : ℝ) ^ 2 / D with ha
  set b : ℝ := (Fintype.card V : ℝ) * logFactor (Fintype.card V) with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hterm : ∀ k ∈ trace A s t D f G.cut r P, (WeightedPhase.phaseBudget V D k : ℝ) ≤
      2 ^ 19 * (a * (1 / Real.sqrt (k : ℝ)) + b * Real.sqrt (k : ℝ)) := by
    intro k hk
    have hkn : k ≤ Fintype.card V := by
      have := (hmem k hk).2
      have := deficit_le A s t f P
      omega
    have h := WeightedPhase.phaseBudget_le_split V hn (by omega) hDn (hmem k hk).1 hkn
    simpa only [ha, hb] using h
  have hsum := List.sum_le_sum hterm
  rw [List.sum_map_mul_left] at hsum
  have hshape := sum_phase_shape_le (trace A s t D f G.cut r P) hchain
    (fun k hk => (hmem k hk).1) ha0 hb0
  have hhead : Real.sqrt ((trace A s t D f G.cut r P).headD 0 : ℝ) ≤
      Real.sqrt (deficit A s t f P : ℝ) := by
    apply Real.sqrt_le_sqrt
    have : (trace A s t D f G.cut r P).headD 0 ≤ deficit A s t f P := by
      cases htr : trace A s t D f G.cut r P with
      | nil => simp
      | cons x xs =>
          have := (hmem x (by rw [htr]; exact List.mem_cons_self ..)).2
          simpa using this
    exact_mod_cast this
  calc ((halving A s t D f r P).cost G.cut : ℝ)
      ≤ 2 ^ 19 * ((trace A s t D f G.cut r P).map fun k : ℕ =>
          a * (1 / Real.sqrt (k : ℝ)) + b * Real.sqrt (k : ℝ)).sum := hcostR.trans hsum
    _ ≤ 2 ^ 19 * (4 * a + 4 * b * Real.sqrt (deficit A s t f P : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [mul_le_mul_of_nonneg_left hhead hb0]
    _ = 2 ^ 21 * (a + b * Real.sqrt (deficit A s t f P : ℝ)) := by ring

/-- A zero deficit runs no phase. -/
theorem halving_cost_eq_zero {A : CoreData V} {s t : V} {D f : ℕ} {P : Phase.State V}
    (h : deficit A s t f P = 0) (r : ℕ) (o : Finset V → ℝ) :
    (halving A s t D f r P).cost o = 0 := by
  cases r <;> simp [halving, h]

/-- If `n < D` the core is empty (every vertex has degree below `D`), the learned graph
contains all of `G`, and for `f ≤ λ_G` the deficit is zero. -/
theorem deficit_eq_zero_of_card_lt {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G)
    {D : ℕ} {A : CoreData V} (hA : CoreSpec G D A) (P : Phase.State V) {s t : V} (hst : s ≠ t)
    {f : ℕ}
    (hfeas : (f : ℝ) ≤ Augmentation.terminalValue G s t) (hnD : Fintype.card V < D) :
    deficit A s t f P = 0 := by
  have hC : A.C = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    have hdeg := hA.min_degree v hv
    have hJG : A.J.degree v ≤ G.degree v :=
      sum_le_sum fun u _ => hA.J_le v u
    have hGn := AllPairsAudit.unweighted_degree_le_card hG v
    have hDR : (Fintype.card V : ℝ) < D := by exact_mod_cast hnD
    linarith
  have hK := hA.empty_core_learns_all hC
  have hsub : G.IsSubgraph (P.graph A) := by
    intro u v
    change G.w u v ≤ A.K.w u v + P.L.w u v
    rw [hK]
    linarith [P.L.nonneg u v]
  have hmono := Augmentation.terminalValue_mono hst hsub
  have hfl : f ≤ ⌊Augmentation.terminalValue (P.graph A) s t⌋₊ :=
    Nat.le_floor (hfeas.trans hmono)
  unfold deficit
  omega

/-- **The phases of Theorem 2(c)** on honest runs with `f ≤ λ_G`: the loop succeeds, the
explicit learned graph `J' ⊇ J` inside `G` has `λ_{J'} ≥ f`. -/
theorem deficitProgram_correct {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G)
    {D : ℕ} {A : CoreData V} (hA : CoreSpec G D A) (hD : 2 ≤ D) {P : Phase.State V}
    (hP : Phase.Invariant G A P) {s t : V} (hst : s ≠ t) {f : ℕ}
    (hfeas : (f : ℝ) ≤ Augmentation.terminalValue G s t) :
    ((deficitProgram A s t D f P).eval G.cut).outcome = .success ∧
      Phase.Invariant G A ((deficitProgram A s t D f P).eval G.cut).state ∧
      (P.graph A).IsSubgraph (((deficitProgram A s t D f P).eval G.cut).state.graph A) ∧
      (f : ℝ) ≤ Augmentation.terminalValue
        (((deficitProgram A s t D f P).eval G.cut).state.graph A) s t := by
  have hfn : f ≤ Fintype.card V - 1 := by
    have hlt : (f : ℝ) < Fintype.card V := hfeas.trans_lt (terminalValue_lt_card hG hst)
    have hlt' : f < Fintype.card V := by exact_mod_cast hlt
    omega
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
  have hr : deficit A s t f P < 2 ^ Decision.rounds V := by
    have h1 := Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card V)
    have h2 := deficit_le A s t f P
    unfold Decision.rounds
    omega
  have hspec := halving_correct hG hA hD hst hfn (Decision.rounds V) hP hr
  change Decision.Spec G A s t f P ((deficitProgram A s t D f P).eval G.cut) at hspec
  cases ho : ((deficitProgram A s t D f P).eval G.cut).outcome with
  | success => exact ⟨rfl, hspec.invariant, hspec.grows, by simpa only [ho] using hspec.result⟩
  | refuted =>
      have h : Augmentation.terminalValue G s t < f := by simpa only [ho] using hspec.result
      exact absurd hfeas (not_le.mpr h)
  | pending => exact False.elim (by simpa only [ho] using hspec.result)
  | invalid => exact False.elim (by simpa only [ho] using hspec.result)

/-- With the target `f = λ_G` (from Theorem 2(b)) the final learned graph has `λ_{J'} = λ_G`,
so its integral maximum flow has value `λ_G` and is feasible in `G` (`FlowSpec.mono`). -/
theorem deficitProgram_learned_eq {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G)
    {D : ℕ} {A : CoreData V} (hA : CoreSpec G D A) (hD : 2 ≤ D) {P : Phase.State V}
    (hP : Phase.Invariant G A P) {s t : V} (hst : s ≠ t) {f : ℕ}
    (hf : (f : ℝ) = Augmentation.terminalValue G s t) :
    Augmentation.terminalValue (((deficitProgram A s t D f P).eval G.cut).state.graph A) s t =
      Augmentation.terminalValue G s t := by
  obtain ⟨_, hinv, _, hge⟩ := deficitProgram_correct hG hA hD hP hst hf.le
  exact le_antisymm (Augmentation.terminalValue_mono hst hinv.subgraph) (hf ▸ hge)

/-- **The cost of the phases** on honest runs with `f ≤ λ_G`, for every `D ≥ 2`:
at most `2^21 (n²L²/D + nL√n)` (no phase runs when `n < D`). -/
theorem deficitProgram_cost_le {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G)
    {D : ℕ} {A : CoreData V} (hA : CoreSpec G D A) (hD : 2 ≤ D) {P : Phase.State V}
    (hP : Phase.Invariant G A P) {s t : V} (hst : s ≠ t) {f : ℕ}
    (hfeas : (f : ℝ) ≤ Augmentation.terminalValue G s t) (hn : 2 ≤ Fintype.card V) :
    ((deficitProgram A s t D f P).cost G.cut : ℝ) ≤
      2 ^ 21 * ((Fintype.card V : ℝ) ^ 2 * (logFactor (Fintype.card V) : ℝ) ^ 2 / D +
        (Fintype.card V : ℝ) * logFactor (Fintype.card V) *
          Real.sqrt (Fintype.card V : ℝ)) := by
  have hfn : f ≤ Fintype.card V - 1 := by
    have hlt : (f : ℝ) < Fintype.card V := hfeas.trans_lt (terminalValue_lt_card hG hst)
    have hlt' : f < Fintype.card V := by exact_mod_cast hlt
    omega
  by_cases hDn : D ≤ Fintype.card V
  · have h := halving_cost_le hG hA hD hDn hst hfn hn (Decision.rounds V) hP
    have hsq : Real.sqrt (deficit A s t f P : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) := by
      apply Real.sqrt_le_sqrt
      have := deficit_le A s t f P
      exact_mod_cast (show deficit A s t f P ≤ Fintype.card V by omega)
    have hb : 0 ≤ (Fintype.card V : ℝ) * logFactor (Fintype.card V) := by positivity
    calc ((deficitProgram A s t D f P).cost G.cut : ℝ) ≤ _ := h
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith [mul_le_mul_of_nonneg_left hsq hb]
  · have h0 := deficit_eq_zero_of_card_lt hG hA P hst hfeas (not_le.mp hDn)
    rw [deficitProgram, halving_cost_eq_zero h0, Nat.cast_zero]
    positivity

/-! ### The parameter `D = ⌈√n L⌉` and the total -/

/-- `n^{3/2} = n √n`. -/
theorem rpow_three_halves (n : ℕ) : (n : ℝ) ^ (3 / 2 : ℝ) = n * Real.sqrt n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn0,
      Real.rpow_one]

theorem one_le_sqrt_mul_log {n : ℕ} (hn : 2 ≤ n) : 1 ≤ Real.sqrt n * (logFactor n : ℝ) := by
  have hs := sqrt_nat_one_le (show 1 ≤ n by omega)
  have hl : (1 : ℝ) ≤ logFactor n := by
    exact_mod_cast (show 1 ≤ logFactor n by have := logFactor_two_le hn; omega)
  nlinarith

/-- `n²L²/D ≤ n^{3/2} L` when `D ≥ √n L`. -/
theorem sq_div_le {n D : ℕ} (hn : 2 ≤ n) (hD : Real.sqrt n * (logFactor n : ℝ) ≤ D) :
    (n : ℝ) ^ 2 * (logFactor n : ℝ) ^ 2 / D ≤ (n : ℝ) ^ (3 / 2 : ℝ) * logFactor n := by
  have hpos := one_le_sqrt_mul_log hn
  have hDpos : (0 : ℝ) < D := by linarith
  have hs : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  rw [rpow_three_halves, div_le_iff₀ hDpos]
  have hx : 0 ≤ (n : ℝ) * Real.sqrt n * logFactor n := by positivity
  calc (n : ℝ) ^ 2 * (logFactor n : ℝ) ^ 2
      = (n : ℝ) * Real.sqrt n * logFactor n * (Real.sqrt n * logFactor n) := by
        rw [show (n : ℝ) ^ 2 = n * (Real.sqrt n * Real.sqrt n) by rw [hsq]; ring]
        ring
    _ ≤ (n : ℝ) * Real.sqrt n * logFactor n * D := mul_le_mul_of_nonneg_left hD hx

/-- `nD ≤ 2 n^{3/2} L` when `D ≤ √n L + 1`. -/
theorem mul_le_of_le {n D : ℕ} (hn : 2 ≤ n) (hD : (D : ℝ) ≤ Real.sqrt n * (logFactor n : ℝ) + 1) :
    (n : ℝ) * D ≤ 2 * ((n : ℝ) ^ (3 / 2 : ℝ) * logFactor n) := by
  have hpos := one_le_sqrt_mul_log hn
  rw [rpow_three_halves]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h := mul_le_mul_of_nonneg_left hD hn0
  nlinarith [mul_le_mul_of_nonneg_left hpos hn0]

/-- `n^{3/2} √L ≤ n^{3/2} L`, as `L ≥ 1`. -/
theorem sqrt_log_le {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (logFactor n : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) * logFactor n := by
  have hl : (1 : ℝ) ≤ logFactor n := by
    exact_mod_cast (show 1 ≤ logFactor n by have := logFactor_two_le hn; omega)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := Real.sqrt_le_sqrt hl
  rw [Real.sqrt_one] at h
  nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ logFactor n by positivity),
    Real.sqrt_nonneg (logFactor n : ℝ)]

/-- **The phases of Theorem 2(c) with `D ≥ √n L`** (in particular `D = ⌈√n L⌉`, the
preprocessing parameter `Core.stDegree`): at most `2^22 n^{3/2} L` queries on honest runs with
`f ≤ λ_G`. -/
theorem deficitProgram_cost_three_halves {G : WeightedGraph V}
    (hG : AllPairsAudit.Unweighted G) {D : ℕ} {A : CoreData V} (hA : CoreSpec G D A)
    (hD : 2 ≤ D)
    (hDge : Real.sqrt (Fintype.card V) * (Nat.clog 2 (2 * Fintype.card V) : ℝ) ≤ D)
    {P : Phase.State V} (hP : Phase.Invariant G A P) {s t : V} (hst : s ≠ t) {f : ℕ}
    (hfeas : (f : ℝ) ≤ Augmentation.terminalValue G s t) (hn : 2 ≤ Fintype.card V) :
    ((deficitProgram A s t D f P).cost G.cut : ℝ) ≤
      2 ^ 22 * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) *
        (Nat.clog 2 (2 * Fintype.card V) : ℝ) := by
  have h := deficitProgram_cost_le hG hA hD hP hst hfeas hn
  have h1 := sq_div_le hn hDge
  have h2 : (Fintype.card V : ℝ) * logFactor (Fintype.card V) * Real.sqrt (Fintype.card V : ℝ) =
      (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) * logFactor (Fintype.card V) := by
    rw [rpow_three_halves]
    ring
  calc ((deficitProgram A s t D f P).cost G.cut : ℝ) ≤ _ := h
    _ ≤ 2 ^ 21 * ((Fintype.card V : ℝ) ^ (3 / 2 : ℝ) * logFactor (Fintype.card V) +
          (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) * logFactor (Fintype.card V)) := by
        rw [h2]
        linarith
    _ = 2 ^ 22 * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) *
          (Nat.clog 2 (2 * Fintype.card V) : ℝ) := by
        unfold logFactor
        ring

/-- **The total of Theorem 2(c)**: `O(n^{3/2}√L + nD + n²L²/D + n^{3/2}L) = O(n^{3/2}L)` for
`√n L ≤ D ≤ √n L + 1` (in particular `D = ⌈√n L⌉`), with explicit constants. The four terms are
the all-pairs call of Theorem 2(b) (an input bound, in the form of
`UnitAllPairsMinCut.deterministic_allPairs_three_halves`), the preprocessing, the `n²L²/D` part
of the phases, and the remaining `n^{3/2}L` terms (the `nL√n` part of the phases and the output
queries). -/
theorem total_le {n D : ℕ} (hn : 2 ≤ n)
    (hDge : Real.sqrt n * (Nat.clog 2 (2 * n) : ℝ) ≤ D)
    (hDle : (D : ℝ) ≤ Real.sqrt n * (Nat.clog 2 (2 * n) : ℝ) + 1)
    {cA cB cC cE qA qB qC qE : ℝ} (hcA : 0 ≤ cA) (hcB : 0 ≤ cB) (hcC : 0 ≤ cC)
    (hA : qA ≤ cA * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Nat.clog 2 (2 * n) : ℝ))
    (hB : qB ≤ cB * ((n : ℝ) * D))
    (hC : qC ≤ cC * ((n : ℝ) ^ 2 * (Nat.clog 2 (2 * n) : ℝ) ^ 2 / D))
    (hE : qE ≤ cE * (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.clog 2 (2 * n) : ℝ)) :
    qA + qB + qC + qE ≤
      (cA + 2 * cB + cC + cE) * (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.clog 2 (2 * n) : ℝ) := by
  change Real.sqrt n * (logFactor n : ℝ) ≤ D at hDge
  change (D : ℝ) ≤ Real.sqrt n * (logFactor n : ℝ) + 1 at hDle
  change qA ≤ cA * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (logFactor n : ℝ) at hA
  change qC ≤ cC * ((n : ℝ) ^ 2 * (logFactor n : ℝ) ^ 2 / D) at hC
  change qE ≤ cE * (n : ℝ) ^ (3 / 2 : ℝ) * (logFactor n : ℝ) at hE
  change _ ≤ (cA + 2 * cB + cC + cE) * (n : ℝ) ^ (3 / 2 : ℝ) * (logFactor n : ℝ)
  have h1 := sqrt_log_le hn
  have h2 := mul_le_of_le hn hDle
  have h3 := sq_div_le hn hDge
  have hA' : qA ≤ cA * ((n : ℝ) ^ (3 / 2 : ℝ) * logFactor n) := by
    calc qA ≤ cA * ((n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (logFactor n : ℝ)) := by
          rw [← mul_assoc]; exact hA
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hcA
  have hB' := hB.trans (mul_le_mul_of_nonneg_left h2 hcB)
  have hC' := hC.trans (mul_le_mul_of_nonneg_left h3 hcC)
  nlinarith

end

end CutQueryComplexity.UnitSTMinCut.Budget
