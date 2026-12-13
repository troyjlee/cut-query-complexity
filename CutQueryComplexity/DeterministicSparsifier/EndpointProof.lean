import CutQueryComplexity.DeterministicSparsifier.Params
import CutQueryComplexity.DeterministicSparsifier.Blocks

/-! # Theorem 1 from the induction over the grid (det-sparsifier.tex, §4.6)

`sparsifier_of_grid` derives the protected statement of Theorem 1 (`thm:main`,
`deterministic_sparsifier` in `Endpoint.lean`, copied verbatim) from Proposition 14
(`prop:grid`) in the form `∀ k, 𝒯(t_k, exp(C f(t_k)))`, following the proof of Theorem 1 in
Section 4.6 (`sec:choose`):

* For `n ≥ 4` and `2 ≤ α ≤ n` (`Large`), the grid index `k = chosenIdx n α` and the exponent
  `t = t_k` depend only on `n` and `α` (`Params.chosenT`: the largest grid point at most
  `u = min{1/2, max{g, τ}}`). The target `β = min{α, n^{1−t}}` (`target`) is a valid call,
  `2 ≤ β ≤ n^{1−t}` (`Params.beta_valid`), and the program is the one given by `𝒯(t_k, K)` for
  `n` vertices and target `β` (`gridProg`, `Classical.choose` of a statement that quantifies over
  all graphs, so the program is chosen before the graph). Its output has at most `36 (n − 1)`
  edges and distortion `β ≤ α`, with at most `K n²/β` queries, `K = exp(C f(t))`.
* Otherwise ("Graphs of bounded size are learned exactly", and for totality outside the range
  `2 ≤ α ≤ n`) the program learns the graph exactly and compresses it (`Blocks.learnProg`:
  `n + C(n, 2)` queries, at most `36 (n − 1)` edges, factor `49/25 < 2 ≤ α`).
* The budget `q(n, α)` (`budget`) is `⌊K n²/β⌋` in the first case and `n + C(n, 2)` otherwise; it
  depends only on `n`, `α` and the constant `C`. The tree compiles the program with this budget
  (`Search.Comp.toDTree`), so its cost is at most `q(n, α)` on every answer function
  (`DTree.cost_le`), and on the honest oracle `G.cut` it returns the program's output
  (`Search.Comp.toDTree_eval`), since the honest cost fits the budget.
* The query bounds (i) and (ii) follow from `Params.theorem1_bounds`: `q(n, α) ≤ 6` for
  `2 ≤ n < 4`, and `q(n, α) ≤ K n²/β = exp(C f(t)) max{n²/α, n^{1+t}}` (`eq:all`) for `n ≥ 4`.
-/

set_option autoImplicit false

namespace CutQueryComplexity.DeterministicSparsifier.Final

open Params

noncomputable section

/-- The range in which the proof of Theorem 1 calls Proposition 14: `n ≥ 4` and `2 ≤ α ≤ n`. -/
def Large (n : ℕ) (α : ℝ) : Prop := 4 ≤ n ∧ 2 ≤ α ∧ α ≤ n

/-- The target `β = min{α, n^{1−t}}` of the call, with `t` the chosen exponent (proof of
Theorem 1). -/
def target (n : ℕ) (α : ℝ) : ℝ := min α ((n : ℝ) ^ (1 - chosenT n α))

/-- The call is valid: `2 ≤ β ≤ n^{1−t}`, and `β ≤ α` (proof of Theorem 1: "any `t ∈ grid` gives
a valid call of Proposition 14 with target `β = min{α, n^{1−t}} ≥ 2`. Its distortion is at most
`α`"). -/
theorem target_valid {n : ℕ} {α : ℝ} (h : Large n α) :
    2 ≤ target n α ∧ target n α ≤ (n : ℝ) ^ (1 - gridPt (chosenIdx n α)) ∧ target n α ≤ α :=
  beta_valid h.1 chosenT_le_half h.2.1

/-- In the range of the call, `n ≥ 2`, as Definition 6 requires of the vertex count. -/
theorem two_le_of_large {n : ℕ} {α : ℝ} (h : Large n α) : 2 ≤ n := by
  have := h.1
  omega

section program

variable (Cg : ℝ) (hgrid : ∀ k : ℕ, TStatement (gridPt k) (Real.exp (Cg * gridF (gridPt k))))

/-- The program of the call of Proposition 14 at the chosen grid index `k = chosenIdx n α`, for
`n` vertices and target `β = target n α`: `Classical.choose` of `𝒯(t_k, exp(C f(t_k)))`, whose
statement quantifies over all graphs on `n` vertices. It depends only on `n` and `α`. -/
def gridProg {n : ℕ} {α : ℝ} (h : Large n α) :
    Search.Comp (Finset (Fin n)) ℝ (WeightedGraph (Fin n)) :=
  Classical.choose (hgrid (chosenIdx n α) n (two_le_of_large h) (target n α)
    (target_valid h).1 (target_valid h).2.1)

/-- The guarantee of `gridProg` (Definition 6 for `m = n` and `β = target n α`). -/
theorem gridProg_spec {n : ℕ} {α : ℝ} (h : Large n α) (G : WeightedGraph (Fin n)) :
    ((gridProg Cg hgrid h).eval G.cut).edgeCount ≤ 36 * (n - 1) ∧
      SpectralApprox G ((gridProg Cg hgrid h).eval G.cut) (target n α) ∧
      ((gridProg Cg hgrid h).cost G.cut : ℝ) ≤
        Real.exp (Cg * gridF (gridPt (chosenIdx n α))) * (n : ℝ) ^ 2 / target n α :=
  Classical.choose_spec (hgrid (chosenIdx n α) n (two_le_of_large h) (target n α)
    (target_valid h).1 (target_valid h).2.1) G

open Classical in
/-- The program of Theorem 1 for `n` vertices and distortion `α`: the call of Proposition 14 in
the range `n ≥ 4`, `2 ≤ α ≤ n`, and exact learning with compression otherwise. -/
def prog (n : ℕ) (α : ℝ) : Search.Comp (Finset (Fin n)) ℝ (WeightedGraph (Fin n)) :=
  if h : Large n α then gridProg Cg hgrid h else Blocks.learnProg n

end program

open Classical in
/-- The budget `q(n, α)` of Theorem 1: `⌊exp(C f(t)) n²/β⌋` in the range of the call, and the
exact-learning cost `n + C(n, 2)` otherwise. It depends only on `n`, `α` and `C`. -/
def budget (Cg : ℝ) (n : ℕ) (α : ℝ) : ℕ :=
  if Large n α then ⌊Real.exp (Cg * gridF (chosenT n α)) * (n : ℝ) ^ 2 / target n α⌋₊
  else n + n.choose 2

section tree

variable (Cg : ℝ) (hgrid : ∀ k : ℕ, TStatement (gridPt k) (Real.exp (Cg * gridF (gridPt k))))

/-- The tree of Theorem 1: the program compiled with the budget `q(n, α)`. -/
def tree (n : ℕ) (α : ℝ) :
    DTree (Finset (Fin n)) ℝ (Option (WeightedGraph (Fin n))) (budget Cg n α) :=
  (prog Cg hgrid n α).toDTree (budget Cg n α)

/-- On the honest oracle the program fits the budget. -/
theorem prog_cost_le (n : ℕ) (α : ℝ) (G : WeightedGraph (Fin n)) :
    (prog Cg hgrid n α).cost G.cut ≤ budget Cg n α := by
  classical
  unfold prog budget
  by_cases h : Large n α
  · rw [dite_eq_left h, ite_eq_left h]
    exact Nat.le_floor (gridProg_spec Cg hgrid h G).2.2
  · rw [dite_eq_right h, ite_eq_right h, Blocks.learnProg_cost]

/-- **Correctness**: for `2 ≤ α ≤ n` and `n ≥ 2`, the tree returns on the honest oracle a graph
with at most `36 (n − 1)` positive edges and `G ⪯ H ⪯ α G`. -/
theorem tree_correct (n : ℕ) (α : ℝ) (hα : 2 ≤ α) (G : WeightedGraph (Fin n)) :
    ∃ H, (tree Cg hgrid n α).eval G.cut = some H ∧ H.edgeCount ≤ 36 * (n - 1) ∧
      SpectralApprox G H α := by
  classical
  refine ⟨(prog Cg hgrid n α).eval G.cut,
    Search.Comp.toDTree_eval _ _ (prog_cost_le Cg hgrid n α G), ?_⟩
  unfold prog
  by_cases h : Large n α
  · rw [dite_eq_left h]
    obtain ⟨h1, h2, -⟩ := gridProg_spec Cg hgrid h G
    exact ⟨h1, h2.mono (target_valid h).2.2⟩
  · rw [dite_eq_right h, Blocks.learnProg_eval]
    refine ⟨by simpa using BSS.compress_edgeCount G, (BSS.compress_spectral G).mono ?_⟩
    linarith

end tree

/-- The budget for the bounded sizes `2 ≤ n < 4`: `q(n, α) = n + C(n, 2) ≤ 6`. -/
theorem budget_small (Cg : ℝ) {n : ℕ} (hn : 2 ≤ n) (h4 : n < 4) (α : ℝ) :
    (budget Cg n α : ℝ) ≤ 6 := by
  classical
  have hl : ¬ Large n α := fun h => by have := h.1; omega
  unfold budget
  rw [ite_eq_right hl]
  have : n + n.choose 2 ≤ 6 := by interval_cases n <;> decide
  exact_mod_cast this

/-- The budget in the range of the call: `q(n, α) ≤ exp(C f(t)) n²/β` with
`β = min{α, n^{1−t}}`. -/
theorem budget_large (Cg : ℝ) {n : ℕ} {α : ℝ} (h : Large n α) :
    (budget Cg n α : ℝ) ≤ Real.exp (Cg * gridF (chosenT n α)) *
      ((n : ℝ) ^ 2 / min α ((n : ℝ) ^ (1 - chosenT n α))) := by
  classical
  unfold budget
  rw [ite_eq_left h, ← mul_div_assoc]
  have hβ : (0 : ℝ) < target n α := by linarith [(target_valid h).1]
  exact Nat.floor_le (div_nonneg (by positivity) hβ.le)

/-- **Theorem 1** (`thm:main`) from Proposition 14 (`prop:grid`): if `𝒯(t_k, exp(C f(t_k)))`
holds for every grid point `t_k = ½(2/3)^k` with a constant `C ≥ 0`, then the protected statement
`deterministic_sparsifier` holds (its statement is copied verbatim). -/
theorem sparsifier_of_grid (Cg : ℝ) (hCg : 0 ≤ Cg)
    (hgrid : ∀ k : ℕ,
      TStatement (Params.gridPt k) (Real.exp (Cg * Params.gridF (Params.gridPt k)))) :
    ∃ (q : ℕ → ℝ → ℕ)
      (T : (n : ℕ) → (α : ℝ) → DTree (Finset (Fin n)) ℝ (Option (WeightedGraph (Fin n))) (q n α)),
      (∀ (n : ℕ) (α : ℝ) (read : Finset (Fin n) → ℝ), (T n α).cost read ≤ q n α) ∧
      (∀ (n : ℕ) (α : ℝ), 2 ≤ n → 2 ≤ α → α ≤ n → ∀ G : WeightedGraph (Fin n),
        ∃ H, (T n α).eval G.cut = some H ∧ H.edgeCount ≤ 36 * (n - 1) ∧
          SpectralApprox G H α) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, ∀ (n : ℕ) (α : ℝ), 2 ≤ n → 2 ≤ α →
        α ≤ (n : ℝ) ^ (1 - ε) → (q n α : ℝ) ≤ C * (n : ℝ) ^ 2 / α) ∧
      (∃ C : ℝ, ∀ (n : ℕ) (α : ℝ), 2 ≤ n → 2 ≤ α → α ≤ n →
        (q n α : ℝ) ≤ (n : ℝ) ^ 2 / α *
          Real.exp (C * ((logLen n : ℝ) ^ 2 * Real.logb 2 (logLen n)) ^ (1 / 3 : ℝ))) := by
  obtain ⟨hi, hii⟩ := theorem1_bounds (c := 6) hCg (fun n α => (budget Cg n α : ℝ))
    (fun n α hn h4 _ _ => budget_small Cg hn h4 α)
    (fun n α h4 hα hαn => budget_large Cg ⟨h4, hα, hαn⟩)
  exact ⟨budget Cg, tree Cg hgrid, fun n α read => DTree.cost_le _ _,
    fun n α _ hα _ G => tree_correct Cg hgrid n α hα G, hi, hii⟩

end

end CutQueryComplexity.DeterministicSparsifier.Final
