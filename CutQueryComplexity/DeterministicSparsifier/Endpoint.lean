import CutQueryComplexity.DeterministicSparsifier.Spectral
import CutQueryComplexity.DeterministicSparsifier.Grid
import CutQueryComplexity.DeterministicSparsifier.EndpointProof
import CutQueryComplexity.Model.Deterministic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Sparsification at every distortion (det-sparsifier.tex, Theorem 1)

`deterministic_sparsifier`: one public deterministic cut-query tree for every `n` and `α` (its
budget `q n α` is the type index, so it holds on every answer function) that, for every
`2 ≤ α ≤ n` and every nonnegatively weighted graph `G` on `Fin n`, `n ≥ 2`, returns an explicit
graph `H` with at most `36 (n − 1)` positive edges and `L_G ⪯ L_H ⪯ α L_G`. Its budget satisfies
(i) for every fixed `0 < ε < 1`, `q n α ≤ C_ε n² / α` uniformly over `2 ≤ α ≤ n^{1−ε}`, and
(ii) `q n α ≤ (n² / α) exp(C (L² log₂ L)^{1/3})` on the whole range, with an absolute constant
`C` and `L = ⌈log₂(2n)⌉`.

The proof combines Proposition 14 (`Grid.prop14`: `TStatement (gridPt k) (exp (Cg · gridF
(gridPt k)))` for every grid exponent `t_k = ½(2/3)^k`) with the choice of the exponent in
`Final.sparsifier_of_grid` (`EndpointProof.lean`), as in the paper's proof of Theorem 1.
-/

set_option autoImplicit false

namespace CutQueryComplexity.DeterministicSparsifier

/-- **Theorem 1** of det-sparsifier.tex (`thm:main`). -/
theorem deterministic_sparsifier :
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
  obtain ⟨Cg, hCg, hgrid⟩ := Grid.prop14
  exact Final.sparsifier_of_grid Cg hCg hgrid

end CutQueryComplexity.DeterministicSparsifier
