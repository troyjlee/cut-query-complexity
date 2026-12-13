import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Three-edge paths (det-sparsifier.tex, `lem:path`, Lemma 5)

Routing an edge `uv` along a path `u, a, b, v` replaces its potential difference `Δ = x_u − x_v`
by the three differences `x = x_u − x_a` (outer edge at `u`), `Δ − x − y = x_a − x_b` (middle
edge) and `y = x_b − x_v` (outer edge at `v`). `three_edge_path` bounds the energy of the three
edges on both sides in terms of `Δ²` and the outer energies, for **arbitrary real** `Δ, x, y`, so
it applies to every real vertex potential (the spectral form of Lemma 12), not only to cut
indicators.

* lower bound: `Δ²/3 ≤ x² + (Δ − x − y)² + y²` (sum of the squared pairwise differences of the
  three summands of `Δ = x + (Δ − x − y) + y`);
* upper bound: `x² + (Δ − x − y)² + y² ≤ 3Δ² + 4(x² + y²)` (squares of `Δ + x`, `Δ + y`,
  `x − y`).
-/

set_option autoImplicit false

namespace CutQueryComplexity
namespace DeterministicSparsifier

/-- Lower bound of Lemma 5 (`lem:path`): the three edges of a path carry at least a third of the
squared endpoint difference. -/
theorem three_edge_path_lower (Δ x y : ℝ) :
    Δ ^ 2 / 3 ≤ x ^ 2 + (Δ - x - y) ^ 2 + y ^ 2 := by
  nlinarith [sq_nonneg (x - (Δ - x - y)), sq_nonneg ((Δ - x - y) - y), sq_nonneg (x - y)]

/-- Upper bound of Lemma 5 (`lem:path`): the middle edge costs at most `3Δ² + 3(x² + y²)`, so the
three edges cost at most `3Δ² + 4(x² + y²)`. -/
theorem three_edge_path_upper (Δ x y : ℝ) :
    x ^ 2 + (Δ - x - y) ^ 2 + y ^ 2 ≤ 3 * Δ ^ 2 + 4 * (x ^ 2 + y ^ 2) := by
  nlinarith [sq_nonneg (Δ + x), sq_nonneg (Δ + y), sq_nonneg (x - y)]

/-- Lemma 5 of det-sparsifier.tex (`lem:path`): for all real `Δ, x, y`,
`Δ²/3 ≤ x² + (Δ − x − y)² + y² ≤ 3Δ² + 4(x² + y²)`. -/
theorem three_edge_path (Δ x y : ℝ) :
    Δ ^ 2 / 3 ≤ x ^ 2 + (Δ - x - y) ^ 2 + y ^ 2 ∧
      x ^ 2 + (Δ - x - y) ^ 2 + y ^ 2 ≤ 3 * Δ ^ 2 + 4 * (x ^ 2 + y ^ 2) :=
  ⟨three_edge_path_lower Δ x y, three_edge_path_upper Δ x y⟩

end DeterministicSparsifier
end CutQueryComplexity
