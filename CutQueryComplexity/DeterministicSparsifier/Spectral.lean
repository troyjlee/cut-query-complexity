import CutQueryComplexity.Problem.Basic

/-! # Spectral approximation of weighted graphs (det-sparsifier.tex, Section 1)

`quad G x` is the Laplacian quadratic form `E_G(x) = Σ_{ {u,v} } w(u,v) (x_u − x_v)²`, the sum over
unordered pairs, written as half of the ordered double sum. `SpectralApprox G H α` is
`L_G ⪯ L_H ⪯ α L_G`: `E_G(x) ≤ E_H(x) ≤ α E_G(x)` for every real vector `x`
(det-sparsifier.tex, the display after `eq:cut-sparsifier`). Taking `x` to be the indicator of
a shore gives `c_G(S) ≤ c_H(S) ≤ α c_G(S)`, including cuts of value zero.

`logLen n = ⌈log₂(2n)⌉` is the paper's `L`.
-/

set_option autoImplicit false

namespace CutQueryComplexity.DeterministicSparsifier

open Finset

noncomputable section

variable {V : Type} [Fintype V]

/-- The Laplacian quadratic form `E_G(x) = Σ_{ {u,v} } w(u,v) (x_u − x_v)²`. -/
def quad (G : WeightedGraph V) (x : V → ℝ) : ℝ :=
  (∑ u, ∑ v, G.w u v * (x u - x v) ^ 2) / 2

/-- `L_G ⪯ L_H ⪯ α L_G`: the spectral form of distortion `α`. -/
def SpectralApprox (G H : WeightedGraph V) (α : ℝ) : Prop :=
  ∀ x : V → ℝ, quad G x ≤ quad H x ∧ quad H x ≤ α * quad G x

end

/-- The paper's `L = ⌈log₂(2n)⌉`. -/
def logLen (n : ℕ) : ℕ := Nat.clog 2 (2 * n)

end CutQueryComplexity.DeterministicSparsifier
