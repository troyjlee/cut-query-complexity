import CutQueryComplexity.Certificate.LowerBound
import CutQueryComplexity.DetMinCut.Parameters
import CutQueryComplexity.GHReduction.Programs
import CutQueryComplexity.Graph.Integral

/-! # Specification of the deterministic weighted Max-Cut lower bound

Theorem 1 of *A nearly quadratic deterministic cut-query lower bound for approximating
weighted Max-Cut* (plan `docs/DETERMINISTIC_MAXCUT_LOWER_BOUND_PLAN.md`).

* `Hard ρ G`: every pair of distinct vertices has a rational weight in `(0, 2)`, every
  weighted degree is `n - 1`, and some cut carries at least `ρ` times the total edge weight
  `G.edgeMass`. The last condition is the promise `OPT(G) ≥ ρ W(G)`.
* `Good c G S`: the shore `S` is a `c`-approximate maximum cut, `c · cut(U) ≤ cut(S)` for every
  shore `U`.
* `Correct T c ρ`: the deterministic cut-query tree `T` returns a `Good c` shore on every
  `Hard ρ` graph. Answers are real; the tree is fixed before the graph.
* `Target`: for `1/2 < c ≤ 1` and `0 < ρ < 1` there are `κ > 0` and `n₀` such that for
  `n ≥ n₀` every correct tree, of any budget, makes at least `κ n² / L(n)³` queries on some
  promised graph, where `L(n) = DetMinCut.logL n = ⌈log₂ 2n⌉`.
-/

set_option autoImplicit false

namespace CutQueryComplexity.MaxCutLowerBound

/-- Deterministic cut-query trees on `Fin n` with budget `q` that return a shore. -/
abbrev Tree (n q : ℕ) := DTree (Finset (Fin n)) ℝ (Finset (Fin n)) q

/-- The promised inputs: rational weights in `(0, 2)` on distinct pairs, all degrees `n - 1`,
and a cut carrying at least a `ρ` fraction of the total edge weight. -/
def Hard {n : ℕ} (ρ : ℝ) (G : WeightedGraph (Fin n)) : Prop :=
  (∀ u v, u ≠ v → ∃ w : ℚ, 0 < w ∧ w < 2 ∧ (w : ℝ) = G.w u v) ∧
  (∀ v, G.degree v = (n : ℝ) - 1) ∧
  ∃ U, ρ * G.edgeMass ≤ G.cut U

/-- `S` is a `c`-approximate maximum cut of `G`. -/
def Good {n : ℕ} (c : ℝ) (G : WeightedGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ U, c * G.cut U ≤ G.cut S

/-- The tree returns a `c`-approximate maximum cut on every promised graph. -/
def Correct {n q : ℕ} (T : Tree n q) (c ρ : ℝ) : Prop :=
  ∀ G : WeightedGraph (Fin n), Hard ρ G → Good c G (T.eval G.cut)

/-- **Theorem 1.** Every correct deterministic algorithm makes `Ω_{c,ρ}(n² / log³(2n))` cut
queries on some promised graph. -/
def Target : Prop :=
  ∀ c ρ : ℝ, 1 / 2 < c → c ≤ 1 → 0 < ρ → ρ < 1 →
    ∃ κ : ℝ, 0 < κ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ (q : ℕ) (T : Tree n q), Correct T c ρ →
        ∃ G : WeightedGraph (Fin n), Hard ρ G ∧
          κ * (n : ℝ)^2 ≤ (T.cost G.cut : ℝ) * (DetMinCut.logL n : ℝ)^3

end CutQueryComplexity.MaxCutLowerBound
