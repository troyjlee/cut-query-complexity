# A Lean plan for the deterministic weighted Max-Cut lower bound

**Status (2026-12-06): formalized.** All five milestones are proved in `CutQueryComplexity/MaxCutLowerBound/`, with
only the standard axioms: `deterministic_maxCut_lower_bound : Target`, `deterministicComplexity_maxCut_lower_bound`
and `no_subquadratic_maxCut_approx` (`Endpoint.lean`), from the finite construction `exists_indistinguishable_graph`
(`Adversary.lean`). The modules are imported from `CutQueryComplexity/Classical.lean` and audited in
`CutQueryComplexityChecks/Endpoints.lean`. Departures from the text below, none affecting the public statements:

* The specification is in `Spec.lean` and the decision-tree reductions in `Model.lean`.
* `Incidence.lean` proves `2 |Edge n| = n (n - 1)` (`two_mul_card_edge`) rather than `|Edge n| = C(n, 2)`; only
  `8 |Edge n| ≤ 4^L` and `|Edge n| ≤ n²` are used. The total weight is `n (n - 1) / 2`, derived from the degrees.
* The row basis (`exists_row_basis`) uses `exists_linearIndependent'`. Its rows are kept crossing vectors with
  the same span as all of them, and `B x = 0` kills every kept crossing vector through `Submodule.span_le`. Full row rank gives `IsUnit (B Bᵀ).det` directly by a positive
  definiteness argument (`isUnit_det_gram_univ`), not through `Matrix.rank_self_mul_transpose`.
* The initial determinant bound is `r! N^r ≤ N^(2r)` from `Matrix.det_le`, as planned; `r ≤ N` comes from the rank.
* `SignSelection.lean` states Lemma 3 for any family `F` with `8 |F| ≤ 4^k` and rows of squared norm at most
  `(ε / (8k))²`; with `k = L(n)` this is `p = 2L`, `τ = (ε / (4p))²`. The balance condition uses the moment
  inequality at `k = 1`.
* `L(n)³ = o(n^δ)` is proved from `L(n) ≤ (3 / log 2) log n` (via `Nat.log`) and `isLittleO_log_rpow_rpow_atTop`.


Formalize Theorem 1 of *A nearly quadratic deterministic cut-query lower bound for approximating weighted Max-Cut* (`deterministic-maxcut-lower-bound.tex` in the enclosing `ASTRA` workspace). The endpoint should exhibit a promised graph on which a correct deterministic algorithm actually asks $\Omega_{c,\rho}(n^2/\log^3(2n))$ cut queries. It should also give the $51/100$ corollary when one cut carries at least $99/100$ of the total weight.

**First implementation step.** Land the theorem specification and the two decision-tree reductions below. Then prove the even-moment estimate in milestone 3. It is the main new analytic ingredient. The rational matrix argument in milestone 2 can be developed independently. Both feed the same finite graph construction.

## Public theorem

Use the namespace `CutQueryComplexity.MaxCutLowerBound` and export `deterministic_maxCut_lower_bound : Target`. The following specification elaborates with the library’s pinned Lean `4.35.0-rc2`. For $c>0$, comparing the output with every shore is equivalent to comparing it with an attained maximum. The existential shore in `Hard` likewise expresses the promise on the optimum. All ordered pairs of *distinct* vertices have weights in $\mathbb Q\cap(0,2)$. The oracle answers in $\mathbb R$. [Graph and cut definitions](../CutQueryComplexity/Graph/Weighted.lean) · [Total edge weight](../CutQueryComplexity/Graph/Integral.lean) · [Deterministic query trees](../CutQueryComplexity/Model/Deterministic.lean)

```lean
import CutQueryComplexity.Certificate.LowerBound
import CutQueryComplexity.DetMinCut.Parameters
import CutQueryComplexity.GHReduction.Programs
import CutQueryComplexity.Graph.Integral

set_option autoImplicit false

namespace CutQueryComplexity.MaxCutLowerBound

abbrev Tree (n q : ℕ) := DTree (Finset (Fin n)) ℝ (Finset (Fin n)) q

def Hard {n : ℕ} (ρ : ℝ) (G : WeightedGraph (Fin n)) : Prop :=
  (∀ u v, u ≠ v → ∃ w : ℚ, 0 < w ∧ w < 2 ∧ (w : ℝ) = G.w u v) ∧
  (∀ v, G.degree v = (n : ℝ) - 1) ∧
  ∃ U, ρ * G.edgeMass ≤ G.cut U

def Good {n : ℕ} (c : ℝ) (G : WeightedGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ U, c * G.cut U ≤ G.cut S

def Correct {n q : ℕ} (T : Tree n q) (c ρ : ℝ) : Prop :=
  ∀ G : WeightedGraph (Fin n), Hard ρ G → Good c G (T.eval G.cut)

def Target : Prop :=
  ∀ c ρ : ℝ, 1 / 2 < c → c ≤ 1 → 0 < ρ → ρ < 1 →
    ∃ κ : ℝ, 0 < κ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ (q : ℕ) (T : Tree n q), Correct T c ρ →
        ∃ G : WeightedGraph (Fin n), Hard ρ G ∧
          κ * (n : ℝ)^2 ≤ (T.cost G.cut : ℝ) * (DetMinCut.logL n : ℝ)^3

end CutQueryComplexity.MaxCutLowerBound
```

Write $L(n)$ for `DetMinCut.logL n`. It equals $\lceil\log_2(2n)\rceil$ for $n\ge1$. The constants $\kappa,n_0$ can depend on $c,\rho$ and must work for every tree. A tree correct on all weighted graphs satisfying the cut-mass promise satisfies `Correct` by restriction to `Hard`. [Size parameter](../CutQueryComplexity/DetMinCut/Parameters.lean)

## 1. Query model and edge coordinates

Put the specification and replay lemmas in `MaxCutLowerBound/Model.lean`. Let $K$ be the unit complete graph. For a tree of budget $q$, take $Q=$ `Certificate.queriedShores T K` and $S_0=$ `T.eval K.cut`. To rule out budget $q$, the graph construction must work for **every** family $Q$ with $|Q|\le q$ and every output shore $S_0$, producing $G,U$ with

$$
\mathrm{Hard}(\rho,G),\qquad
\mathrm{Certificate.Consistent}(K,G,Q),\qquad
G.\mathrm{cut}(S_0)<c\,G.\mathrm{cut}(U).
$$

Replay makes $S_0$ the output on $G$. This argument accepts $K$ outside the promise. To obtain a lower bound on actual cost, cap any purportedly faster tree at a common budget $b$ using `Prog.toDTree`. Every promised run costing at most $b$ keeps its original output. The checked proofs at the end handle both steps, including rounding the real threshold. [Transcript replay](../CutQueryComplexity/Certificate/LowerBound.lean) · [Program truncation](../CutQueryComplexity/Model/Prog.lean) · [Embedding a tree into a program](../CutQueryComplexity/GHReduction/Programs.lean)

In `MaxCutLowerBound/Incidence.lean` use `Certificate.TreePattern.Pair n`, the pairs $(i,j)$ with $i<j$. Show its cardinality is $N=\binom n2$ by the equivalence $(i,j)\mapsto\{i,j\}$ with `Finset.univ.powersetCard 2` and `Finset.card_powersetCard`. Define the crossing indicator $a_S(e)\in\{0,1\}$ and prove that a nonnegative rational vector $w$ gives a `WeightedGraph` whose cut is the real cast of $a_S\cdot w$. Each crossing edge is counted once. Taking $w=\mathbf1$ gives $K$, $\mathrm{cut}_K(S)=|S|(n-|S|)\le n^2/4$, and degree $n-1$. [Unordered pair index](../CutQueryComplexity/Certificate/TreePattern/Costs.lean) · [Two-element subsets in the library](../CutQueryComplexity/Primitive/Learn.lean)

Form the rows indexed by $Q$, $S_0$, and all singleton shores. Apply `exists_linearIndependent'` over $\mathbb Q$ to select **original rows** spanning their row space. Their matrix $B$ still has $0/1$ entries, and its row count $r$ satisfies $r\le \min(N,|Q|+n+1)$. Prove once that $B(w-\mathbf1)=0$ preserves every one of the original cuts. Adding $S_0$ and the singletons here incurs no oracle queries.

## 2. Rational projection and column deletion

Use `MaxCutLowerBound/Projection.lean` for the identities and `MaxCutLowerBound/Trimming.lean` for the existence theorem corresponding to manuscript Lemma 2. Keep the edge index fixed. For an active finset $J$, let $B_J$ be $B$ with the columns outside $J$ set to zero. Define, over $\mathbb Q$,

$$
H_J=B_JB_J^\top,\qquad P_J=B_J^\top H_J^{-1}B_J.
$$

* From full row rank obtain `IsUnit H_J.det`, initially using `LinearIndependent.rank_matrix` and `Matrix.rank_self_mul_transpose`. Under that hypothesis prove $P^\top=P$, $P^2=P$, $B_JP=B_J$, and $\operatorname{tr}(P)=r$. The last equality follows by cycling the factors with `Matrix.trace_mul_comm`.
* Write $\ell_e=P_{ee}$. The squared norm of row $e$ is $\ell_e$ and the corresponding identity for $I-P$ gives $\ell_e\le1$. If $\ell_e=1$, row $e$ of $P$ is the coordinate row, so $(Px)_e=x_e$. The trace bounds the number of these coordinates by $r$.
* Delete an active $e$ precisely when $\tau<\ell_e<1$. For its column $b$, prove $\det(H_J-bb^\top)=\det(H_J)(1-\ell_e)$. The rank-one identity follows in Lean from `Matrix.det_add_mul` with a negative column and a `Unit` inner index, followed by `Matrix.det_unique`. The factor is positive, preserving invertibility. [Matrix determinant lemma at the pinned revision](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/LinearAlgebra/Matrix/SchurComplement.lean)
* Track $d\tau+\ln|\det H_J|\le\ln|\det H_{\rm all}|$ after $d$ deletions, using $\ln(1-\ell_e)\le-\ell_e$. Every Gram determinant is the cast of an integer, so its nonzero absolute value is at least one. For the initial bound use the permutation expansion `Matrix.det_apply'`. Every entry has magnitude at most $N$, so $|\det H_{\rm all}|\le r!N^r\le N^{2r}$. This yields $d\le 2r\ln N/\tau$. The extra factor two changes only the final constant and saves a separate proof of Hadamard’s inequality.

Induction on `J.card` now returns a full-rank mask with $0\le\ell_e\le\tau$ or $\ell_e=1$ on every retained coordinate. State the lemma for $N\ge2$ and handle $r=0$ with $P=0$. The graph theorem uses $n\ge3$.

## 3. An even moment for quadratic functions on the sign cube

Put this in `MaxCutLowerBound/QuadraticMoment.lean`. The pinned mathlib provides `Real.Lp_add_le_of_nonneg` for finite Minkowski. A search of the pinned dependencies found no Boolean-cube Bonami–Beckner lemma. The application needs only even moments. For independent uniform signs on `Fin n → Bool`, let $E$ denote the normalized finite sum. For $k\ge1$ and $F=a+\sum_i b_i z_i+\sum_{i<j} d_{ij}z_i z_j$, prove

$$
 E\big[|F|^{2k}\big] \le
 \left(a^2+(2k-1)\sum_i b_i^2+(2k-1)^2\sum_{i<j}d_{ij}^2\right)^k .
$$

1. Prove the two-point inequality $\big((x+y)^{2k}+(x-y)^{2k}\big)/2\le (x^2+(2k-1)y^2)^k$. After cancelling odd terms, compare $\binom{2k}{2j}\le\binom{k}{j}(2k-1)^j$. For $j<k$, the ratio of successive values of $\binom{2k}{2j}/\binom{k}{j}$ is $(2k-2j-1)/(2j+1)\le2k-1$. `Nat.choose_succ_right_eq` gives the division-free recurrence.
2. Split off the last sign as $F=A+zB$, with $A$ quadratic and $B$ affine. Average over $z$, then apply normalized finite Minkowski to $A^2$ and $(2k-1)B^2$ in $L^k$. The induction hypotheses for $A,B$ give exactly the displayed coefficient weights. Prove the assertion including the linear and constant parts so that the induction applies to both. At $n=0$ it reduces to equality. [Finite Minkowski at the pinned revision](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Analysis/MeanInequalities.lean) · [O’Donnell, Lecture 16, Corollary 1.3](https://www.cs.cmu.edu/~odonnell/boolean-analysis/lecture16.pdf)

In `MaxCutLowerBound/SignSelection.lean` take the **even** exponent $p=2L(n)$ and $\tau=(\varepsilon/(4p))^2$. The inequality $8N\le(2n)^2\le 2^p$ gives the required tail probability with this choice. Apply the homogeneous case to each low-leverage row of $P$ with its rational coefficients cast to $\mathbb R$. Its squared coefficient sum is $\ell_e$. Markov at $\varepsilon/2$ bounds each failure probability by $2^{-p}$, and the union costs at most $1/8$. Separately $E(\sum_i z_i)^2=n$, so the probability that $(\sum_i z_i)^2>4n$ is at most $1/4$. A finite counting union bound supplies **one** sign vector satisfying both requirements. For its shore $U=\{i:z_i=1\}$, prove $4|\delta U|=n^2-(\sum_i z_i)^2$. This finishes the version of manuscript Lemma 3 needed by the construction.

## 4. Construct the indistinguishable graph

In `MaxCutLowerBound/Adversary.lean` combine the two branches for arbitrary $Q,S_0$, $n\ge3$ and rational $0<\varepsilon<1$. Set $s_{ij}=z_i z_j$, $s^J_e=s_e$ on $J$ and zero elsewhere. Define $w=1-(s^J-Ps^J)/(1+\varepsilon)$ over $\mathbb Q$. The perturbation vanishes outside $J$, hence $B(w-\mathbf1)=B_J(w-\mathbf1)=0$. It also vanishes at unit-leverage coordinates. On the other edges $|(Ps^J)_e|\le\varepsilon/2$ gives $0<w_e<2$, and each such edge crossing $U$ has $w_e\ge2/(1+\varepsilon)$.

Export a finite theorem, `exists_indistinguishable_graph`, with witnesses $G,U,h$. Its conclusions should include rational weights in $(0,2)$ on every distinct pair, consistency on $Q$, equality of the $S_0$ cut with $K$, every degree $n-1$, and all three bounds below. Here $h$ counts deleted edges and retained unit-leverage edges. Singleton cut equality gives the degrees and then the mass. Discarding at most $h$ edges from the hidden cut gives its weight bound.

$$
 W(G)=N,\qquad
 h\le C_\varepsilon(|Q|+n+1)L^3,\qquad
 \mathrm{cut}_G(U)\ge\frac{2}{1+\varepsilon}
             \left(\frac{n^2}{4}-n-h\right).
$$

Use real arithmetic for the lower bound on $\mathrm{cut}_G(U)$, including when $n^2/4-n-h$ is negative. One can take $C_\varepsilon=1+256/\varepsilon^2$ since $\tau^{-1}=64L^2/\varepsilon^2$, $\ln N\le2L$, and $h\le r+2r\ln N/\tau$. This theorem can be checked on its own for a fixed finite query family.

## 5. Constants, corollaries, and library integration

In `MaxCutLowerBound/Endpoint.lean` choose $\max(\rho,1/(2c))<\theta<1$, then choose rational $\varepsilon\in(0,1)$ with $\eta=1-\theta(1+\varepsilon)>0$. Set $\kappa=\eta/(8C_\varepsilon)$. If $q\le\kappa n^2/L^3$, the $q$-dependent part of $4h$ is at most $\eta n^2/2$. Choose $n_0\ge3$ so $4(n+C_\varepsilon(n+1)L^3)\le\eta n^2/2$ thereafter. `DetMinCut.exists_logL7_threshold` already gives the needed $L^3=o(n)$ estimate via $L^3\le\sqrt n$ eventually. This yields

$$
 \mathrm{cut}_G(U)\ \ge\ \theta n^2/2\ >\ \rho N,\qquad
 \mathrm{cut}_G(S_0)\ \le\ n^2/4\ <\ c\,\mathrm{cut}_G(U).
$$

Apply the replay and truncation reductions to finish `Target`. Export two corollaries.

* For the library’s `deterministicComplexity`, use the input subtype `{G : WeightedGraph (Fin n) // Hard ρ G}` and the relation `Good c`. Apply `le_queryComplexity` to put the lower bound $\lceil\kappa n^2/L^3\rceil$ in `WithTop ℕ`. [Complexity API](../CutQueryComplexity/Model/Complexity.lean)
* Specialize to `(51 / 100 : ℝ)` and `(99 / 100 : ℝ)`. For every $\delta,C>0$, for all sufficiently large $n$, every correct tree has a promised run costing more than $C n^{2-\delta}$. Prove $L^3=o(n^\delta)$ using `Real.natCeil_logb_natCast` to upper-bound $L$ and `isLittleO_log_rpow_rpow_atTop`, then compose with the natural-number inclusion. This gives the full truly subquadratic exclusion for every fixed $\delta>0$.

Import the endpoint from `CutQueryComplexity/Classical.lean`. Add each new module to the endpoint axiom audit and pin the main theorem and both corollaries. Include an endpoint check that uses the general theorem with the numerical parameters. Run `lake build`, the two `lake env lean --trust=0` audits on `CutQueryComplexityChecks.lean` and `CutQueryComplexityChecks/Endpoints.lean`, and the existing downstream and axiom-audit scripts. Acceptance requires all three unconditional results to build with only the repository’s allowed axioms. [Classical entry point](../CutQueryComplexity/Classical.lean) · [Endpoint checks](../CutQueryComplexityChecks/Endpoints.lean) · [CI commands](../.github/workflows/ci.yml)

## Checked decision-tree reductions

Append this block to the public specification. The proofs were checked with `lean --trust=0` using the library’s pinned dependencies and matching source modules from revision `d5ec12c`. The matrix trimming, even-moment induction, and assembled lower bound were planned proofs when this plan was written; they are now proved (see the status note at the top).

```lean
namespace CutQueryComplexity.MaxCutLowerBound

theorem fails_of_family {n q : ℕ} (K : WeightedGraph (Fin n)) (T : Tree n q) (c ρ : ℝ)
    (h : ∀ (Q : Finset (Finset (Fin n))) (S : Finset (Fin n)), Q.card ≤ q →
      ∃ (G : WeightedGraph (Fin n)) (U : Finset (Fin n)),
        Hard ρ G ∧ Certificate.Consistent K G Q ∧ G.cut S < c * G.cut U) :
    ¬ Correct T c ρ := by
  intro hT
  obtain ⟨G, U, hG, ha, hbad⟩ := h (Certificate.queriedShores T K) (T.eval K.cut)
    ((Certificate.queriedShores_card_le T K).trans (T.cost_le K.cut))
  have hg := hT G hG U
  rw [Certificate.eval_eq_of_consistent T ha] at hg
  exact (not_lt_of_ge hg) hbad

def capAt {n q : ℕ} (T : Tree n q) (b : ℕ) : Tree n b :=
  DTree.map (fun o : Option (Finset (Fin n)) => o.getD ∅)
    (Prog.toDTree (GHReduction.liftDTree T) b)

theorem capAt_eval {n q b : ℕ} (T : Tree n q) (read : Finset (Fin n) → ℝ)
    (h : T.cost read ≤ b) : (capAt T b).eval read = T.eval read := by
  have hp : Prog.cost read (GHReduction.liftDTree T) ≤ b := by simpa using h
  simp [capAt, Prog.toDTree_eval read _ b hp]

theorem exists_long_run {n q b : ℕ} (T : Tree n q) {c ρ : ℝ} (hT : Correct T c ρ)
    (hb : ∀ T' : Tree n b, ¬ Correct T' c ρ) :
    ∃ G : WeightedGraph (Fin n), Hard ρ G ∧ b < T.cost G.cut := by
  classical
  by_contra! h
  apply hb (capAt T b)
  intro G hG
  rw [capAt_eval T G.cut (h G hG)]
  exact hT G hG

theorem exists_run_above_threshold {n q : ℕ} (T : Tree n q) {c ρ x : ℝ}
    (hx : 0 ≤ x) (hT : Correct T c ρ)
    (hb : ∀ (b : ℕ), (b : ℝ) ≤ x → ∀ T' : Tree n b, ¬ Correct T' c ρ) :
    ∃ G : WeightedGraph (Fin n), Hard ρ G ∧ x < (T.cost G.cut : ℝ) := by
  obtain ⟨G, hG, hcost⟩ := exists_long_run T hT (hb ⌊x⌋₊ (Nat.floor_le hx))
  exact ⟨G, hG, (Nat.floor_lt hx).mp hcost⟩

end CutQueryComplexity.MaxCutLowerBound
```

## Checked determinant and exponent lemmas

This standalone block gives the rank-one update used in milestone 2 and the exponent bound used in milestone 3.

```lean
import CutQueryComplexity.DetMinCut.Parameters
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

set_option autoImplicit false

namespace CutQueryComplexity.MaxCutLowerBound

open Matrix

theorem det_sub_column {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℚ) (hH : IsUnit H.det) (b : ι → ℚ) :
    (H - replicateCol Unit b * replicateRow Unit b).det =
      H.det * (1 - (replicateRow Unit b * H⁻¹ * replicateCol Unit b) () ()) := by
  have h := Matrix.det_add_mul (-(replicateCol Unit b)) (replicateRow Unit b) hH
  simpa only [Matrix.neg_mul, Matrix.mul_neg, ← sub_eq_add_neg,
    Matrix.det_unique, Matrix.sub_apply, Matrix.one_apply_eq] using h

theorem edges_le_even_moment_budget (n : ℕ) :
    8 * n.choose 2 ≤ 2 ^ (2 * DetMinCut.logL n) := by
  have h₁ := Nat.div_mul_le_self (n * (n - 1)) 2
  have h₂ := Nat.mul_le_mul_left n (Nat.sub_le n 1)
  calc
    8 * n.choose 2 ≤ (2 * n)^2 := by
      rw [Nat.choose_two_right]
      nlinarith
    _ ≤ (2 ^ DetMinCut.logL n)^2 := Nat.pow_le_pow_left (DetMinCut.le_two_pow_logL n) 2
    _ = 2 ^ (2 * DetMinCut.logL n) := by
      rw [← pow_mul, Nat.mul_comm (DetMinCut.logL n) 2]

end CutQueryComplexity.MaxCutLowerBound
```
