# Lean formalization plan for the quantum lower bound for weighted global minimum cut

> **Numbering.** This plan cites an earlier draft of [QGMC] (see the README). In [QGMC], its
> Theorem 28 is Theorem 1, Lemma 26 is Theorem 16, Lemma 27 is Lemma 22, Theorem 62 is Theorem 2
> and Corollary 6 is Theorem 3.

> **Status.** Both milestones are formalized in
> `CutQueryComplexity/Quantum/WeightedGlobalMinCut/Lower/`, with standard axioms only.
> First milestone (`M = n`, sequential): `linearWeight_lower`, `weightedGlobalMinCut_lower_linear`,
> `weightedGlobalMinCut_complexity_lower`. Second milestone: `weightedGlobalMinCut_batched_lower`
> (`n ≤ C R T λ (1 + T λ / M²)` for `R` batches and `T` queries, all `n ≥ n₀`, `c₀ λ ≤ M ≤ n`),
> `sequentialTarget`, the value, shore and shore-with-value solvers (`batched_value_lower`,
> `batched_shore_lower`, `batched_good_lower`) and the query-complexity forms
> (`weightedGlobalMinCut_tradeoff_complexity`, `weightedGlobalMinCut_complexity_quarter`,
> `weightedGlobalMinCut_complexity_sqrt`). The second milestone departs from the plan in its input
> law, as explained in the last section. The manuscript is in preparation.

Formalize Theorem 62 in `CutQueryComplexity/Quantum/WeightedGlobalMinCut/Lower/`. The first milestone is an $\Omega(\sqrt{n/\log(2n)})$ lower bound on complete graphs with edge weights in $[8n,13n]$. This already matches the weighted upper bound up to logarithmic factors in the worst case over polynomially bounded weights. The second milestone obtains the same lower bound with weights of order $(n\log n)^{1/4}$ and proves the full tradeoff in batch count and weight magnitude. The baseline is the development version after `cut-query-complexity` v0.1.1, Lean `v4.35.0-rc2`, with `QuantumQueryComplexity` pinned at `bd6b593`. Theorem 62 and its proof (manuscript label `thm:weighted-deficit`) · [Companion upper-bound plan](QUANTUM_WEIGHTED_GLOBAL_MINCUT_PLAN.md)

## The target and the oracle

Write $\lambda=\log(2n)$. For sufficiently large $n$ and integer $c_0\lambda\le M\le n$, every successful algorithm making $T$ full integer cut queries in $R$ fixed batches must satisfy

$$
n\le C\,RT\lambda\left(1+\frac{T\lambda}{M^2}\right).
$$

The regular and marked inputs have exact minimum-cut values $d=(10M+1)(n-1)$ and $d-2$. The following **sequential public statement** type-checks against the pinned library. It quantifies over actual native circuits, all finite workspaces, and their success on every promised input. Export it by specializing the batched result to $R=T$.

```lean
import CutQueryComplexity.Quantum.Model
import CutQueryComplexity.Problem.Basic

open CutQueryComplexity QuantumQueryComplexity
namespace CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower
noncomputable section
open scoped Classical

def degree0 (n M : ℕ) : ℕ := (10 * M + 1) * (n - 1)

def DeficitPromise {n M : ℕ} (G : CapacityGraph (Fin n) (13 * M))
    (marked : Bool) : Prop :=
  (∀ u v, u ≠ v → 8 * M ≤ (G.w u v).val) ∧
  (if marked then
    ∃ u, G.cut {u} = degree0 n M - 2 ∧
      ∀ v, v ≠ u → G.cut {v} = degree0 n M
   else ∀ v, G.cut {v} = degree0 n M)

def logSize (n : ℕ) : ℝ := Real.log (2 * (n : ℝ))

def Paid (C : ℝ) (n M R T : ℕ) : Prop :=
  (n : ℝ) ≤ C * R * T * logSize n * (1 + T * logSize n / (M : ℝ) ^ 2)

def SequentialTarget : Prop :=
  ∃ (C c₀ : ℝ) (n₀ : ℕ), 0 < C ∧ 0 < c₀ ∧
    ∀ (n M : ℕ), n₀ ≤ n → c₀ * logSize n ≤ M → M ≤ n →
    ∀ (T : ℕ) (Work : Type) [Fintype Work] [DecidableEq Work]
      (A : CutQAlg n (13 * M) Bool Work),
      (∀ (G : CapacityGraph (Fin n) (13 * M)) (b : Bool),
        DeficitPromise G b → (2 / 3 : ℝ) ≤ A.prob (capacityRead G) T b) →
      Paid C n M T T

end
end CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower
```

For the batch theorem, define a schedule of positive widths $b_1,\ldots,b_R$ with $\sum b_r=T$. Give the machine arbitrary joint unitaries between batches and arbitrary entangled query registers within each batch. A batch applies the tensor product of the native cut oracles on its active slots, with the library’s idle address available. Prove that the width-one execution reproduces `QAlg.state`, including its initial gate. Resolve zero-query algorithms from one explicit input of each type. This makes the sequential theorem a corollary about the library’s existing model.

The native oracle swaps the blank symbol with the cut answer. Use `Encoding.add_simulates_native` in the lower-bound direction. One forward and one inverse modular addition simulate a native call coherently, including arbitrary prior answer contents. Lift this identity to an entangled batch and charge at most $2R$ additive batches and $2T$ calls. A useful simplification is to take $q=(13M)n^2+1$, the size of `CutAnswer n (13*M)`. Its `Fin` type already has an additive group instance. The character argument only uses cyclic addition, injectivity on the honest answer range, and $\log q=O(\lambda)$. It works at this modulus. [Native-oracle simulation](../CutQueryComplexity/Quantum/Encoding.lean) (`Encoding.add_simulates_native`)

## Build the hard graphs and their Fourier oracles

Use $m=\lfloor n/4\rfloor$ groups with vertices $X,Y,Z,W$ and retain the remaining $n-4m$ vertices at the base edge weight $10M+1$. Index nuisance variables by **ordered** pairs of distinct groups, with values in `Fin (M+1)`. The hidden mark has type `Option (Fin m)`. Define corrections in $\mathbb Z$, prove the bounds, and then construct `CapacityGraph (Fin n) (13*M)`.

Prove three identities in this order.

1. Each off-diagonal block correction has zero row and column sums. In the marked group, lowering $XY,XZ$ and raising $YZ$ lowers only the degree of $X$, by two. Every edge weight on distinct vertices lies in $[8M,13M]$.
2. For a shore with group bits $x_i,y_i,z_i,w_i$, put $u_i=x_i-z_i$ and $v_i=x_i-y_i$. Its value is the base clique cut plus $2\sum_{i\ne j}U_{ij}u_iv_j$ and, for mark $a$, the term $-2u_av_a$. Prove the signed identity before taking residues. This fixes the translation and conjugation signs used later.
3. If both shores have size at least two, the cut weighs at least $16M(n-2)>d$ for $n\ge8$, $M\ge1$. The singleton degrees therefore give the two optimum values. The same argument applies for each residue class of $n$ modulo four.

Purify the independent nuisance variables in an inaccessible register. Embed their basis as orthonormal characters on the product torus $(\mathbb Z/q)^{m(m-1)}$. Use the existing unitary product Fourier matrix, with its counting-measure normalization, and derive the action of the actual oracle on embedded basis vectors and then on arbitrary superpositions. Extend the translations as unitaries on the entire torus before truncating the initial state. Truncation can leave the legal input subspace. The measured success guarantee is invoked on the original legal purification and transferred by norm closeness. A Fourier label $(S,\ell)$ translates the coordinate $ij$ by $2\ell u_iv_j$ and a mark $a$ contributes the inverse diagonal character. The known base-clique phase is common to all marks and can be absorbed into a gate or retained on both sides. A difference of two histories of length at most $T$ has an explicit exponent factorization of inner dimension at most $2T$ over `ZMod q`. Use that factorization directly, including for composite $q$. [Existing product Fourier matrix](../CutQueryComplexity/StarContraction2022/Quantum/FourierProduct.lean) (`productFourier`)

## Prove two reusable lemmas

**Diagonal phases from off-diagonal energy.** For $P_{ij}=\chi(u_i\cdot v_j)$ of inner dimension $p$, prove that $\sum_{i,j\in S,\,i\ne j}|1-P_{ij}|^2\le J|S|$ for every principal set $S$, with $J\ge1$, implies $\sum_i|1-P_{ii}|^2\le C Jp\log q$. This is the algebraic input used by both milestones. The manuscript derives it from an ordered information inequality. The following proposed finite decoding proof gives a route using independent bits, finite counting, and the binomial theorem. Manuscript diagonal lemma (label `lem:both`)

- Set $w_i=|1-P_{ii}|^2$, discard zeros and order by increasing $w_i$. Choose $r_i\le C/\sqrt{w_i}$ with $|1-P_{ii}^{r_i}|\ge\sqrt2$ by taking a suitable multiple of the principal angle. Retain $i$ independently with probability $\rho w_i$, where $\rho=c/J\le1/4$.
- For fixed retained set $S$, encode independent fair bits by $z=\sum_{j\in S}b_jr_jv_j\in(\mathbb Z/q)^p$. Given $z$ and the true earlier bits, their factors can be removed from $\chi(u_i\cdot z)$. Center each later factor $a^{b_j}$ by dividing by a unit square root of $a=P_{ij}^{r_j}$ with nonnegative real part. Its mean is $\operatorname{Re}\sqrt a\in[0,1]$, and $1-\operatorname{Re}\sqrt a\le |1-a|^2/4$. Independence then bounds the mean squared distance of the product noise from $1$ by $C\sum_{j>i} r_j^2 |1-P_{ij}|^2$ over retained $j$. Predict $b_i$ by the closer of $1$ and $P_{ii}^{r_i}$.
- Averaging over $S$, the expected number of prediction errors is at most $C\rho^2\sum_{i<j}\min(w_i,w_j)|1-P_{ij}|^2\le C\rho^2 J\sum_i w_i$. For the last inequality, telescope over the finitely many distinct thresholds of $w_i$ and apply the hypothesis to each upper level set. With $c$ small, some $S$ has size $s\ge \rho\sum_i w_i/2$ and conditional expected error count at most $s/32$. Obtain both properties by averaging $|S|-32\,\mathbb E_b[\#\text{errors}\mid S]$.
- At least $3/4$ of messages then have at most $s/8$ errors. The encoded $z$ and the error mask recover the message successively, since all preceding bits have been recovered when the predictor runs. Thus $(3/4)2^s\le q^p\sum_{j\le s/8}\binom{s}{j}$. The binomial sum is at most $2^{s/8}(3/2)^s$. This gives $s=O(1+p\log q)$ and the desired diagonal bound. Handle $p=0$ directly.

A manuscript-faithful route to the same lemma uses its four-outcome observation channel, a binary Jensen–Shannon lower bound, and the chain rule for a finite product experiment. Apply the resulting ordered inequality to the amplified columns on the randomly thinned set. Both routes give the same input to the hybrid.

**A batch hybrid from diagonal diameter.** Give this lemma a finite torus, translations and mark phases for each query label, and a good initial set. Suppose the squared diagonal diameter of all length-$k$ histories compatible with the same observed torus point is at most $K$ for every batch boundary. Prove $m\le C R K$ for every successful circuit when the good initial mass is at least $1-10^{-6}$. This interface lets either concentration argument supply $K$. Manuscript hybrid (section "A potential for adaptive queries")

Normalize the restriction to the good set and bound the change in final acceptance for each mark by $1/100$. In the real Hilbert space underlying `EuclideanSpace ℂ (Fin m)` choose the nearest point $c_k(\eta)$ to zero in the convex hull of the compatible diagonal vectors, with a default for an empty hull. The finite-hull variance identity gives $m-K/2\le\|c_k\|^2\le m$ on the supported fibers. Appending a batch label $a$ translates the fiber and includes $z(a)c_k$ in the next hull. The metric-projection inequality bounds its squared distance to $c_{k+b}$ by the drop in squared norm. Sum over orthogonal labels against the **unmarked state’s** squared amplitudes. Use multiplication by $\overline{c_k(\eta)_i}$ for the comparison to mark $i$. The drops telescope and Cauchy–Schwarz across $R$ batches gives mean squared hybrid error at most $RK/(2m)$. The final defect measurement gives a positive constant lower bound because the comparison contractions act only on the inaccessible register. Use `qProb_eq_qNormSq_qRestrict` for the measured event. This formulation retains interference between histories on the same fiber. Nearest point and variational inequality (Mathlib `norm_eq_iInf_iff_real_inner_le_zero`, `Mathlib/Analysis/InnerProductSpace/Projection/Minimal.lean`)

The projection step already checks as a standalone Lean proof.

```lean
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Tactic.Linarith

example {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {K : Set F} (hK : Convex ℝ K) {c z : F} (hc : c ∈ K) (hz : z ∈ K)
    (hmin : ‖(0 : F) - c‖ = ⨅ w : K, ‖(0 : F) - (w : F)‖) :
    ‖z - c‖ ^ 2 ≤ ‖z‖ ^ 2 - ‖c‖ ^ 2 := by
  have h := (norm_eq_iInf_iff_real_inner_le_zero hK hc).mp hmin z hz
  simp only [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h
  rw [norm_sub_sq_real, real_inner_comm c z]
  linarith
```

## First endpoint with linear weights

Set $M=n$. A short proof of the needed diameter uses the triangular amplitudes $a_j=\min(j+1,M+1-j)$ on $0\le j\le M$, extended by zero on the cyclic group. Use their normalized squares as the **legal input law** of each nuisance variable. If $\xi$ has the squared Fourier amplitude law and $\omega=e^{2\pi i/q}$, Parseval and a one-step translation give

$$
\mathbb E|1-\omega^\xi|^2
=\frac{\sum_j|a_{j+1}-a_j|^2}{\sum_j a_j^2}
\le \frac{C}{M^2}.
$$

The numerator is at most $M+2$ and a middle interval gives a denominator of order $M^3$. Sum over the $m(m-1)$ coordinates. For $M=n$ the **total** expected energy is bounded by an absolute constant. Markov’s inequality gives one good set of mass $1-10^{-6}$ on which that total is bounded by a larger absolute constant $B$. If two histories are compatible at the same point, the off-diagonal energy of their phase ratio is at most $4B$ by the squared triangle inequality. This gives the hereditary hypothesis with constant $J$ on every nonempty subset. The diagonal lemma gives $K=O(T\log q)$, and the batch hybrid gives $n=O(RT\log n)$.

Export a native decision theorem at capacity cap $13n$ and its adaptive consequence $\Omega(\sqrt{n/\log n})$. The triangular window is a proposed simplification for this first endpoint. It allows the graph, physical simulation, and adaptive hybrid to be audited before undertaking the more precise concentration proof.

## Second endpoint with the full weight dependence

Use the manuscript’s packet $D_L(\eta)^k$, where $D_L=L^{-1}\sum_{j=0}^{L-1}e^{-ij\eta}$, $k=\lceil C_2\lambda\rceil$ and $L=1+\lfloor M/k\rfloor$. Its Fourier support lies in $[0,k(L-1)]\subseteq[0,M]$. Choose $c_0$ large enough that $L$ exceeds a fixed constant. Prove the following three estimates with failure probabilities small enough for the same hybrid lemma. Weighted packet and loss tests (manuscript section `sec:integer-weight-deficit`)

1. **One coordinate.** Prove grid normalization $\gtrsim1/(L\sqrt k)$ and tail probability at most $n^{-30}$ outside $|\eta|\le A/L$, for fixed $A>4\pi$. Inside that arc, an elementary proof of $|D_L|^2\le\exp(-c_A L^2\eta^2)$ uses the cosine average over pairs. Retain differences between $L/(4A)$ and $L/(2A)$ and apply $1-\cos t\ge c t^2$ for $|t|\le1$. Sum the Gaussian bound on the finite grid. Under the normalized one-coordinate arc restriction, $m_1=\mathbb E e^{i\eta}\ge1/2$ is real, and centered real projections of $Y=e^{i\eta}/m_1$ have sub-Gaussian variance proxy $C/(kL^2)$. Retain the product of these arcs first, so the coordinates are still independent. Connect the scalar bound to `ProbabilityTheory.HasSubgaussianMGF.sum_of_iIndepFun`. Pinned concentration lemma (Mathlib `ProbabilityTheory.HasSubgaussianMGF.sum_of_iIndepFun`, `Mathlib/Probability/Moments/SubGaussian.lean`)
2. **One good set for all histories.** On $s$ groups one query has at most $16^s q$ distinct restrictions, up to an idle label. Count two histories and all choices of the $s$ groups. For a test matrix of off-diagonal energy $E$, the centered squared-loss difference has variance proxy $CE/(kL^2)$. Prove a single simultaneous bound by a finite union bound. Apply the tests at both compatible endpoints with conjugate candidates, so the two loss differences cancel. This yields $E_S\le C[T\lambda+s(T+\lambda)]/(kL^2)$, together with $E_S\le Cs^2/L^2$ from the arcs. Give the $E=0$ case its own branch.
3. **Recover the stated tradeoff.** For $s\le\lambda$ the arc bound gives $E_S/s\le C\lambda^2/(kL^2)$. For $s\ge\lambda$ the loss bound gives $E_S/s\le C(T+\lambda)/(kL^2)$. Use $J=C[1+(T+\lambda^2)/(kL^2)]$ in the two reusable lemmas. If $T<\lambda^2$, then $R\le T$ and this would force $n=O(\lambda^7)$, impossible for sufficiently large $n$. Consequently one can take $J=C[1+T/(kL^2)]$. Substitute $kL^2=\Theta(M^2/\lambda)$ and $m=\lfloor n/4\rfloor$ to obtain the batched endpoint.

## Exports and verification

The proposed library plan path is `docs/QUANTUM_WEIGHTED_GLOBAL_MINCUT_LOWER_PLAN.md`. Use the dependency order `HardFamily` and `BatchOracle`, then `PhaseDiameter` and `ConvexHybrid`, followed by `LinearWeightLower`. The modules `DirichletPacket` and `TypicalHistories` supply the second input to the same hybrid. `Endpoint` exports the batched tradeoff, `SequentialTarget`, and the following corollaries.

- Adaptive decision and exact cut **value** require $\Omega(\min\{\sqrt{n/\lambda},(nM^2/\lambda^2)^{1/3}\})$ queries. For the algebra, write the sequential inequality as a sum of quadratic and cubic terms and observe that one is at least half the left side. Taking $M=\lceil n^{1/4}\rceil$ gives $\Omega(\sqrt n/\lambda^{2/3})$. Taking $M=\lceil(n\lambda)^{1/4}\rceil$ gives $\Omega(\sqrt{n/\lambda})$.
- A solver returning an optimal **shore alone** becomes a decision algorithm by querying that shore once and comparing its exact value to $d-2$. Use `QAlg.postQuery`, charge $(R+1,T+1)$ in the batched version, and absorb the additive constants for sufficiently large $n$. A solver returning both value and shore can use its value immediately. Pass from lower bounds on every admissible query count to `quantumComplexity` using `le_queryComplexity` with a discrete lower threshold. Post-query readout (`QAlg.postQuery`, `QuantumQueryComplexity/Quantum/PostQuery.lean` in the pinned library)
- Run `lake build` and the repository’s `--trust=0` checks in `CutQueryComplexityChecks.lean` and `CutQueryComplexityChecks/Endpoints.lean`. Pin the linear-weight theorem, the unrestricted native tradeoff, and the value and shore corollaries in the axiom audit. The final theorems must discharge their probability, simulation, diameter and concentration premises.

Lean has checked the sequential target type, the two local Boolean cut identities, the strict nonsingleton-cut inequality, the projection step, and the squared triangle estimate used by the linear-weight window. The native simulation and Fourier declarations also elaborate on this pin. A separate finite check evaluated all 34,488 proper shores across 36 examples on 8–11 vertices, exercising all four remainders, the cut formula, edge bounds and minimum-cut values. The phase bound, hybrid, and packet estimates above are implementation milestones.

## Formalization notes: the reusable core

- `Lower/Basic.lean`: the plan's statements. `SequentialTarget` is only stated (second milestone).
  `deficitPromise_minCut_value` gives the minimum-cut values from the promise alone, for `n ≥ 8`,
  `M ≥ 1`.
- `Lower/HardFamily.lean`: `hardGraph`, with the signed identity `hardGraph_cut` proved over `ℤ`
  on every shore, and `hardGraph_deficitPromise`.
- `Lower/PhaseDiameter.lean`: `diagonal_phase_le` with `C = 88320`, by the plan's finite decoding
  proof. Instead of a unit square root of each factor, `noise_bound` removes the mean of the whole
  noise product by one unit constant: the mean is `∏ (1 + a_j) / 2`, and
  `1 - ‖(1 + a) / 2‖ ≤ |1 - a|² / 4`. The telescoping over the thresholds of `w` is the induction
  `sum_min_mul_le`, and the random thinning is `exists_thinned`.
- `Lower/ConvexHybrid.lean`: `convex_hybrid`, the sequential (`R = T`) case of the plan's hybrid.
  The amplitude `ψ₀` is neither normalized nor required to be legal, so the truncated start needs
  no renormalization. The batched form is left to the second milestone. The proved constant is
  `Σ_i ‖Ψ^{(i)} - c_i Ψ‖² ≤ T K ‖ψ₀‖²`, so for a normalized start and `m` marks the mean squared
  error is at most `T K / m`. The plan's variance identity would give `T K / (2m)`; the proof uses
  the simpler `‖c‖² ≥ m - K` (`hull_normSq_ge`), which only changes the constant.

## Formalization notes: the linear-weight endpoint

- `Lower/PhaseOracle.lean`: a departure from the plan's route through
  `Encoding.add_simulates_native`, which needs an extra register. The native oracle is conjugate to
  a fixed swap by the addition on the answer register itself (`oraclePerm_eq`), and the Fourier
  transform of that register, fixing the blank, diagonalizes the addition (`regF_mul_addPerm`). So
  one native query is two phase queries around a fixed gate (`regF_oracle`), with no extra
  workspace, on every state, including idle addresses and non-blank answers. The modulus is the
  plan's `q = 13 M n² + 1`.
- `Lower/TorusFourier.lean`: the normalized transform on `(ℤ/q)^{pairs}` with Parseval, the transfer
  `torus_transfer` to the phase model, and the Markov bound `mass_high_energy_le`.
- `Lower/TriangularLaw.lean`: the plan's triangular window `triZ` and its normalization `triAmp`;
  the unit shift `x ↦ x + 1` moves `triAmp` by at most `128 / M²` in squared norm
  (`triAmp_step_le`).
- `Lower/HardModel.lean`: `hardModel` and `hard_diameter`. `Lower/NativeCompile.lean`: a `T`-query
  algorithm is a `2T`-step run, and `physRun_even` identifies that run on a legal input with the
  algorithm's actual state.
- `Lower/LinearWeightLower.lean`: at `M = n` the total expected energy is at most `8`; the good set
  has energy at most `B = 80000` and misses at most `10⁻⁴` of the squared mass. The success
  guarantee is used only on legal inputs, and the truncated start is compared to the legal
  purification in norm. The final constant is `C = 2048000000 · C₀`, where `C₀` is the constant of `diagonal_phase_le`
  (`88320` in its proof).

## Formalization notes: batched queries

- `Lower/BatchOracle.lean`: a machine has `B` query registers, each a copy of the library's address
  and answer registers, entangled arbitrarily with each other and a workspace. `batchOracle a w`
  applies the library's native oracle to registers `0, …, w - 1`. `BatchAlg.state_ofQAlg` and
  `BatchAlg.prob_ofQAlg` identify a library `QAlg` with the width-one schedule, including its initial
  gate. `batchF_oracle` is `regF_oracle` on all active registers at once, by the tensor rule
  `tensMat_mul`; as in the sequential case, no extra workspace is needed.
- `Lower/BatchHybrid.lean`: `batch_hybrid` keeps the centers of `convex_hybrid`, the minimum-norm
  points of the hulls of the **elementary** histories, read at the cumulative widths. So the
  diameter hypothesis is the same object for every schedule, and only the Cauchy-Schwarz factor
  changes from `T` to `R`.
- `Lower/BatchDecision.lean`: `batch_phase_decision_lower` gives `|ι| / 25 ≤ 2 R K`, with `K` an upper
  bound on the **squared** diagonal diameter at elementary time `2 Σ_r w_r`. For `R = 0` it says `ι` is empty, so a zero-query
  algorithm cannot succeed on a family with at least one mark.

## Formalization notes: the tradeoff

- **Departure from the plan: the input law.** The plan purifies each nuisance weight with the
  amplitude whose transform is `D_L^k`. Here each weight is a **sum of `k` independent uniform
  values on `{0, …, L - 1}`**, purified copy by copy on the torus `Pairs × Fin k`
  (`Lower/CopyTypical.lean`). A query translates all `k` copies of a pair by the same amount, so the
  overlap of a coordinate with its translate is exactly the `k`-th power of the overlap for one
  uniform copy. The weights remain legal (`k (L - 1) ≤ M`), and the statements of the decision,
  solver and complexity endpoints do not mention the law. This removes the Dirichlet tail, arc
  and sub-Gaussian estimates.
- `Lower/UniformCopy.lean`: `uF_affinity`, the overlap bound `exp(-min(1, L² |1 - χ(d)|²) / 1152)` for
  one copy, from one moment of the law at a lag `r ≤ L / 2` (`exists_pow_ge`, `autocorr_ge`).
- `Lower/CopyTypical.lean`: the good set has two families of comparisons. Family 1, on the copies of
  one pair and each shift with `L |1 - χ(d)| ≥ 1`, replaces the plan's arcs: it costs a union bound
  over `m² q` events of mass at most `exp(-k / 1152)`, which is why `k = ⌈17280 λ⌉`. Family 2 is the
  union bound over sets `S` and local restrictions, as for simple graphs. Together they give
  `hereditary_H` with `J = 1 + (k² + 1152 (λ + 7 L' + 11)) / (k L²)`.
- `Lower/BatchLower.lean`: `tradeoff_core`, and the two regimes of `jH_bounds`. For `T < λ²` the bound
  forces `n = O(λ⁶)`, which is impossible for large `n`; for `T ≥ λ²` it is the plan's tradeoff.
- `Lower/TradeoffEndpoint.lean`: the corollaries. A shore solver gets one more batch of one query
  (`BatchAlg.postShore`): the address of its output is written to a fresh register, which is moved
  to position `0` and queried. `BatchAlg.postShore_prob` is its exact output law.
