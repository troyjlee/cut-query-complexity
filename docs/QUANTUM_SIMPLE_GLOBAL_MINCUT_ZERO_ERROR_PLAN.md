# Lean formalization plan for the zero-error quantum lower bound for simple minimum cut

> **Status.** Formalized, with standard axioms only, in
> `CutQueryComplexity/Quantum/SimpleGlobalMinCut/Lower/ZeroError/` on top of the library-independent
> parts in `QuantumQueryComplexity` (`Polynomial/FiniteTorusDifference`,
> `Quantum/LowerBound/PhaseSupport`, `PhaseMatrix`, `ProductOverlap`, `Quantum/Stopping/`):
> `certifiesHigh_lower` (and `certifiesHigh_lower_of` at any fixed completeness,
> `certifiesHigh_lower_add` for the additive answer register), `zeroErrorValue_expected_lower`,
> `zeroErrorShore_expected_lower`, `zeroErrorGood_expected_lower`, the worst-case and
> all-simple-graphs forms, and the bound for two cutoffs (`zeroErrorValue_stepLaw`), for measured
> computations (`zeroErrorValue_measured`) and for adaptive programs (`zeroErrorValue_program`). The
> constants `C` and `c` are universal. The bounds at fixed completeness hold for every `N ≥ N₀` with a
> universal `N₀`, which is not computed; in `certifiesHigh_lower_of` the constant `C` does not depend
> on the completeness `a`, and the threshold is `N₀(a)`. The development pinned
> `QuantumQueryComplexity` at commit `1289c2e2c0241a244ea8cde6fcdc488efed90fbd`, whose library
> code was later released as `v0.3.0`; the repository now pins `v0.3.0`.
> The baseline and pins named in the text below are those of the plan. **Not**
> formalized, as the plan says: the tradeoff with small leakage on at most `k < m` switches,
> exponentially rare completeness, conditioning on a narrow spectral interval, and the corollaries of Theorem 142 on
> reductions and witnesses. The manuscript is in preparation.
>
> **Differences from the plan.** (1) The kernel of the finite-torus estimate is
> `D_{2b} D_b / (q |I_b|)`, a product of two Dirichlet sums over balls of frequencies, in place of
> `2 F_{2b} - F_b`; its multiplier is one on `|u|_q ≤ b` by a direct count. (2) The good set masks the
> Fourier transform of the nuisance **amplitude**, which is then transformed back, so the truncated
> acceptance is again an average of genuine runs. (3) The family over the whole torus is the affine
> family of oracle inputs `a(U, t)`, so the existing phase-oracle model (`zqState`) is used directly and
> no marked phase model is needed. (4) In the measured model a halted branch is not rerouted to the idle
> address: its label is absorbing, and the oracle calls of the other branches change neither its label
> nor its norm. (5) In the two-cutoff interface (`StepLaw`) the prefixes are lower approximations,
> monotone in each cutoff separately; that they form one joint law of queries and steps is a separate
> property which the bound does not use.

Prove that every always-correct quantum algorithm for the exact minimum-cut value of a connected simple graph needs $\Omega(\sqrt{N/\log(2N)})$ full cut queries in expectation. The expectation can be taken over the algorithm and the explicit **regular-input distribution alone**. The fixed-budget theorem underneath it has one-sided error. On the regular distribution the algorithm reports the higher value $d$ with probability at least $1/2$. On every odd switch pattern its probability of reporting $d$ is zero, averaged over the same random intergroup blocks. A logical switch lowers the degree of one vertex by two. The proof uses simultaneous switches. Theorem 142 (manuscript) · Odd-switch extension (manuscript)

The implementation baseline is `cut-query-complexity` at `af0d1f5038b1`, with `QuantumQueryComplexity` pinned to `bd6b593be115` and Lean `v4.35.0-rc2`. The separate upstream checkout at `2880060914c9` already contains the finite-program cutoff and the cyclic phase-oracle simulation. Bring those APIs in through a tested dependency update. Proposed declarations below are new unless identified as existing. [Cut library manifest](../lake-manifest.json) · Upstream cutoff semantics (`QuantumQueryComplexity/Quantum/Program.lean` in `QuantumQueryComplexity`)

## Public statements

Use `ConnectedInput`, `read`, `valueGood` and `shoreGood` from the existing simple lower bound. For $m=2\lfloor N/8\rfloor$, let `F h S` be the connected graph with block assignment `h` and switch set `S : Finset (Fin m)`. Quantify over every finite workspace and arbitrary input-independent gates. The following definitions elaborate on the cut library's current pin, with `N m : ℕ`, `Noise W : Type`, `[Fintype Noise] [Nonempty Noise] [Fintype W] [DecidableEq W]` in scope. [Native oracle](../CutQueryComplexity/Quantum/Model.lean) · [Existing input and output relations](../CutQueryComplexity/Quantum/SimpleGlobalMinCut/Lower/Basic.lean)

```lean
def highAvg (F : Noise → Finset (Fin m) → ConnectedInput N)
    (A : CutQAlg N 1 Bool W) (T : ℕ) (S : Finset (Fin m)) : ℝ :=
  (∑ h : Noise, A.prob (read N (F h S)) T true) / (Fintype.card Noise : ℝ)

def CertifiesHigh (F : Noise → Finset (Fin m) → ConnectedInput N)
    (A : CutQAlg N 1 Bool W) (T : ℕ) : Prop :=
  (1 / 2 : ℝ) ≤ highAvg F A T ∅ ∧
    ∀ S : Finset (Fin m), Odd S.card → highAvg F A T S = 0

def squareCost (C : ℝ) (N T : ℕ) : Prop :=
  (N : ℝ) ≤ C * (T : ℝ)^2 * Real.log (2 * (N : ℝ))
```

Export three downstream theorems, using the concrete family constructed in the library.

1. `certifiesHigh_lower` gives universal $C>0,N_0$ such that `CertifiesHigh hardInput A T → squareCost C N T` for every $N\ge N_0$. A Boolean readout maps the higher report to `true` and every other output, including timeout, to `false`.
2. `zeroErrorValue_expected_lower` gives $c\sqrt{N/\log(2N)}\le\mathbb E_{h,A}\tau(A,F(h,\varnothing))$. State the cost in `ℝ≥0∞`, including infinite expectation. Export the worst-case lower bound on connected simple graphs as a corollary.
3. `zeroErrorShore_expected_lower` gives the same order for an algorithm returning an optimal shore. Query the returned shore once and compare its cut to $d$. Carry this extra query through the expectation bound and absorb the additive one for large $N$. A solver returning both value and shore supplies the value directly. Post-query probability identity (`QuantumQueryComplexity/Quantum/PostQuery.lean` in `QuantumQueryComplexity`)

## Repository ownership

| Owner and proposed module | Public result |
|---|---|
| `quantum-query-complexity`, `Quantum/Stopping` | Halting probabilities by query count, realizability of each finite cutoff, the tail-sum expected cost, and the conversion from a distributional one-sided lower bound to a Las Vegas expected lower bound. These apply to any finite oracle alphabet and output relation. |
| `quantum-query-complexity`, `Quantum/LowerBound/PhaseSupport` | Fourier support of an acceptance probability for a parameterized phase oracle with an inaccessible translated register. Include the transfer from legal inputs and the estimate for discarding a small amount of squared amplitude. |
| `quantum-query-complexity`, `Polynomial/FiniteTorusDifference` | A finite cyclic Fourier estimate forcing many large coordinate frequencies from a large alternating sum on a Boolean cube. State it for scalar functions and arbitrary sufficiently large cyclic moduli. Its harmonic-analysis lemmas can also be used independently of the oracle model. |
| `quantum-query-complexity`, `Quantum/LowerBound/PhaseMatrix` and the recording-oracle utilities | The graph-independent counting bound for a factorized character matrix with many large diagonal entries, and the product-distribution overlap test from two character moments. Move the existing decoding and thinning proofs with compatibility aliases for their downstream users. |
| `cut-query-complexity`, `Quantum/SimpleGlobalMinCut/Lower/ZeroError/` | The regular hard family at every order, the block law, cut signs, protected pairs and padding, the count of possible cut labels, and the native minimum-cut endpoints. The dependency points from this library to the quantum library. |

## First upstream proof using only finite Fourier analysis

For the zero-error endpoint it suffices to force a **constant fraction of large frequencies**. The manuscript's radius-dependent interpolation lemma assumes $4\mid q$. The following estimate works directly with the native alphabet of size $q=N^2+1$, including both of its possible residues modulo four. Manuscript mixed-difference lemma (manuscript) · Cyclic Fourier coefficients and inversion (`QuantumQueryComplexity/Quantum/Records/ZqFourier.lean` in `QuantumQueryComplexity`)

Let $D=2^{16}$, $q\ge2D$, $b=\lfloor q/D\rfloor$. Write $|u|_q=\min(u.\mathrm{val},q-u.\mathrm{val})$. Prove the following implication for any $p:(\mathbb Z/q)^m\to\mathbb C$ bounded by one. If every frequency with nonzero Fourier coefficient has at most $m/2$ coordinates satisfying $|u_i|_q>b$, then
$$
\left|2^{-m}\sum_{S\subseteq[m]}(-1)^{|S|}p(\mathbf1_S)\right|\le4^{-m}.
$$

1. Use counting convolution, the point mass at zero as its identity, and $\Delta=(I-\mathrm{shift}_1)/2$. Set $F_s(x)=|\sum_{j<s}\chi(jx)|^2/(qs)$. Character orthogonality gives $\sum_x F_s(x)=1$ and its triangular Fourier multiplier. Thus $P=2F_{2b}-F_b$ has multiplier exactly one on $|u|_q\le b$. This convention uses multiplier $\sum_x P(x)\overline{\chi(ux)}$. Account for the normalization when using the library's unitary Fourier transform.
2. Parseval on the Dirichlet sum and $|1-e^{2\pi i j/q}|\le2\pi j/q$ give $\|\Delta F_s\|_1\le2\pi s/q$. For the squared modulus use $||z|^2-|w|^2|\le|z-w|(|z|+|w|)$ and Cauchy–Schwarz. Hence $\|\Delta P\|_1\le10\pi b/q\le1/128$ and $\|\Delta(I-P)\|_1\le2$.
3. Expand the product of the $m$ differences, choosing $P$ or $I-P$ in each coordinate. A term choosing $I-P$ more than $m/2$ times annihilates every supported character. The others have operator norm at most $(1/128)^{m-j}2^j$ with $j\le m/2$. Their sum is bounded by $2^m(2/128)^{m/2}=4^{-m}$. The proof uses finite sums throughout.

## Graph and oracle construction

Implement `HardFamily` using the paper's four-vertex groups and its deterministic padding for $N=4m+r$, $0\le r\le7$. Row and column sums of two in each random $4\times4$ block preserve degrees. Deleting $XY,XZ$ and adding $YZ$ inside every selected group lowers just its root by two. Prove the singleton cut formula for every switch set, the existence of the $d$-regular null graph for every block assignment, and $d-2>N/2$. For $2\le j\le N/2$, the bound $j(\delta-j+1)>\delta$ identifies all minimizers as singleton cuts up to complementation. Positive lower bounds on all proper cuts also give connectedness. The existing three-layer construction has universal vertices on its public side, so its unmarked distribution would lose the regular-input conclusion. Four-vertex construction and padding (manuscript) · [Existing dense-cut bound](../CutQueryComplexity/Quantum/SimpleGlobalMinCut/Lower/HardFamily.lean)

Implement `BlockOracle` with the three distinguished blocks $B_0,B_+,B_-$ inside the **full** uniform margin-two block law. Prove the two relative off-diagonal cut contributions $2u_i v_j,2u_j v_i$ and the switch contribution $-2u_i v_i$, with $u_i=x_i-z_i$, $v_i=x_i-y_i$. Track every block symbol in the purification, and use the two distinguished coordinates as observations. For each native call use the existing two-phase simulation, including its idle address, arbitrary work registers and final readout. Thus $T$ calls give $L=2T$ phase steps. A pair of histories has an exponent-difference matrix factoring through at most $2L$ coordinates over `ZMod q`, also for composite $q$. Signed cut identity (manuscript) · [Current compiler](../CutQueryComplexity/Quantum/SimpleGlobalMinCut/Lower/Oracle.lean) · Upstream cyclic simulation (`QuantumQueryComplexity/Quantum/ZqSimulation.lean` in `QuantumQueryComplexity`)

The current `PhaseModel` uses `Option ι` for a single distinguished mark. For a parameter $t$, multiply its common phase by the switch character for $t$ and run the resulting model with `none`. This keeps the existing compiler applicable at every Boolean corner. The frequency of a switch is the negative of the matching diagonal exponent, which has the same chord length.

The same phase bound also covers the manuscript's additive answer register. Instantiate it at the paper's power-of-two $q>N^2$ and use `addOracleMat_eq_fourier_phase` to turn each modular addition into one phase query and input-independent Fourier gates. This yields a second oracle convention for the downstream theorem from the same upstream proof. Additive-oracle identity (`QuantumQueryComplexity/Quantum/ZqOracle.lean` in `QuantumQueryComplexity`) · Manuscript oracle convention (manuscript)

## Connect native acceptance to the Fourier estimate

1. **Bound one overlap, then all histories.** In one block with $b_* = |\mathcal B|$, the two character expectations under its Fourier-coordinate probability law both equal $1/b_*$. Expand the normalized categorical amplitude and use orthogonality for $q\ge3$. Generalize the existing `pair_affinity_of_moments` from $1/3$ to $1/b_*$. For a translation with observed phases $z_+,z_-$, the overlap of the nonnegative square-root densities is at most $\exp(-(|1-z_+|^2+|1-z_-|^2)/(16b_*^2))$. Multiply over independent blocks. In the full product, writing $f$ for the absolute initial amplitude, the mass of the event $f(\xi)\le f(\xi-u)$ is bounded by $\sum_\xi f(\xi) f(\xi-u)$. [Existing affinity proof](../CutQueryComplexity/Quantum/SimpleGlobalMinCut/Lower/PairLaw.lean) · [Product comparison](../CutQueryComplexity/Quantum/SimpleGlobalMinCut/Lower/TypicalHistories.lean)
2. **Use one good set.** Exclude the preceding bad comparisons for all ordered pairs of length-$L$ histories whose observed off-diagonal energy exceeds $C(L+1)m$. Their number is at most $((2^N+1)q)^{2L}$. Its logarithm is $O(Lm)$ on this family. Choose $C$ so the discarded squared mass is at most $\eta=2^{-2m-10}$. Two surviving starts that reach the same terminal nuisance coordinate cannot give opposite strict likelihood comparisons. Their energy is therefore below the threshold. The bounded-degree protected pairs add $O(m)$ to the full off-diagonal energy. Only the global test is needed for this proof.
3. **Prove the support theorem upstream.** Extend the switch parameter to $t\in(\mathbb Z/q)^m$ by its per-label diagonal character. At a Boolean corner prove that the *untruncated* measured probability is the original average over legal graphs. Extend the unitary translations on the whole torus before masking the initial vector to the good set. Induction on the run gives amplitudes supported on the sums of the diagonal labels of compatible histories. Squaring and summing over work outcomes and terminal nuisance coordinates gives differences of history sums **within the same terminal coordinate**. The input-independent gates may interfere arbitrarily within each coordinate. Masking leaves a subnormalized state, so its acceptance $p(t)$ lies in $[0,1]$ on the whole grid and differs from the original probability at every corner by at most $2\sqrt\eta$. [Legal measurement transfer](../CutQueryComplexity/Quantum/SimpleGlobalMinCut/Lower/Oracle.lean) · Measurement as squared norm (`QuantumQueryComplexity/Quantum/Measurement.lean` in `QuantumQueryComplexity`)
4. **Extract one expensive frequency.** On the original cube the normalized alternating sum is at least $2^{-m-1}$, since the null contributes at least $1/2$, every even term is nonnegative and odd terms vanish. Masking costs at most $2\sqrt\eta$. For $m\ge3$ the result exceeds $4^{-m}$. The finite Fourier lemma yields a supported frequency with more than $m/2$ large coordinates. On each, $|1-\chi(u_i)|\ge4|u_i|_q/q\ge2/D$.
5. **Decode the corresponding history pair.** Prove the reusable statement that if $P_{ij}=\chi(a_i\cdot b_j)$ factors through $r'$ coordinates, its total off-diagonal energy is at most $Jm$ with $J\ge1$, and at least $m/2$ diagonals have $|1-P_{ii}|\ge\delta>0$, then $m\le C_\delta J(r'\log q+1)$. Indeed `exists_pow_far` gives bounded column powers $O_\delta(1)$ that make the chosen diagonals have squared distance at least two. The powered upper-triangular energy is at most $C_\delta Jm$. Apply `exists_thinned` on these coordinates with retention $c_\delta/J$. Its objective, retained cardinality minus 32 times the retained energy, is at least $c'_\delta m/J$ for one subset. On it `decode_card_le` gives cardinality at most $10(r'\log q+1)$. Apply this with $r'\le2L$, $J=C(L+1)$ and $\delta=2/D$. Then $m\le C'(L+1)(L\log q+1)$. A zero-query circuit has the same acceptance on every input, so certification forces $T\ge1$. With $N=\Theta(m)$, $L=2T$ and $q=N^2+1$ this gives `squareCost`. [Column powers](../CutQueryComplexity/Quantum/WeightedGlobalMinCut/Lower/PhaseDiameter.lean) · [Thinning](../CutQueryComplexity/Quantum/WeightedGlobalMinCut/Lower/PhaseDiameter.lean) · [Decoder](../CutQueryComplexity/Quantum/WeightedGlobalMinCut/Lower/PhaseDiameter.lean)

For any other fixed regular-law completeness $a>0$, take $\eta=a^2 2^{-2m-6}$ in the good-set step. The alternating sum after masking is at least $3a\,2^{-m}/4$, which exceeds $4^{-m}$ for all sufficiently large $m$.

## Expected query counts upstream

Use a cumulative law `halted x B o : ℝ≥0∞` for returning `o` by query $B$. For each $B$, require **one** native $B$-query algorithm, common to all inputs, with these exact probabilities for `some o`. Its `none` probability is the residual mass. This gives the following interface for finite types, with `cutoffLaw h B x (some o) = (h x B o).toReal` and `cutoffLaw h B x none = (1 - ∑ o, h x B o).toReal`.

```lean
structure PrefixLaw (read : X → I → σ) (O : Type) [Fintype O] [DecidableEq O] where
  halted : X → ℕ → O → ℝ≥0∞
  mono_halted : ∀ x o, Monotone fun B => halted x B o
  subprob : ∀ x B, (∑ o, halted x B o) ≤ 1
  realize : ∀ B, Realizes read B (cutoffLaw halted B)
```

Define $\mathbb E_x\tau=\sum_{B\ge0}(1-\sum_o\mathrm{halted}(x,B,o))$. This counts calls along the run and assigns infinite cost to positive probability of running forever. Define zero error by zero mass for every incorrect completed output at every cutoff, with almost-sure termination on the promise. Prove the distributional conversion for every `PrefixLaw`. Each operational model can then supply its own realization proof.

Supply a construction of this interface for measured quantum computations with persistent quantum memory and finite prefixes. Defer measurements into fresh transcript registers, record the first halted output and its time in an absorbing label, and use the idle address on those branches thereafter. For each finite cutoff, summing the recorded branches gives the prefix law. This covers unbounded stopping times by handling each finite prefix. The existing `Prog.cutoff`, `budget_cutoff_le` and `Prog.realizes` also provide the instance for finite adaptive trees of fresh subroutine calls. Prove that timeout can only remove mass from a completed output. `law_cutoff_ge` already supplies the opposite inequality up to the overrun probability. Upstream finite programs (`QuantumQueryComplexity/Quantum/Program.lean` in `QuantumQueryComplexity`) · Existing realization interface (`QuantumQueryComplexity/Quantum/ProductRun.lean` in `QuantumQueryComplexity`)

If the operational language also permits unbounded computation between queries, use a second cutoff $s$ on computation steps. Realize each finite $(B,s)$ prefix in $B$ query rounds. Its completed-output masses increase to the cumulative law as $s$ grows. Once the query cutoff preserves regular-law acceptance $3/4$, one common finite $s$ preserves at least $1/2$ by monotone convergence. Every prefix retains perfect soundness. This version only requires realizability for the finite $(B,s)$ prefixes.

For finite $M=\mathbb E_{h,A}\tau$ on the regular law, take $B=\lfloor4M\rfloor$. For the averaged tail $u(t)=\Pr(\tau>t)$, monotonicity gives $(B+1)u(B)\le\sum_{t\ge0}u(t)=M$, hence $u(B)\le1/4$. This also covers $M=0$. Reporting high only on a completed high answer yields completeness at least $3/4$ on the regular law and preserves exact zero soundness on odd switches. Apply the fixed-budget theorem and use $B\le4M$. The same argument works for any oracle, any null distribution and any disjoint class with perfect soundness. Manuscript expected-cost reduction (manuscript)

The scalar inequality in this conversion already checks in Lean.

```lean
lemma cutoff_tail (u : ℕ → ℝ≥0∞) (hu : Antitone u) (B : ℕ) :
    ((B + 1 : ℕ) : ℝ≥0∞) * u B ≤ ∑' t, u t := by
  calc
    _ = ∑ _t ∈ Finset.range (B + 1), u B := by simp
    _ ≤ ∑ t ∈ Finset.range (B + 1), u t := by
      exact Finset.sum_le_sum fun t ht => hu (Nat.le_of_lt_succ (Finset.mem_range.mp ht))
    _ ≤ _ := ENNReal.sum_le_tsum _
```

## Landing order and acceptance checks

1. Land the coarse finite-torus estimate and the phase-matrix counting lemma upstream. The downstream four-vertex construction can proceed in parallel.
2. Land the upstream Fourier-support and truncation results. Update the cut library's dependency and connect its `BlockOracle` and good-set construction. Export and audit `certifiesHigh_lower`.
3. Land the upstream stopping model and distributional conversion, independently of the Fourier work. With both upstream pieces pinned, export the value and shore expected-cost theorems and their all-simple-graphs corollaries.
4. Audit a terminal amplitude with interfering histories, a cutoff with positive timeout probability, and a phase query with nonblank answer contents. In each repository run `lake build` and the relevant `lake env lean --trust=0` axiom audits. The final cut theorems should expose the graph and cost claims with every construction, probability estimate, and oracle simulation discharged. Quantum library audits · [Cut library audits](../.github/workflows/ci.yml)

The fixed-budget definitions, a full target type with a regular switch family, the cumulative stopping-law interface, and the displayed tail proof were checked against the cut library's pin. The graph, Fourier, and expected minimum-cut theorems are implementation targets. This plan targets the zero-error result with constant completeness. The small-leakage tradeoff for $k<m$, exponentially rare completeness, and conditioning on the narrow spectral interval are further parts of Theorem 142. For the $k$-dependent statement, publicly freeze the blocks incident to at least one group outside the selected set and simulate the original large answer register with a reversible $4k$-vertex cut computation so that $\log q=O(\log(2k))$.
