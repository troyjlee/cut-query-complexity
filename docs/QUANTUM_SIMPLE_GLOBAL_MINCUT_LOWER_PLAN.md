# Lean formalization plan for the cube-root quantum lower bound for simple global minimum cut

> **Numbering.** This plan cites an earlier draft of [QGMC] (see the README). In [QGMC], its
> Theorem 28 is Theorem 1, Lemma 26 is Theorem 16, Lemma 27 is Lemma 22, Theorem 62 is Theorem 2
> and Corollary 6 is Theorem 3.

> **Status.** Formalized in `CutQueryComplexity/Quantum/SimpleGlobalMinCut/Lower/`, with standard
> axioms only: `simpleGlobalMinCut_lower : Target`, with the forms for all simple graphs, for the
> upper bound's relation `Good`, and for `quantumComplexity`, in the **sequential** model; and the
> batched bound `simpleGlobalMinCut_batched_lower : BatchedSimpleTarget`: for universal `C > 0` and
> `N₀`, for every `N ≥ N₀`, every native algorithm that makes `T` queries in `R` batches of fixed
> positive widths and, on every connected simple graph on `N` vertices, finds the exact value or a
> minimum shore with error at most `1/3` has `N ≤ C R T² log(2N)`, with
> `simpleGood_batched_lower` for the relation `Good`. The cutoff `N₀` is needed (at `N = 2` no query
> is needed). An
> all-simple-graphs, adaptive-width or `quantumComplexity` form of the batched bound is **not**
> formalized. The manuscript is in preparation.

Prove that, for every sufficiently large $N$, a bounded-error quantum algorithm finding the exact cut value or an optimal shore of a **connected simple graph** needs $\Omega((N/\log(2N))^{1/3})$ full integer cut queries. The source is Corollary 6. Use its randomly oriented off-diagonal entries and three-layer graph. Two main lemmas are already proved in the Lean library. The new work connects them to a native cut algorithm and supplies the probabilistic diameter bound. Manuscript proof (manuscript, Corollary 6, label `cor:graph`, and the lemmas it uses)

The implementation belongs in `CutQueryComplexity/Quantum/SimpleGlobalMinCut/Lower/`. This plan was checked against the development version of `cut-query-complexity` after v0.1.1, Lean `v4.35.0-rc2`, `QuantumQueryComplexity` at `bd6b593`, and mathlib at `06535612`. The proof below targets the standard, fully adaptive sequential query model. Its intermediate bound is $N\le C T^2(T+\log(2N))\log(2N)$.

## Public theorem

Export `simpleGlobalMinCut_lower : Target` together with separate query-complexity lower bounds for the value and the shore. The following target elaborates on the pin. A single constant suffices for both output types. The subtype enforces connectedness while leaving every finite workspace, all input-independent gates and the full `simpleRead` oracle available. [Native cut model](../CutQueryComplexity/Quantum/Model.lean) · [Minimum-cut relation](../CutQueryComplexity/Problem/Basic.lean)

```lean
import CutQueryComplexity.Quantum.Model
import CutQueryComplexity.Problem.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

open CutQueryComplexity QuantumQueryComplexity

namespace CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower
noncomputable section
open scoped Classical

abbrev ConnectedInput (N : ℕ) :=
  {G : SimpleGraph (Fin N) // G.Connected}

def read (N : ℕ) (G : ConnectedInput N) (S : Finset (Fin N)) :=
  simpleRead G.val S

def valueGood (N : ℕ) (G : ConnectedInput N) (y : CutAnswer N 1) : Prop :=
  (y.val : ℝ) = mincutValue (CutQueryComplexity.SimpleGraph.toWeighted G.val)

def shoreGood (N : ℕ) (G : ConnectedInput N) (S : Finset (Fin N)) : Prop :=
  IsMinCut (CutQueryComplexity.SimpleGraph.toWeighted G.val) S

def cubicCost (C : ℝ) (N T : ℕ) : Prop :=
  (N : ℝ) ≤ C * (T : ℝ) ^ 3 * Real.log (2 * (N : ℝ))

def relBound (C : ℝ) (N : ℕ) {O : Type}
    (good : ConnectedInput N → O → Prop) : Prop :=
  ∀ (T : ℕ) (Work : Type) [Fintype Work] [DecidableEq Work]
    (A : CutQAlg N 1 O Work),
    SolvesWithErrorOn A T (read N) good (1 / 3 : ℝ) → cubicCost C N T

def Target : Prop :=
  ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ N ≥ N₀,
    relBound C N (valueGood N) ∧ relBound C N (shoreGood N)

end
end CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower
```

## Proof order and reusable library results

| Proposed module | Output needed by the next stage |
|---|---|
| `Basic` and `HardFamily` | Native targets, a connected simple graph at every order $N\ge 6$, its integer cut formula, and its two optimum values |
| `Oracle` | A simulation of $T$ native queries by $L=2T$ Fourier-phase steps, with the exact same legal-input readout law |
| `PairLaw` | The normalized one-pair Fourier law, its two first moments, and an overlap bound for a translated marginal |
| `TypicalHistories` | A set of mass at least $1-10^{-4}$ and the terminal squared-diameter bound for the actual `PhaseModel.reach` |
| `Endpoint` | The Boolean decision bound, both `Target` conjuncts, and the `WithTop ℕ` complexity corollaries |

`HardFamily` and `PairLaw` can start independently. Import `diagonal_phase_le` and `convex_hybrid` directly from the weighted lower-bound namespace. The former proves the hereditary off-diagonal-to-diagonal inequality for arbitrary `ZMod q`, with constant 88320. The latter proves the sequential hybrid for arbitrary unitaries and any starting amplitude supported on the good set, including an unnormalized amplitude. Both have already been audited. The weighted graph gadget and the weighted endpoint are independent of this plan. [Diagonal lemma](../CutQueryComplexity/Quantum/WeightedGlobalMinCut/Lower/PhaseDiameter.lean) · [Hybrid lemma](../CutQueryComplexity/Quantum/WeightedGlobalMinCut/Lower/ConvexHybrid.lean)

The working checkout also contains a newer weighted implementation beyond the pinned commit. Its generic Fourier oracle identity `regF_oracle`, purification transfer `torus_transfer`, character orthogonality lemma `sum_chi_pair` and history extraction `PhaseModel.reach_spec` apply to this construction. Use those declarations where available. The weighted `physRun_even` specializes the graph family; make its induction generic in the identity between the legal-input phase and the true answer table, then instantiate it here. This isolates the new proof obligation to the three-layer graph's phase formula. [Oracle identity](../CutQueryComplexity/Quantum/WeightedGlobalMinCut/Lower/PhaseOracle.lean) · [Purification transfer](../CutQueryComplexity/Quantum/WeightedGlobalMinCut/Lower/TorusFourier.lean) · [Weighted compiler induction](../CutQueryComplexity/Quantum/WeightedGlobalMinCut/Lower/NativeCompile.lean)

## 1. Build the hard graph at the requested vertex count

Set $n=N/6$ using natural division and $r=N\bmod6$. Use the internal vertex type $(\mathrm{Fin}\,3\times\mathrm{Fin}\,n)\mathbin{\oplus}\mathrm{Fin}(3n+r)$. Transport it once to $\mathrm{Fin}\,N$. For each $i<j$, an input symbol in $\mathrm{Fin}\,3$ specifies neither direction, $i\to j$, or $j\to i$. These choose the two entries $B_{ij},B_{ji}$. An $\mathrm{Option}(\mathrm{Fin}\,n)$ mark specifies the diagonal, which is one except at the chosen index.

Start with three $n$-cliques. A directed off-diagonal entry $B_{ij}=1$ removes $\{i,j\}$ inside each layer $a$ and adds $\{(a,i),(a+1,j)\}$, where layer indices are cyclic. A diagonal one adds the three cross-layer edges on its index. Join all layer vertices to the public clique of size $3n+r$. Prove simplicity from the mutually exclusive directions and connectedness from a universal clique vertex. The graph is accessible to the algorithm only via `simpleRead`.

Prove `hardGraph_cut` first over $\mathbb Z$. Given a shore $S$, let $x_{ai}$ be its layer membership bits. With $b(S)$ the known cut of the joined graph at the all-zero matrix, the formula is

$$
  \operatorname{cut}(S)=b(S)+
  2\sum_{a=0}^{2}\sum_{i,j} B_{ij}\,x_{ai}(x_{aj}-x_{a+1,j}).
$$

The difference of the two crossing indicators for an off-diagonal switch contributes $x_{a+1,j}-x_{aj}+2x_{ai}(x_{aj}-x_{a+1,j})$. The linear terms telescope around the layers. Treat $i=j$ separately using the three added edges. The public clique and its padding contribute only to $b(S)$.

Each layer vertex $(a,i)$ has degree $4n+r-1+2B_{ii}$, and each public vertex has degree $N-1$. Thus the two exact minima are $d_+=4n+r+1$ and $d_+-2$. A marked logical index lowers **three** physical degrees. For a proper shore choose the smaller side of size $s$. At minimum degree $\delta$, its cut is at least $s(\delta-s+1)=\delta+(s-1)(\delta-s)$. Here $s\le N/2\le\delta$ for $n\ge1$, and a singleton attains $\delta$. Export `hardInput_mincutValue` and the corresponding exact-value lemma for every `IsMinCut` shore. This finishes the graph reduction for all six residues of $N$. Corollary 6 gadget (manuscript, Corollary 6, label `cor:graph`, and the lemmas it uses) · [Apers et al., Appendix D](https://arxiv.org/pdf/2201.05674#page=61)

## 2. Compile a native query to the phase model

Use the actual answer size $q=1\cdot N\cdot N+1=N^2+1$. Its logarithm is at most $2\log(2N)$. The character proof uses $q\ge3$ and works for composite $q$. `ZMod.finEquiv` identifies the additive group of the native `Fin q` alphabet with $\mathbb Z/q\mathbb Z$. Apply `Encoding.add_simulates_native` in the lower-bound direction. A forward modular addition loads a clean scratch, a public swap implements the native blank/answer exchange, and an inverse addition restores the scratch. This costs two calls on arbitrary superpositions. [Checked simulation identity](../CutQueryComplexity/Quantum/Encoding.lean) · Native state recurrence (`QuantumQueryComplexity/Quantum/Algorithm.lean` in the pinned library)

The newer `regF_oracle` implements the same cost on the native basis itself, using a negative phase, a fixed middle gate and a positive phase. When using this implementation, follow `nativeLab` for their order. In either implementation the full graph cut can be compiled directly from `hardGraph_cut`. For an additive Fourier label $(S,\ell)$, define the exponent matrix over $\mathrm{ZMod}\,q$ by

$$
  D_{ij}(S,\ell)=2\ell\sum_{a=0}^2 x_{ai}(x_{aj}-x_{a+1,j}).
$$

Write $\chi=\mathrm{ZMod.stdAddChar}$. Use the positive Fourier transform on the answer scratch and embed an off-diagonal assignment $H$ as the **negative** character $\chi(-H\cdot\eta)$ on the inaccessible torus. Then $\psi(\eta-D_{\rm off})$ supplies the positive off-diagonal phase. Set `PhaseModel.shift` to the off-diagonal entries of $D$, `base` to $\chi(\ell b(S)+\sum_i D_{ii})$, and `mark i` to $\chi(-D_{ii})$. An inverse query uses $-\ell$, and the idle address has zero shift and unit phases. The three summands defining $D$ are three explicit outer products over $\mathrm{ZMod}\,q$. [Phase model fields and execution](../CutQueryComplexity/Quantum/WeightedGlobalMinCut/Lower/ConvexHybrid.lean)

The compiler's acceptance test is an equality of output probabilities for **every** native Boolean circuit, time $T$ and mark. Prove the intertwining identity on basis states, extend linearly with an arbitrary workspace, and induct on `QAlg.state`. Include `A.step 0`, both charged calls, the public swap conjugated into the Fourier basis, the lifted original gates acting on the native registers, and the final change of basis before readout. Embed the independent uniform three-symbol input register isometrically and prove that applying `A.readout` to the full native basis, after the inverse Fourier transform `regFᴴ` of the answer register, gives the average of the original legal graph probabilities. Extend the shifts to the whole torus before restricting the starting amplitude. This makes the later truncation valid. [Normalized product Fourier matrix and its columns](../CutQueryComplexity/StarContraction2022/Quantum/FourierProduct.lean)

For the existing `torus_transfer`, take its scalar coordinate type $\kappa$ to be an unordered pair together with one of its two orientations. The initial computational amplitude is $3^{-\binom n2/2}$ on the legal three-symbol encodings and zero elsewhere. The transform acts on all of $\kappa\to\mathrm{ZMod}\,q$. In particular, for every event $E$ on the native readout, the full phase-model probability after the final decoding must equal

$$
  3^{-\binom n2}\sum_{H:\{i<j\}\to\mathrm{Fin}\,3}
  \Pr[A^{\operatorname{simpleRead}(G(H,c))}\text{ reports }E\text{ after }T\text{ queries}]
$$

for $c=\mathrm{none}$ and for each $c=\mathrm{some}(i)$. This is the acceptance criterion for `Oracle`.

## 3. Bound the overlap of two shifted pair laws

A finite likelihood comparison gives a short implementation of the manuscript's typical-set step. For one unordered pair the two frequencies $a,b\in\mathbb Z/q\mathbb Z$ have counting-measure probability

$$
 p(a,b)=\frac{|1+\chi(-a)+\chi(-b)|^2}{3q^2}.
$$

Character orthogonality gives $\sum p=1$ and $\mathbb E_p\chi(a)=\mathbb E_p\chi(b)=1/3$. One way to formalize these identities is to expand the nine terms from the exponent vectors $(0,0),(1,0),(0,1)$. Exactly three differences are zero and exactly one realizes each positive coordinate unit vector for $q\ge3$. The legal purification has independent copies of this pair law. The two orientations within one pair share the same random symbol. Oriented law in the manuscript (manuscript, Corollary 6, label `cor:graph`, and the lemmas it uses) · Standard character and primitivity (`Mathlib/Analysis/SpecialFunctions/Complex/CircleAddChar.lean` in the pinned mathlib)

For a shift $u=(u_1,u_2)$ set $p_u(x)=p(x-u)$, $f=\sqrt p$, $g=\sqrt{p_u}$, and $A(u)=\sum_x f(x)g(x)$. The coordinate moment differences have magnitudes $|1-\chi(u_j)|/3$. Each is bounded above by $d=\sum_x|p(x)-p_u(x)|$. Cauchy–Schwarz on $|f-g|(f+g)$ gives $d^2\le8(1-A(u))$. Therefore

$$
 A(u)\le \exp\!\left(-\frac{|1-\chi(u_1)|^2+|1-\chi(u_2)|^2}{144}\right).
$$

For a principal set $S$, let $f_S$ be the product of the square-root masses on its unordered pairs, and let $E_S(u)=\sum_{i\ne j\in S}|1-\chi(u_{ij})|^2$. Finite products factor the affinity. On the event $f_S(x)\le f_S(x-u)$, its mass $f_S(x)^2$ is at most $f_S(x)f_S(x-u)$. Summing gives a failure bound $e^{-E_S(u)/144}$ for that comparison. This proof also covers zero-mass points. The appendix contains Lean-checked code for the overlap inequality, its product identity and the likelihood comparison.

## 4. Get the terminal diameter with one logarithm

Fix $L=2T$ phase calls and $\lambda=\log(2N)$. A difference between two length-$L$ histories is a sum of $2L$ signed cut exponents. On $m$ selected logical indices, each label has at most $q8^m$ different restrictions, since it uses three shore bits per index and one frequency. Public-clique bits affect only the common phase. An idle label coincides here with frequency zero. Use at most $n^m$ choices of the principal set.

For every nonempty $S$ and representable shift $u$ with $E_S(u)>b_m$, require $f_S(\xi)>f_S(\xi-u)$ at the restriction of the start $\xi$ to $S$. One explicit threshold is

$$
 b_m=144\left[m\log(2n)+2L(m\log8+\log q)+\log(10^4(n+1))\right].
$$

The preceding overlap bound and a union bound give a single good set of mass at least $1-10^{-4}$. For histories $h,h'$ ending at $\eta$, their two possible starts satisfy $\xi'=\xi-u$ for the displacement difference $u$. If both starts are good, the comparison for $u$ at $\xi$ and for $-u$ at $\xi'$ would give opposite strict inequalities whenever $E_S(u)>b_m$. Hence $E_S(u)\le b_m$ on every principal set. Count the *distinct local restrictions* here. Counting full shores at each $S$ loses the bound.

The trivial bound $4m(m-1)$ handles $m\le L+\lambda$. For larger $m$, the term $L\log q$ in $b_m$ is $O(m(L+\lambda))$. Thus the hereditary hypothesis of `diagonal_phase_le` holds with $J=C(L+\lambda)\ge1$, including the empty set. Concatenating the three outer products per signed label gives inner dimension at most $6L$. Apply the existing theorem to obtain

$$
 K\le C' L(L+\lambda)\lambda .
$$

Extract an actual history and its start from membership in `D.reach G L η` using `PhaseModel.reach_spec` or its short induction on $L$. For two reachable mark-phase vectors $z,z'$, use unit moduli to identify `qNormSq (z - z')` with the diagonal energy of their phase ratio. Conjugating that ratio preserves the energy. This produces exactly the terminal premise of `convex_hybrid`. The oriented construction is what permits the hereditary lemma to use both directions and yield a single logarithm. [Reachability lemma in the working checkout](../CutQueryComplexity/Quantum/WeightedGlobalMinCut/Lower/HardModel.lean) · Terminal diameter argument (manuscript, Corollary 6, label `cor:graph`, and the lemmas it uses)

## 5. Recover the native lower bound and its two outputs

Use the unnormalized restriction $\widetilde\psi_0=\mathbf1_G\psi_0$. Its squared norm is at most one, and the discarded vector has norm at most $1/100$. Call `convex_hybrid` with $L$ steps. Its upper bound for the **sum** of squared errors over logical marks is $L K$.

For a Boolean decision algorithm take the event “`A.readout` reports a mark”, on the full native basis after `regFᴴ`. On the full legal purification its probability is at least $2/3$ for every mark and at most $1/3$ on the null, by the compiler identity. All extended evolutions are unitary. Consequently the norm of each projected terminal state changes by at most $1/100$ under truncation. The terminal multipliers from the hybrid depend only on $\eta$, have modulus at most one and commute with the event. The distance for each individual mark is therefore at least $\sqrt{2/3}-\sqrt{1/3}-2/100>0$. Summing the squares yields $c n\le L K$. This readout argument uses the original native success hypothesis only on legal graphs. Measurement identity (`QuantumQueryComplexity/Quantum/Measurement.lean` in the pinned library)

Since $N\le12n$ for $N\ge12$, this gives $N\le C T^2(T+\lambda)\lambda$. If $T\le\lambda$ the right side is at most $2C\lambda^4$, which is less than $N$ eventually. The remaining case gives `cubicCost` by $T+\lambda\le2T$. Zero queries can also be excluded directly from the two distinct correct Boolean outcomes and identical initial states. [Existing logarithm-versus-power argument](../CutQueryComplexity/DeterministicAPMCExpansion/Pruning/Asymptotics.lean)

- **Exact value.** Map the native output to the Boolean test $y=d_+-2$ for free by changing its readout. Its success on each hard graph follows from `hardInput_mincutValue`.
- **Optimal shore.** A successful shore solver may put its success mass on several shores. Apply `QAlg.postQuery` with one selected address equal to the reported shore, decode the exact cut value, and use `QuantumQueryComplexity.postQuery_prob_eq_sum` to sum the mass of all correct shores. The cost is $T+1$. For $T\ge1$, $(T+1)^3\le8T^3$. For $T=0$, the decision bound at one query contradicts $N>C\log(2N)$ for sufficiently large $N$. Post-query readout law (`QuantumQueryComplexity/Quantum/PostQuery.lean` in the pinned library)
- **Complexity.** Choose the same universal $C>0$ and large-$N$ cutoff for the two relations. Apply `le_queryComplexity` to every member of `quantumCounts`, with natural threshold $\lfloor(N/(C\log(2N)))^{1/3}\rfloor$ embedded in `WithTop ℕ`. Also export the result on all simple graphs by restricting a solver to the connected subtype. A joint value-and-shore output gives the value by free projection. [Complexity API](../CutQueryComplexity/Model/Complexity.lean)

The manuscript also proves $RT^2=\Omega(N/\log(2N))$ for $R$ fixed batches. This is now `simpleGlobalMinCut_batched_lower` (see the formalization notes). The schedule-aware hybrid counts the $T$ primitive labels across the actual batch widths while telescoping over $R$ rounds, with the two native-to-additive rounds charged per batch. The sequential endpoint above does not depend on it.

## Acceptance checks

Import the endpoint in `CutQueryComplexity.lean`. Add typed examples and `#audit_cut_decl` entries for the signed cut identity, the legal native-readout equality, the terminal diameter, `simpleGlobalMinCut_lower` and the two complexity corollaries. Check that each exported lower bound discharges its graph, simulation, good-set and hybrid hypotheses. Run the normal repository gates from the Lean checkout. [Existing endpoint audit](../CutQueryComplexityChecks/Endpoints.lean) · [CI commands](../.github/workflows/ci.yml)

```sh
lake build
lake env lean --trust=0 CutQueryComplexityChecks.lean
lake env lean --trust=0 CutQueryComplexityChecks/Endpoints.lean
python3 scripts/check-axiom-audit.py
```

During planning, Lean elaborated the public target and the cited quantum interfaces, and checked the two local crossing identities, padding arithmetic, final cubic inequality and the finite overlap lemmas. The imported diagonal and hybrid theorems report only `propext`, `Classical.choice` and `Quot.sound`. An independent finite check covered all directed symbols and mark choices for $n=1,2,3$ and all six padding sizes, totaling 714 gadget inputs and 4,179,228 proper shore configurations modulo permutations of the public clique. At planning time the native simulation for this family, the pair-character moments, the simultaneous good set and the final theorem were still to be implemented; the notes below record how they were proved.

<details>
<summary>Lean-checked finite overlap lemmas for PairLaw</summary>

The block is standalone on the indicated pin. In the library, place the lemmas in the project's namespace and use the minimal imports chosen for `PairLaw`.

```lean
import Mathlib

open scoped BigOperators
namespace SimplePlanProbe
variable {α : Type} [Fintype α]

theorem moment_le (p r : α → ℝ) (z : α → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    ‖(∑ i, (p i : ℂ) * z i) - ∑ i, (r i : ℂ) * z i‖ ≤ ∑ i, |p i - r i| := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem tv_sq_le (f g : α → ℝ) (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ i, 0 ≤ g i)
    (hf : ∑ i, (f i)^2 = 1) (hg : ∑ i, (g i)^2 = 1) :
    (∑ i, |(f i)^2 - (g i)^2|)^2 ≤ 8 * (1 - ∑ i, f i * g i) := by
  have hv (i : α) : |(f i)^2 - (g i)^2| = |f i - g i| * (f i + g i) := by
    rw [show (f i)^2 - (g i)^2 = (f i - g i) * (f i + g i) by ring,
      abs_mul, abs_of_nonneg (add_nonneg (hf0 i) (hg0 i))]
  simp_rw [hv]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |f i - g i|) (fun i => f i + g i)
  have hm : (∑ i, |f i - g i| ^ 2) = 2 * (1 - ∑ i, f i * g i) := by
    simp_rw [sq_abs, show ∀ i, (f i - g i) ^ 2 = (f i)^2 + (g i)^2 - 2*(f i*g i) by intro i; ring]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hf, hg]
    ring
  have hp : (∑ i, (f i + g i) ^ 2) ≤ 4 := by
    calc
      _ ≤ ∑ i, (2*(f i)^2 + 2*(g i)^2) := by
        apply Finset.sum_le_sum
        intro i _
        nlinarith [sq_nonneg (f i - g i)]
      _ = 4 := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hf, hg]; norm_num
  calc
    _ ≤ _ := hCS
    _ ≤ (∑ i, |f i - g i|^2) * 4 := mul_le_mul_of_nonneg_left hp (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by rw [hm]; ring

theorem pair_affinity (a e₁ e₂ d : ℝ)
    (h₁ : 0 ≤ e₁) (h₂ : 0 ≤ e₂) (_hd : 0 ≤ d)
    (h₁' : e₁ ≤ 3*d) (h₂' : e₂ ≤ 3*d) (htv : d^2 ≤ 8*(1-a)) :
    a ≤ Real.exp (-(e₁^2+e₂^2)/144) := by
  have hs₁ : e₁^2 ≤ (3*d)^2 := by gcongr
  have hs₂ : e₂^2 ≤ (3*d)^2 := by gcongr
  have hlin : a ≤ 1 - (e₁^2+e₂^2)/144 := by nlinarith
  exact hlin.trans (by linarith [Real.add_one_le_exp (-(e₁^2+e₂^2)/144)])

theorem pair_affinity_of_moments (f g : α → ℝ) (z : Bool → α → ℂ) (u : Bool → ℂ)
    (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ i, 0 ≤ g i)
    (hf : ∑ i, (f i)^2 = 1) (hg : ∑ i, (g i)^2 = 1)
    (hz : ∀ b i, ‖z b i‖ = 1)
    (hm : ∀ b, (∑ i, (((f i)^2 : ℝ) : ℂ) * z b i) -
          (∑ i, (((g i)^2 : ℝ) : ℂ) * z b i) = (1-u b)/3) :
    (∑ i, f i * g i) ≤ Real.exp (-(‖1-u false‖^2+‖1-u true‖^2)/144) := by
  let d := ∑ i, |(f i)^2-(g i)^2|
  have h (b : Bool) : ‖1-u b‖ ≤ 3*d := by
    have h' := moment_le (fun i => (f i)^2) (fun i => (g i)^2) (z b) (hz b)
    rw [hm b, norm_div] at h'
    norm_num at h'
    dsimp [d]
    linarith
  exact pair_affinity _ _ _ d (norm_nonneg _) (norm_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (h false) (h true) (tv_sq_le f g hf0 hg0 hf hg)

theorem ambiguous_mass_le (f g : α → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    (∑ i, if f i ≤ g i then (f i)^2 else 0) ≤ ∑ i, f i * g i := by
  apply Finset.sum_le_sum
  intro i _
  split_ifs with h
  · simpa [pow_two] using mul_le_mul_of_nonneg_left h (hf i)
  · exact mul_nonneg (hf i) (hg i)

theorem product_affinity {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β]
    (f g : ι → β → ℝ) :
    (∑ x : ι → β, (∏ i, f i (x i)) * (∏ i, g i (x i))) =
      ∏ i, ∑ v, f i v * g i v := by
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i v => f i v * g i v)).symm

end SimplePlanProbe
```

</details>

## Formalization notes

- `Lower/Basic.lean`: the plan's public statements, verbatim.
- `Lower/HardFamily.lean`: the vertex type is the plan's `(Fin 3 × Fin n) ⊕ Fin (3n + r)`, transported
  to `Fin N` by `vEquiv`. `cutForm_eq` proves the signed identity over `ℤ` for any Boolean matrix
  with `B_ij B_ji = 0` off the diagonal, and `hardGraph_cut` instantiates it. The degrees are
  `4n + r - 1 + 2 B_ii` on the layers (`cut_singleton_layer`) and `N - 1` on the public clique.
  `cut_ge_of_degree` is the plan's bound `s (δ - s + 1) ≥ δ`.
- `Lower/Oracle.lean`: `physRun_even_of` proves the compiler for any `PhaseModel`, with the graph
  family replaced by the hypothesis that each label's phase on the input is the phase of a value
  table. `phase_decision_lower` packages the truncation, the hybrid and the final measurement
  (`A.readout` on the full native basis, after `regFᴴ`) under that hypothesis. It follows
  `regF_oracle`, the plan's second option, so no scratch register is added. The weighted
  `physRun_even` and `linear_core` are now instances of these two theorems.
- `Lower/PairLaw.lean`: the plan's finite overlap lemmas, the closed form `pairF_sq`, the two first
  moments (through Plancherel, `torusF_inner`, and a unit translation), `pair_affinity_le`, and the
  product form `torusF_inputAmp`.
- `Lower/SimpleModel.lean`: `simpleModel` on the torus with one coordinate per oriented pair;
  `inPhase_simple` reads `hardGraph_cut` in `ℤ/q`, for `q = N² + 1`.
- `Lower/TypicalHistories.lean`: `mass_cmp` is the likelihood comparison. The good set quantifies
  over each index set `S` and the **local** restrictions of `2L` labels to `S` (a Fourier index and
  three bits per index). The threshold replaces the plan's `log(10⁴(n+1))` by `log 20000`, because
  the sum over `S` of `(2n)^{-|S|}` is at most `e^{1/2} ≤ 2`. `enS_le_thr` is the two-sided
  contradiction, and `hereditary_of_thr` gives `J = 2592 (L + log 2N)`.
- `Lower/BatchEndpoint.lean`: `batch_decision_core` applies `batch_phase_decision_lower`, from the
  weighted development, to the model, good set and `typical_diameter` of the sequential proof with
  `L = 2T`, giving `N ≤ D R T (2T + λ) λ`. `batch_decision_bound` uses `R ≤ T` (positive widths) to
  get `N ≤ D' R T² λ` for all large `N`. The shore costs one more batch of one query (`BatchAlg.postShore_prob`), which
  `batchedCost_of_succ` absorbs, including the schedule with no batch.
- `Lower/Endpoint.lean`: `decision_core` (`N ≤ D T² (2T + λ) λ`), `decision_cubic`, the free readout
  change for the value, and `QAlg.postQuery` for the shore at cost `T + 1`, which also excludes
  `T = 0`.
