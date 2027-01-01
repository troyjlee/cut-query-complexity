# Quadratic lower bounds for deterministic Max-Cut

For every fixed approximation ratio above one half, deterministic algorithms
need Ω(n²) queries to return a cut. The result holds even when a query can
be any real linear functional of the edge weights. The precise input domains
matter for this statement.

| Query model | Inputs on which the tree must be correct | Where the lower bound holds | Theorem in `CutQueryComplexity.MaxCutLowerBound` |
| --- | --- | --- | --- |
| Real linear | All nonnegative real weights | Unit complete graph | [`linear_maxCut_quadratic`](../CutQueryComplexity/MaxCutLowerBound/LinearQueries.lean) |
| Real linear | Promised real weights | Some promised input | [`linear_maxCut_promised_quadratic`](../CutQueryComplexity/MaxCutLowerBound/LinearPromise.lean) |
| Cut | Promised rational weights | Some promised input | [`deterministic_maxCut_quadratic`](../CutQueryComplexity/MaxCutLowerBound/Quadratic.lean) |

The two promised-input theorems also have forms with explicit constants,
[`linear_maxCut_promised_explicit`](../CutQueryComplexity/MaxCutLowerBound/LinearPromise.lean) and
[`deterministic_maxCut_quadratic_explicit`](../CutQueryComplexity/MaxCutLowerBound/Quadratic.lean):
for every `θ` with `max ρ (1/(2c)) < θ < 1`, the bound `κ n²` holds with
`κ = (1 − θ)³ / 4800` for every `n > max (2/κ) (2cθ/(2cθ − 1))`. In Lean these are
`quadraticKappa θ` and `quadraticThreshold c θ`.

The same bound holds for the easier task of estimating the value: the tree outputs a
number `ν` with `c · MaxCut(w) ≤ ν ≤ MaxCut(w)`.

| Query model | Inputs on which the tree must be correct | Where the lower bound holds | Theorem in `CutQueryComplexity.MaxCutLowerBound` |
| --- | --- | --- | --- |
| Real linear | All nonnegative real weights | Unit complete graph | [`linear_maxCutValue_quadratic`](../CutQueryComplexity/MaxCutLowerBound/Value.lean), [`linear_maxCutValue_explicit`](../CutQueryComplexity/MaxCutLowerBound/Value.lean) |
| Cut | All nonnegative real weights | Unit complete graph | [`cut_maxCutValue_quadratic`](../CutQueryComplexity/MaxCutLowerBound/Value.lean), [`cut_maxCutValue_explicit`](../CutQueryComplexity/MaxCutLowerBound/Value.lean) |

The explicit forms give at least `m (1 − n²/(4cm))³ / 75` queries for `1/2 < c` and
`n > 2c/(2c − 1)`, where `m = n(n − 1)/2`. Under the promise below the value task is trivial
when `c ≤ ρ` (output `ρ` times the total weight), so it has no promised form.

The promise requires every pair weight to lie strictly between 0 and 2,
every weighted degree to be n − 1, and some cut to carry at least a fixed
fraction 0 < ρ < 1 of the total weight. The bounds use the actual cost of
the adaptive tree. The cut-query theorem also has a version in terms of
`deterministicComplexity` and the specialization `maxCut_51_99_quadratic`.
The earlier [logarithmic-loss bounds](../CutQueryComplexity/MaxCutLowerBound/Endpoint.lean)
remain available under their original names.

## Rigidity and certificates

The [rigidity modules](../CutQueryComplexity/Rigidity) depend only on Mathlib.
Import `CutQueryComplexity.Rigidity.Main` for the matrix estimates or
`CutQueryComplexity.Rigidity.Certificate` for the certificate results.
The following names are relative to `CutQueryComplexity.Rigidity`.

Let E be any family of m distinct unordered pairs of vertices, represented
by an embedding `E ↪ Pair n`. Rows range over all sign assignments z. Write
S(z,ij) = zᵢzⱼ and C = (1 − S)/2.

* [`product_rigidity`](../CutQueryComplexity/Rigidity/Restriction.lean)
  bounds the average entrywise absolute error d of any approximation A to S.
  For m > 0 and r the real rank of A after subtracting arbitrary column
  constants, it gives both r ≥ m max(1 − d, 0)³/600 and d ≥ (1 − r/m)/12.
* [`rank_of_average_budget`](../CutQueryComplexity/Rigidity/Main.lean)
  proves rank(X) ≥ m(1 − B/m)³/75 whenever X ≥ C entrywise and the average
  row sum is at most B < m. The proof takes A = 1 − 2X and subtracts the
  all-ones matrix in the rank term.
* [`certificate_size_iff`](../CutQueryComplexity/Rigidity/Certificate.lean)
  proves the exact certificate characterization on the unit complete graph.
  At most q linear queries certify OPT ≤ B precisely when some X ≥ C has
  rank at most q and **every** row sum at most B. The forward direction uses
  finite-dimensional separation. A row basis gives the converse. Compare
  the [minimum-cut certificate characterization of Auza and Lee](https://arxiv.org/abs/2109.02115).
* [`linear_certificate_rank`](../CutQueryComplexity/Rigidity/Certificate.lean)
  gives the same cubic lower bound for the rank of the query matrix.
  Appending the returned cut to the unit transcript costs at most one more
  query and gives an upper certificate.

## How the finite proof works

The formalization replaces the continuous torus in the research draft with
a product of finite cycles. The grid has 200,000 sites per coordinate.
All estimates are symbolic and uniform in the number of coordinates.
The obstacle argument draws on work by
[Ouyang, Spector and Stockdale](https://arxiv.org/abs/2608.18068) and
[Chen, Chewi, Lu and Zhang](https://arxiv.org/abs/2609.32851).

1. [Lift](../CutQueryComplexity/Rigidity/Wave.lean) a function of the signs
   to the grid by independently biasing each sign with a cosine of amplitude
   99/100. Apply the inverse of a positively shifted discrete Laplacian and
   take one mixed forward difference per pair. On the product columns this
   [transform](../CutQueryComplexity/Rigidity/Signal.lean) is diagonal.
   The key [coordinate estimate](../CutQueryComplexity/Rigidity/Diagonal.lean)
   bounds the transformed error with the same constant as the mean
   diagonal signal. This equality keeps the bound useful as d approaches 1.
2. A [finite obstacle problem](../CutQueryComplexity/Rigidity/Obstacle.lean)
   supplies a bounded residual. A [single exceptional set](../CutQueryComplexity/Rigidity/Exceptional.lean)
   per error column controls the four sites needed by every mixed difference.
   The slow variation of the cosine bounds the cost of covering these
   translates independently of the number of pairs.
3. [Trace and squared energy](../CutQueryComplexity/Rigidity/Packing.lean)
   of the retained columns give the cubic rank bound. For the second bound,
   [project away the discarded directions](../CutQueryComplexity/Rigidity/ProjectedEnergy.lean)
   inside the kernel of the centered approximation. The [second moment](../CutQueryComplexity/Rigidity/SecondMoment.lean)
   of each diagonal entry is at least 593/10000, enough for the factor 1/12.
4. For the promise, [separate a row of S from the query span](../CutQueryComplexity/Rigidity/Witness.lean)
   after adding the singleton cuts and the output cut. Subtract the resulting
   bounded kernel vector from the unit weights. This preserves the answers,
   the degrees and the output value. For cut queries, [rational projection](../CutQueryComplexity/MaxCutLowerBound/RationalKernel.lean)
   preserves the equalities while making the weights rational.

## The ambient L¹ corollary

[`rademacher_L1`](../CutQueryComplexity/Rigidity/Ambient.lean) applies to
a uniform joint sign vector on any probability space. For m distinct pairs,
the sum of the L¹ errors of approximants in a common r-dimensional subspace
is at least (m − r)/12. Averaging over the fibres of the sign vector is
linear and contracts the error. Its image has dimension at most r, so the
finite matrix estimate applies. This is the case of distinct pair products
in [Malykhin’s question on widths and rigidity](https://arxiv.org/abs/2205.03453).

## The rows as a rigid set

[`rows_rigid`](../CutQueryComplexity/Rigidity/RigidSet.lean) reads the same
estimate by rows. For m distinct pairs and any subspace U of ℝ^m, choosing a
point of U for each of the 2^n rows gives a matrix of rank at most dim U, so
the ℓ¹ distances from the rows to U sum to at least 2^n (m − dim U)/12
(`rowError_sum`). Hence some row is at distance at least (m − dim U)/12 from
U (`exists_far_row`), and at least m/24 when dim U ≤ m/2. With all pairs,
m = n(n−1)/2 and the rows, indexed by the 2^n sign assignments, form a set of
at most 2^n distinct vectors (z and −z give the same row), a number
subexponential in m. The sum in `rowError_sum` is over assignments.
This is an explicit ℓ¹-rigid set of sign vectors of subexponential size, in
the sense of Statement 4.1 and Question 6.4 of Malykhin’s paper; the
polynomial-size case of that question is not addressed.

## Checking the proofs

From the repository root run

```sh
lake build CutQueryComplexity.MaxCutLowerBound.LinearPromise
lake build
lake env lean --trust=0 CutQueryComplexityChecks/Endpoints.lean
```

The endpoint checks include literal theorem statements and audit every
declaration in the new modules. The public imports are also exercised in
[the downstream client](../tests/downstream/Downstream.lean).
