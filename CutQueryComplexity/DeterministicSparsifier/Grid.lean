import CutQueryComplexity.DeterministicSparsifier.Params
import CutQueryComplexity.DeterministicSparsifier.Blocks
import CutQueryComplexity.DeterministicSparsifier.Cover
import CutQueryComplexity.DeterministicSparsifier.Attachments
import CutQueryComplexity.DeterministicSparsifier.Assembly
import CutQueryComplexity.DeterministicSparsifier.Recursion

/-! # The induction over exponents (det-sparsifier.tex, §4.5, Proposition 14)

`prop14` is Proposition 14 (`prop:grid`): there is an absolute constant `C ≥ 0` such that
`𝒯(t, exp(C f(t)))` (Definition 6, `TStatement`) holds for every grid point `t = t_k = ½ (2/3)^k`,
with `f(t) = t^{-2} ln(2/t)`. `Final.sparsifier_of_grid` turns it into Theorem 1.

**The program for one exponent** (`gridProg t R n`, graphs on `Fin n`). If the test `eq:absorb`
(`Params.Absorb`) fails, the graph is learned exactly (`Blocks.learnProg`). Otherwise
(`routeProg`):
* the attachment construction of Lemma 10 (`Attach.attach`) with the parameters of the proof
  (`attParams`: `h = depth t`, `s₁ = ⌊n^{3t/4}⌋`, `s_i = ⌊n^{t/2}⌋` for `i ≥ 2`,
  `r = 2^{⌈log₂ n^t⌉}`, the public lists of Lemma 9); its output gives the routing data `D`;
* the degrees `d_v^{ij}` (`Routing.degreesQuery D`, Lemma 11);
* the middle graphs (`pairStage`): `diagProg` for `1 ≤ i ≤ h` and `offProg` for `1 ≤ i < j ≤ h`.
  "Graphs involving the last type" (`j = h`): exact learning on the pool pairs (`Rec.exactProg`;
  for `i < h` only the pairs across the two copies), `B_ih = 1`. "Pairs of point-mass types"
  (`j < h`): the program `R m β` of the previous exponent `t' = 3t/2` with target
  `B_ij = max{2, M_i M_j / n^{1+t}}`, run on the pool `C_j` padded to `M_j` vertices when `i = j`
  (`Rec.embedProg`), and on bipartite pieces when `i < j` (`Rec.bipartiteProg`: groups of `M_j`
  vertices of the left copy of `C_i` against the right copy of `C_j`, padded to `2 M_j` vertices,
  outputs summed). Every cut of `Q_ij` is simulated by Lemma 11 (`midDiagQuery`, `midOffQuery`),
  with six queries when both types use point masses;
* the output `J = K + 3 Σ_{i ≤ j} (F_ij + Q̂_ij)` of Lemma 12 (`Routing.assemble` on the learned
  degrees; it equals `routedJ` by `assemble_learned`).
The program depends only on `t`, `n` and the family `R`. At the step `k + 1` the family is
`Rec.tProg hT` for the induction hypothesis `hT : 𝒯(t_k, K_{t_k})`, a choice from a statement that
does not mention the graph. The routing data, the pools and the degrees are computed from the
answers.

**The analysis**, one lemma per stage, on the honest oracle `G.cut`, with `q = n^{1+t}`:
* `attach_stage`: valid routing data with the loads `ℓ_i` (`loadPar`), `|C_i| ≤ M_i`, and at most
  `21 (h + 3) q` queries (Lemma 10 with `Ccov = 4`, and `row_cost_le`);
* `degrees_stage`: the degrees, with at most `3 h² q` queries;
* `diag_recursive` (at most `6 K' q` queries), `off_recursive` (`288 K' q`), `diag_last` and
  `off_last` (`18 q`, by `last_type_cost_natLog_le`): `Q_ij ⪯ Q̂_ij ⪯ B_ij Q_ij`;
* `pairStage_spec`: all middle graphs, with at most `(h + 1)² (18 + 288 K') q` queries;
* `route_spec`: `G ⪯ J ⪯ a(t) n^{1−t} G` (Lemma 12 and `factor_le`) with at most
  `(84 + 288 K') (h + 1)² q` queries;
* `gridProg_spec`, the hypothesis of Lemma 7: factor `a(t) n^{1−t}` and at most `b(t) q`
  queries, `b(t) = 288 (h + 1)² (1 + N_t + K')` (`bFac`), the exact branch (`n < N_t`) included;
* `step`: Lemma 7 (`Blocks.blocks`) gives `𝒯(t, Cblk · a(t) · b(t))`, and `step_const_le`:
  `Cblk · a(t) · b(t) ≤ exp(C₁/t) (1 + N_t + K')`;
* `prop14_explicit`: induction on `k` with `K_base` (at `t_0 = 1/2`, `h = 1`, no recursive call,
  `K' = 0`) and `K_step` (`f(3t/2) ≤ (4/9) f(t)`); `prop14` packages it.

**Constants.** `C = Cprog = 288` in `b(t)`, `Cblk = 400` (Lemma 7),
`C₁ = Crec = 1000 · 400 · 288 + 14 = 115 200 014`, and the constant of Proposition 14 is
`gridC C₁ = 3 (C₁ + 10⁴) = 345 630 042`.

**Differences from the paper's text** (no statement used later changes):
* The exact branch uses `Blocks.learnProg`, exact reconstruction followed by the compression of
  Proposition 4 (factor `49/25`), instead of the learned graph itself; only the factor
  `a(t) n^{1−t} ≥ 2` is needed there.
* The hypothesis on the recursive programs (`RecHyp`) is required only when `h ≥ 2`; it includes
  `t ≤ 1/3`, which holds at every grid point after the first (as the paper notes).
* The paper's bounds `C (h + 1)² q` for the row and degree queries and `C K_{t'} q` per recursive
  pair are explicit: `21 (h + 3) q + 3 h² q`, and `6 K' q` (diagonal) or `288 K' q` (bipartite).
* `prop14` states `𝒯(t, exp(C f(t)))` directly; Definition 6 is monotone in the constant
  (`tStatement_mono`), so this is the paper's `𝒯(t, K_t)` with `K_t ≤ exp(C f(t))`.
-/

set_option autoImplicit false

namespace CutQueryComplexity.DeterministicSparsifier.Grid

open Finset Search Params Routing

noncomputable section

/-! ## The program -/

/-- A family of programs, one for every vertex count `m` and target `β`: the programs supplied by
the statement `𝒯(3t/2, K')` of the previous exponent (`Rec.tProg`). -/
abbrev Family : Type := (m : ℕ) → ℝ → Comp (Finset (Fin m)) ℝ (WeightedGraph (Fin m))

/-- The parameters of the attachment construction (Lemma 10) in the proof of Proposition 14:
depth `h = depth t`, `s₁ = ⌊n^{3t/4}⌋`, `s₂ = ⋯ = s_h = ⌊n^{t/2}⌋`, `r = 2^{⌈log₂ n^t⌉}`, and the
public covering lists of Lemma 9. -/
def attParams (t : ℝ) (n : ℕ) : Attach.Params (Fin n) where
  h := depth t
  s := sPar t n
  r := rPar t n
  lists := Cover.coverLists n

/-- The program for the middle graph `Q_ii`: for a point-mass type `i < h`, the recursive call
on the pool `C_i` padded to `M_i` vertices with target `B_ii` (combinator 1 of `Rec`); for the
last type `i = h`, exact learning on the pairs of `C_h × C_h` (combinator 3). Cuts of `Q_ii` are
simulated by `midDiagQuery` with the learned degrees `deg i i`. -/
def diagProg (t : ℝ) (R : Family) {n : ℕ} (D : RouteData (Fin n)) (deg : ℕ → ℕ → Fin n → ℝ)
    (i : ℕ) : Comp (Finset (Fin n)) ℝ (WeightedGraph (Fin n)) :=
  if i < depth t then
    Rec.embedProg (D.pool i) (MPar t n i) (R (MPar t n i) (BPar t n i i))
      (midDiagQuery D (deg i i) i)
  else Rec.exactProg (D.pool i ×ˢ D.pool i) (midDiagQuery D (deg i i) i)

/-- The program for the middle graph `Q_ij`, `i < j`, on the copies `V ⊕ V`: for two point-mass
types `j < h`, bipartite pieces with groups of `M_j` vertices of the left copy of `C_i` and the
whole right copy of `C_j`, each piece handled by the recursive call on `2 M_j` vertices with target
`B_ij` (combinator 2 of `Rec`); for the last type `j = h`, exact learning on the pairs across the
two copies (combinator 3). Cuts of `Q_ij` are simulated by `midOffQuery` with the learned degrees
`deg i j`. -/
def offProg (t : ℝ) (R : Family) {n : ℕ} (D : RouteData (Fin n)) (deg : ℕ → ℕ → Fin n → ℝ)
    (i j : ℕ) : Comp (Finset (Fin n)) ℝ (WeightedGraph (Fin n ⊕ Fin n)) :=
  if j < depth t then
    Rec.bipartiteProg ((D.pool i).map (Function.Embedding.inl : Fin n ↪ Fin n ⊕ Fin n))
      ((D.pool j).map (Function.Embedding.inr : Fin n ↪ Fin n ⊕ Fin n)) (MPar t n j)
      (R (2 * MPar t n j) (BPar t n i j)) (midOffQuery D (deg i j) i j)
  else
    Rec.exactProg ((D.pool i).map (Function.Embedding.inl : Fin n ↪ Fin n ⊕ Fin n) ×ˢ
      (D.pool j).map (Function.Embedding.inr : Fin n ↪ Fin n ⊕ Fin n))
      (midOffQuery D (deg i j) i j)

/-- The pairs `1 ≤ i < j ≤ h`. -/
def offPairs (h : ℕ) : Finset (ℕ × ℕ) := (pairs h).filter fun p => p.1 < p.2

/-- All middle graphs: the programs `diagProg` for `1 ≤ i ≤ h` and `offProg` for `1 ≤ i < j ≤ h`,
run in sequence; the results are recorded as the families `Q̂_ii` and `Q̂_ij` (the empty graph
outside the listed indices). -/
def pairStage (t : ℝ) (R : Family) {n : ℕ} (D : RouteData (Fin n))
    (deg : ℕ → ℕ → Fin n → ℝ) :
    Comp (Finset (Fin n)) ℝ
      ((ℕ → WeightedGraph (Fin n)) × (ℕ → ℕ → WeightedGraph (Fin n ⊕ Fin n))) :=
  (Comp.tabulate (diagProg t R D deg) (Icc 1 (depth t)).toList).bind fun tabD =>
    (Comp.tabulate (fun p : ℕ × ℕ => offProg t R D deg p.1 p.2)
      (offPairs (depth t)).toList).map
      fun tabO => (fun i => (tabD i).getD 0, fun i j => (tabO (i, j)).getD 0)

/-- The routed program of Proposition 14 on `n` vertices (when `eq:absorb` holds): the attachment
construction (Lemma 10), the degrees `d_v^{ij}` (Lemma 11), the middle graphs (`pairStage`), and
the graph `J = K + 3 Σ_{i ≤ j} (F_ij + Q̂_ij)` of Lemma 12 built from the learned data. -/
def routeProg (t : ℝ) (R : Family) (n : ℕ) : Comp (Finset (Fin n)) ℝ (WeightedGraph (Fin n)) :=
  (Attach.attach (attParams t n)).bind fun o =>
    (degreesQuery o.toRouteData).bind fun deg =>
      (pairStage t R o.toRouteData deg).map fun Q =>
        assemble o.toRouteData.K o.toRouteData.h (fun i j => outerOf o.toRouteData (deg i j))
          (midOnV Q.1 Q.2)

open Classical in
/-- The program of Proposition 14 for `n` vertices: the routed program when the test
`eq:absorb` holds, and otherwise exact learning ("otherwise learn the graph exactly";
`Blocks.learnProg`, the library's reconstruction followed by the compression of Proposition 4).
The test depends only on `t` and `n`. -/
def gridProg (t : ℝ) (R : Family) (n : ℕ) : Comp (Finset (Fin n)) ℝ (WeightedGraph (Fin n)) :=
  if Absorb t n then routeProg t R n else Blocks.learnProg n

/-! ## The attachment and degree stages -/

section Stages

variable {t : ℝ} {n : ℕ}

/-- The hypotheses of Lemma 10 for the parameters of Proposition 14 under `eq:absorb`: the
public lists of Lemma 9 (constant `Ccov = 4`), `h ≥ 1`, `s_i ≥ 2` (`two_le_sPar`), and `r` a power
of two. -/
theorem attParams_hyp (ht0 : 0 < t) (ht : t ≤ 1 / 2) (hn : 1 ≤ n) (hab : Absorb t n) :
    Attach.Hyp (attParams t n) 4 where
  prov := by
    rw [Fintype.card_fin]
    exact Cover.coverProvider_coverLists n
  one_le_h := one_le_depth t
  two_le_s := fun i _ _ => two_le_sPar ht0 ht hn hab i
  r_pow := ⟨rExp t n, rfl⟩

/-- The loads of Lemma 10 for these parameters are the loads `ℓ_i` of `Params.loadPar`. -/
theorem ell_attParams :
    Attach.ell (attParams t n).h (attParams t n).s (attParams t n).r n = loadPar t n := rfl

/-- **The attachment stage** (Lemma 10 with the parameters of Proposition 14, under
`eq:absorb`). On the honest oracle the routing data are valid with the loads `ℓ_i = loadPar t n i`,
have depth `h` and denominator `r = rPar t n`, the pools satisfy `|C_i| ≤ M_i` (`eq:pools` and
`pool_le_MPar`), and the construction makes at most `21 (h + 3) n^{1+t}` queries
(`(3 Ccov + 9) n (L Σ s_i + r + L)` with `Ccov = 4`, and `row_cost_le`). -/
theorem attach_stage (ht0 : 0 < t) (ht : t ≤ 1 / 2) (hn : 1 ≤ n) (hab : Absorb t n)
    (G : WeightedGraph (Fin n)) :
    ((Attach.attach (attParams t n)).eval G.cut).toRouteData.Valid G (loadPar t n) ∧
      ((Attach.attach (attParams t n)).eval G.cut).toRouteData.h = depth t ∧
      ((Attach.attach (attParams t n)).eval G.cut).toRouteData.r = rPar t n ∧
      (∀ i, 1 ≤ i → i ≤ depth t →
        (((Attach.attach (attParams t n)).eval G.cut).toRouteData.pool i).card ≤ MPar t n i) ∧
      ((Attach.attach (attParams t n)).cost G.cut : ℝ) ≤
        21 * ((depth t : ℝ) + 3) * (n : ℝ) ^ (1 + t) := by
  obtain ⟨hD, hB, hc⟩ := Attach.attach_spec G (attParams t n) (attParams_hyp ht0 ht hn hab)
  rw [Fintype.card_fin] at hD hc
  refine ⟨hD, hB.h_eq, hB.r_eq, fun i hi1 hih => ?_, ?_⟩
  · have h1 := hB.pool_card i hi1 hih
    rw [Fintype.card_fin] at h1
    have h2 : ((((Attach.attach (attParams t n)).eval G.cut).pool i).card : ℝ) ≤ MPar t n i :=
      h1.trans (pool_le_MPar hn i)
    exact_mod_cast h2
  · have hc' : ((Attach.attach (attParams t n)).cost G.cut : ℝ) ≤
        ((((3 * 4 + 9) * n * (logLen n * ∑ i ∈ Icc 1 (depth t), sPar t n i + rPar t n +
          logLen n)) : ℕ) : ℝ) := by
      exact_mod_cast hc
    have hrow := row_cost_le ht0 ht hn hab (Icc 1 (depth t)) (fun i => i) (by simp)
    push_cast at hc'
    calc ((Attach.attach (attParams t n)).cost G.cut : ℝ)
        ≤ 21 * ((n : ℝ) * ((logLen n : ℝ) * ∑ i ∈ Icc 1 (depth t), (sPar t n i : ℝ) +
            rPar t n + logLen n)) := by linarith
      _ ≤ 21 * (((depth t : ℝ) + 3) * (n : ℝ) ^ (1 + t)) := by gcongr
      _ = 21 * ((depth t : ℝ) + 3) * (n : ℝ) ^ (1 + t) := by ring

/-- **The degree stage** (Lemma 11, the degrees `d_v^{ij}` as row sums into the type sets): on
the honest oracle `degreesQuery` returns every `d_v^{ij}`, `1 ≤ i, j ≤ h`, with at most
`3 n h² ≤ 3 h² n^{1+t}` queries. -/
theorem degrees_stage (ht0 : 0 ≤ t) (hn : 1 ≤ n) {G : WeightedGraph (Fin n)}
    {D : RouteData (Fin n)} (hD : D.Valid G (loadPar t n)) (hDh : D.h = depth t) :
    (∀ i j, 1 ≤ i → i ≤ depth t → 1 ≤ j → j ≤ depth t → ∀ v,
      (degreesQuery D).eval G.cut i j v = pairDeg G D i j v) ∧
      ((degreesQuery D).cost G.cut : ℝ) ≤ 3 * (depth t : ℝ) ^ 2 * (n : ℝ) ^ (1 + t) := by
  obtain ⟨hdeg, hcost⟩ := degreesQuery_spec hD
  rw [Fintype.card_fin, hDh] at hcost
  refine ⟨fun i j hi1 hih hj1 hjh v => hdeg i j hi1 (hDh ▸ hih) hj1 (hDh ▸ hjh) v, ?_⟩
  have h1 : ((degreesQuery D).cost G.cut : ℝ) ≤ 3 * (n : ℝ) * (depth t : ℝ) ^ 2 := by
    exact_mod_cast hcost
  have h2 := n_le_q hn ht0
  calc ((degreesQuery D).cost G.cut : ℝ) ≤ 3 * (n : ℝ) * (depth t : ℝ) ^ 2 := h1
    _ ≤ 3 * (n : ℝ) ^ (1 + t) * (depth t : ℝ) ^ 2 := by gcongr
    _ = 3 * (depth t : ℝ) ^ 2 * (n : ℝ) ^ (1 + t) := by ring

end Stages

/-! ## The middle graphs -/

section Pairs

variable {t : ℝ} {n : ℕ}

/-- The regime of the routed program: `0 < t ≤ 1/2`, `n ≥ 1`, and the test `eq:absorb`. -/
structure Regime (t : ℝ) (n : ℕ) : Prop where
  t_pos : 0 < t
  t_le : t ≤ 1 / 2
  one_le_n : 1 ≤ n
  absorb : Absorb t n

/-- The hypothesis on the programs `R` of the recursive calls ("Pairs of point-mass types"): when
there are point-mass types (`h ≥ 2`), the exponent satisfies `t ≤ 1/3` and every `R m β` satisfies
the guarantee of Definition 6 for the previous exponent `t' = 3t/2` with constant `K'`, on every
valid call `2 ≤ m`, `2 ≤ β ≤ m^{1−t'}`. For `h = 1` (the base `t = 1/2`) nothing is required. -/
def RecHyp (t K' : ℝ) (R : Family) : Prop :=
  1 < depth t → t ≤ 1 / 3 ∧ ∀ m : ℕ, 2 ≤ m → ∀ β : ℝ, 2 ≤ β → β ≤ (m : ℝ) ^ (1 - 3 * t / 2) →
    Rec.TGuarantee m β K' (R m β)

/-- The data learned before the middle graphs, as the attachment and degree stages establish them
on the honest oracle: valid routing data with the loads `ℓ_i` (Lemma 10), depth `h`, denominator
`r`, pools `|C_i| ≤ M_i`, and the degrees `d_v^{ij}` (Lemma 11). -/
structure Learned (t : ℝ) (G : WeightedGraph (Fin n)) (D : RouteData (Fin n))
    (deg : ℕ → ℕ → Fin n → ℝ) : Prop where
  valid : D.Valid G (loadPar t n)
  h_eq : D.h = depth t
  r_eq : D.r = rPar t n
  pool_le : ∀ i, 1 ≤ i → i ≤ depth t → (D.pool i).card ≤ MPar t n i
  deg_eq : ∀ i j, 1 ≤ i → i ≤ depth t → 1 ≤ j → j ≤ depth t → ∀ v,
    deg i j v = pairDeg G D i j v

variable {G : WeightedGraph (Fin n)} {D : RouteData (Fin n)} {deg : ℕ → ℕ → Fin n → ℝ}

/-- **`Q_ii` of a point-mass type** (`1 ≤ i < h`): the recursive call `𝒯(t', K')` on `M_i`
vertices with target `B_ii = max{2, M_i²/q}` (in range by `max_two_le_rpow`) returns
`Q_ii ⪯ Q̂_ii ⪯ B_ii Q_ii` with at most `6 K' M_i²/B_ii ≤ 6 K' n^{1+t}` queries (six queries per
simulated cut, `simulates_midDiag_point`). -/
theorem diag_recursive (hreg : Regime t n) {K' : ℝ} (hK' : 0 ≤ K') {R : Family}
    (hR : RecHyp t K' R) (hL : Learned t G D deg) {i : ℕ} (hi1 : 1 ≤ i) (hih : i < depth t) :
    SpectralApprox (midDiag G D i) ((diagProg t R D deg i).eval G.cut) (BPar t n i i) ∧
      ((diagProg t R D deg i).cost G.cut : ℝ) ≤ 6 * K' * (n : ℝ) ^ (1 + t) := by
  obtain ⟨ht3, hRm⟩ := hR (lt_of_le_of_lt hi1 hih)
  have hsim := Rec.simulates_midDiag_point hL.valid hi1 (by rw [hL.h_eq]; exact hih)
    (fun v => hL.deg_eq i i hi1 hih.le hi1 hih.le v)
  have hm := two_le_MPar hreg.t_pos hreg.t_le hreg.one_le_n hreg.absorb hi1 hih.le
  have hβ : BPar t n i i ≤ (MPar t n i : ℝ) ^ (1 - 3 * t / 2) := by
    rw [BPar_of_lt hih]
    exact max_two_le_rpow hreg.t_pos ht3 hreg.one_le_n hreg.absorb hi1 le_rfl hih
  have hP := hRm (MPar t n i) hm (BPar t n i i) (two_le_BPar hih) hβ
  obtain ⟨happ, hcost, -⟩ := Rec.embedProg_tspec hsim
    (fun u v huv => midDiag_support hL.valid hi1 huv) (hL.pool_le i hi1 hih.le) hP
  rw [diagProg, ite_eq_left hih]
  refine ⟨happ, hcost.trans ?_⟩
  have hM := MPar_mul_div_BPar_le (t := t) hreg.one_le_n (i := i) hih
  calc _ = 6 * K' * ((MPar t n i : ℝ) * MPar t n i / BPar t n i i) := by push_cast; ring
    _ ≤ 6 * K' * (n : ℝ) ^ (1 + t) := by gcongr

/-- **`Q_hh`, the last type** (`i = h`): exact learning on the pairs of `C_h × C_h` returns
`Q_hh` itself (`B_hh = 1`) with at most `3 · 6 ⌊log₂(2r)⌋² · |C_h|² ≤ 18 M_1 M_h ⌊log₂(2r)⌋²
≤ 18 n^{1+t}` queries (`last_type_cost_natLog_le`). -/
theorem diag_last (hreg : Regime t n) {R : Family} (hL : Learned t G D deg) {i : ℕ}
    (hi1 : 1 ≤ i) (hih : i ≤ depth t) (hlt : ¬ i < depth t) :
    SpectralApprox (midDiag G D i) ((diagProg t R D deg i).eval G.cut) (BPar t n i i) ∧
      ((diagProg t R D deg i).cost G.cut : ℝ) ≤ 18 * (n : ℝ) ^ (1 + t) := by
  have hi : i = depth t := le_antisymm hih (not_lt.mp hlt)
  have hsim := Rec.simulates_midDiag hL.valid hi1 (fun v => hL.deg_eq i i hi1 hih hi1 hih v)
  have hspec := Rec.exactProg_spec hsim
    (Rec.pairs_of_support (fun u v huv => midDiag_support hL.valid hi1 huv))
  rw [diagProg, ite_eq_right hlt, BPar_of_not_lt hlt]
  refine ⟨hspec.1, hspec.2.trans ?_⟩
  rw [card_product, hL.r_eq]
  have hp : ((D.pool i).card : ℝ) ≤ MPar t n i := by exact_mod_cast hL.pool_le i hi1 hih
  have hanti : (MPar t n i : ℝ) ≤ MPar t n 1 := by
    exact_mod_cast MPar_anti hreg.t_pos hreg.t_le hreg.one_le_n hreg.absorb hi1
  have hlast := last_type_cost_natLog_le hreg.t_pos hreg.t_le hreg.one_le_n hreg.absorb
  have hpih : ((D.pool i).card : ℝ) ≤ MPar t n (depth t) := by rw [← hi]; exact hp
  have hc0 : (0 : ℝ) ≤ (D.pool i).card := Nat.cast_nonneg _
  have hlog0 : (0 : ℝ) ≤ ((Nat.log 2 (2 * rPar t n) : ℕ) : ℝ) ^ 2 := by positivity
  calc _ = 18 * (((D.pool i).card : ℝ) * (D.pool i).card *
        ((Nat.log 2 (2 * rPar t n) : ℕ) : ℝ) ^ 2) := by push_cast; ring
    _ ≤ 18 * ((MPar t n 1 : ℝ) * MPar t n (depth t) *
        ((Nat.log 2 (2 * rPar t n) : ℕ) : ℝ) ^ 2) := by
        gcongr
        exact_mod_cast hp.trans hanti
    _ ≤ 18 * (n : ℝ) ^ (1 + t) := by gcongr

/-- **`Q_ij` of two point-mass types** (`1 ≤ i < j < h`): bipartite pieces of the left copy of
`C_i` (groups of `M_j` vertices) against the right copy of `C_j`, each handled by the recursive call
`𝒯(t', K')` on `2 M_j` vertices with target `B_ij = max{2, M_i M_j/q}` (in range by
`max_two_le_rpow_two_mul`): `Q_ij ⪯ Q̂_ij ⪯ B_ij Q_ij` with at most
`48 · 6 · K' M_i M_j / B_ij ≤ 288 K' n^{1+t}` queries. -/
theorem off_recursive (hreg : Regime t n) {K' : ℝ} (hK' : 0 ≤ K') {R : Family}
    (hR : RecHyp t K' R) (hL : Learned t G D deg) {i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j)
    (hjh : j < depth t) :
    SpectralApprox (midOff G D i j) ((offProg t R D deg i j).eval G.cut) (BPar t n i j) ∧
      ((offProg t R D deg i j).cost G.cut : ℝ) ≤ 288 * K' * (n : ℝ) ^ (1 + t) := by
  have hj1 : 1 ≤ j := by omega
  obtain ⟨ht3, hRm⟩ := hR (by omega)
  have hsim := Rec.simulates_midOff_point hL.valid hi1 hij (by rw [hL.h_eq]; exact hjh)
    (fun v => hL.deg_eq i j hi1 (by omega) hj1 hjh.le v)
  have hMj := two_le_MPar hreg.t_pos hreg.t_le hreg.one_le_n hreg.absorb hj1 hjh.le
  have hβ : BPar t n i j ≤ ((2 * MPar t n j : ℕ) : ℝ) ^ (1 - 3 * t / 2) := by
    rw [BPar_of_lt hjh]
    exact max_two_le_rpow_two_mul hreg.t_pos ht3 hreg.one_le_n hreg.absorb hi1 hij.le hjh
  have hP := hRm (2 * MPar t n j) (by omega) (BPar t n i j) (two_le_BPar hjh) hβ
  have hX : ((D.pool i).map (Function.Embedding.inl : Fin n ↪ Fin n ⊕ Fin n)).card ≤
      MPar t n i := by
    rw [card_map]; exact hL.pool_le i hi1 (by omega)
  have hY : ((D.pool j).map (Function.Embedding.inr : Fin n ↪ Fin n ⊕ Fin n)).card ≤
      MPar t n j := by
    rw [card_map]; exact hL.pool_le j hj1 hjh.le
  have hQ := Rec.midOff_bipartite hL.valid hi1 hj1
  have hXY := Rec.disjoint_inl_inr (D.pool i) (D.pool j)
  have hbM : MPar t n j ≤ MPar t n i :=
    MPar_anti hreg.t_pos hreg.t_le hreg.one_le_n hreg.absorb hij.le
  obtain ⟨happ, -, -⟩ := Rec.bipartiteProg_tspec hsim (by omega) hXY hX hY hQ hP
  have hcost := Rec.bipartiteProg_cost_le hsim (by omega) hbM hXY hX hY hQ hP
  rw [offProg, ite_eq_left hjh]
  refine ⟨happ, hcost.trans ?_⟩
  have hM := MPar_mul_div_BPar_le (t := t) hreg.one_le_n (i := i) hjh
  calc _ = 288 * K' * ((MPar t n i : ℝ) * MPar t n j / BPar t n i j) := by push_cast; ring
    _ ≤ 288 * K' * (n : ℝ) ^ (1 + t) := by gcongr

/-- **`Q_ih`, the last type** (`1 ≤ i < j = h`): exact learning on the pairs across the two copies
returns `Q_ih` itself (`B_ih = 1`) with at most `3 · 6 ⌊log₂(2r)⌋² |C_i| |C_h|
≤ 18 M_1 M_h ⌊log₂(2r)⌋² ≤ 18 n^{1+t}` queries (`MPar_mul_le_one`, `last_type_cost_natLog_le`). -/
theorem off_last (hreg : Regime t n) {R : Family} (hL : Learned t G D deg) {i j : ℕ}
    (hi1 : 1 ≤ i) (hij : i < j) (hjh : j ≤ depth t) (hlt : ¬ j < depth t) :
    SpectralApprox (midOff G D i j) ((offProg t R D deg i j).eval G.cut) (BPar t n i j) ∧
      ((offProg t R D deg i j).cost G.cut : ℝ) ≤ 18 * (n : ℝ) ^ (1 + t) := by
  have hj : j = depth t := le_antisymm hjh (not_lt.mp hlt)
  have hj1 : 1 ≤ j := by omega
  have hsim := Rec.simulates_midOff hL.valid hi1 hij
    (fun v => hL.deg_eq i j hi1 (by omega) hj1 hjh v)
  have hspec := Rec.exactProg_spec hsim
    (Rec.pairs_of_bipartite (Rec.midOff_bipartite hL.valid hi1 hj1))
  rw [offProg, ite_eq_right hlt, BPar_of_not_lt hlt]
  refine ⟨hspec.1, hspec.2.trans ?_⟩
  rw [card_product, card_map, card_map, hL.r_eq]
  have hpi : ((D.pool i).card : ℝ) ≤ MPar t n i := by
    exact_mod_cast hL.pool_le i hi1 (by omega)
  have hpj : ((D.pool j).card : ℝ) ≤ MPar t n (depth t) := by
    rw [← hj]; exact_mod_cast hL.pool_le j hj1 hjh
  have hmul := MPar_mul_le_one hreg.t_pos hreg.t_le hreg.one_le_n hreg.absorb hi1
  have hlast := last_type_cost_natLog_le hreg.t_pos hreg.t_le hreg.one_le_n hreg.absorb
  have hlog0 : (0 : ℝ) ≤ ((Nat.log 2 (2 * rPar t n) : ℕ) : ℝ) ^ 2 := by positivity
  calc _ = 18 * (((D.pool i).card : ℝ) * (D.pool j).card *
        ((Nat.log 2 (2 * rPar t n) : ℕ) : ℝ) ^ 2) := by push_cast; ring
    _ ≤ 18 * ((MPar t n i : ℝ) * MPar t n (depth t) *
        ((Nat.log 2 (2 * rPar t n) : ℕ) : ℝ) ^ 2) := by gcongr
    _ ≤ 18 * ((MPar t n 1 : ℝ) * MPar t n (depth t) *
        ((Nat.log 2 (2 * rPar t n) : ℕ) : ℝ) ^ 2) := by gcongr
    _ ≤ 18 * (n : ℝ) ^ (1 + t) := by gcongr

end Pairs

/-! ## All middle graphs -/

section Stage

variable {t : ℝ} {n : ℕ}

/-- Membership in `offPairs h`: `1 ≤ i < j ≤ h`. -/
theorem mem_offPairs {h : ℕ} {p : ℕ × ℕ} : p ∈ offPairs h ↔ 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ h := by
  rw [offPairs, mem_filter, mem_pairs]
  constructor
  · rintro ⟨⟨h1, -, h3⟩, h4⟩
    exact ⟨h1, h4, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2.le, h3⟩, h2⟩

/-- The recorded `Q̂_ii`, `1 ≤ i ≤ h`, is the output of `diagProg`. -/
theorem pairStage_fst (R : Family) (D : RouteData (Fin n)) (deg : ℕ → ℕ → Fin n → ℝ)
    (o : Finset (Fin n) → ℝ) {i : ℕ} (hi1 : 1 ≤ i) (hih : i ≤ depth t) :
    ((pairStage t R D deg).eval o).1 i = (diagProg t R D deg i).eval o := by
  have hi : i ∈ (Icc 1 (depth t)).toList := by rw [mem_toList, mem_Icc]; exact ⟨hi1, hih⟩
  simp only [pairStage, Comp.eval_bind, Comp.eval_map, Comp.eval_tabulate, hi, ↓reduceIte,
    Option.getD_some]

/-- The recorded `Q̂_ij`, `1 ≤ i < j ≤ h`, is the output of `offProg`. -/
theorem pairStage_snd (R : Family) (D : RouteData (Fin n)) (deg : ℕ → ℕ → Fin n → ℝ)
    (o : Finset (Fin n) → ℝ) {i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hjh : j ≤ depth t) :
    ((pairStage t R D deg).eval o).2 i j = (offProg t R D deg i j).eval o := by
  have hp : (i, j) ∈ (offPairs (depth t)).toList := by
    rw [mem_toList, mem_offPairs]; exact ⟨hi1, hij, hjh⟩
  simp only [pairStage, Comp.eval_bind, Comp.eval_map, Comp.eval_tabulate, hp, ↓reduceIte,
    Option.getD_some]

/-- The cost of the middle graphs is the sum of the costs of their programs. -/
theorem pairStage_cost (R : Family) (D : RouteData (Fin n)) (deg : ℕ → ℕ → Fin n → ℝ)
    (o : Finset (Fin n) → ℝ) :
    (pairStage t R D deg).cost o = ∑ i ∈ Icc 1 (depth t), (diagProg t R D deg i).cost o +
      ∑ p ∈ offPairs (depth t), (offProg t R D deg p.1 p.2).cost o := by
  simp only [pairStage, Comp.cost_bind, Comp.cost_map, Comp.cost_tabulate, Finset.sum_map_toList]

/-- **All middle graphs** (proof of Proposition 14, "Graphs involving the last type" and "Pairs of
point-mass types"): `Q_ij ⪯ Q̂_ij ⪯ B_ij Q_ij` for every pair `1 ≤ i ≤ j ≤ h`, with at most
`(18 + 288 K') n^{1+t}` queries per pair, hence at most `(h + 1)² (18 + 288 K') n^{1+t}` in all
(`h` diagonal pairs and at most `h²` others). -/
theorem pairStage_spec (hreg : Regime t n) {K' : ℝ} (hK' : 0 ≤ K') {R : Family}
    (hR : RecHyp t K' R) {G : WeightedGraph (Fin n)} {D : RouteData (Fin n)}
    {deg : ℕ → ℕ → Fin n → ℝ} (hL : Learned t G D deg) :
    (∀ i, 1 ≤ i → i ≤ depth t →
      SpectralApprox (midDiag G D i) (((pairStage t R D deg).eval G.cut).1 i) (BPar t n i i)) ∧
    (∀ i j, 1 ≤ i → i < j → j ≤ depth t →
      SpectralApprox (midOff G D i j) (((pairStage t R D deg).eval G.cut).2 i j)
        (BPar t n i j)) ∧
    ((pairStage t R D deg).cost G.cut : ℝ) ≤
      ((depth t : ℝ) + 1) ^ 2 * ((18 + 288 * K') * (n : ℝ) ^ (1 + t)) := by
  have hq : 0 ≤ (n : ℝ) ^ (1 + t) := by positivity
  -- one pair costs at most `c = (18 + 288 K') n^{1+t}`
  have hdiag : ∀ i, 1 ≤ i → i ≤ depth t →
      SpectralApprox (midDiag G D i) ((diagProg t R D deg i).eval G.cut) (BPar t n i i) ∧
        ((diagProg t R D deg i).cost G.cut : ℝ) ≤ (18 + 288 * K') * (n : ℝ) ^ (1 + t) := by
    intro i hi1 hih
    by_cases hlt : i < depth t
    · obtain ⟨h1, h2⟩ := diag_recursive hreg hK' hR hL hi1 hlt
      exact ⟨h1, h2.trans (by nlinarith)⟩
    · obtain ⟨h1, h2⟩ := diag_last hreg (R := R) hL hi1 hih hlt
      exact ⟨h1, h2.trans (by nlinarith)⟩
  have hoff : ∀ i j, 1 ≤ i → i < j → j ≤ depth t →
      SpectralApprox (midOff G D i j) ((offProg t R D deg i j).eval G.cut) (BPar t n i j) ∧
        ((offProg t R D deg i j).cost G.cut : ℝ) ≤ (18 + 288 * K') * (n : ℝ) ^ (1 + t) := by
    intro i j hi1 hij hjh
    by_cases hlt : j < depth t
    · obtain ⟨h1, h2⟩ := off_recursive hreg hK' hR hL hi1 hij hlt
      exact ⟨h1, h2.trans (by nlinarith)⟩
    · obtain ⟨h1, h2⟩ := off_last hreg (R := R) hL hi1 hij hjh hlt
      exact ⟨h1, h2.trans (by nlinarith)⟩
  refine ⟨fun i hi1 hih => ?_, fun i j hi1 hij hjh => ?_, ?_⟩
  · rw [pairStage_fst R D deg G.cut hi1 hih]
    exact (hdiag i hi1 hih).1
  · rw [pairStage_snd R D deg G.cut hi1 hij hjh]
    exact (hoff i j hi1 hij hjh).1
  · set c := (18 + 288 * K') * (n : ℝ) ^ (1 + t) with hc
    have hc0 : 0 ≤ c := by positivity
    rw [pairStage_cost]
    push_cast
    have h1 : ∑ i ∈ Icc 1 (depth t), ((diagProg t R D deg i).cost G.cut : ℝ) ≤
        (Icc 1 (depth t)).card • c :=
      sum_le_card_nsmul _ _ _ fun i hi => (hdiag i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2).2
    have h2 : ∑ p ∈ offPairs (depth t), ((offProg t R D deg p.1 p.2).cost G.cut : ℝ) ≤
        (offPairs (depth t)).card • c :=
      sum_le_card_nsmul _ _ _ fun p hp => by
        obtain ⟨hp1, hp2, hp3⟩ := mem_offPairs.mp hp
        exact (hoff p.1 p.2 hp1 hp2 hp3).2
    have hcard1 : (Icc 1 (depth t)).card = depth t := by simp
    have hcard2 : (offPairs (depth t)).card ≤ depth t * depth t :=
      card_pairs_le _ fun p hp => by
        obtain ⟨hp1, hp2, hp3⟩ := mem_offPairs.mp hp
        exact ⟨hp1, hp2.le, hp3⟩
    rw [nsmul_eq_mul, hcard1] at h1
    rw [nsmul_eq_mul] at h2
    have hcard2' : ((offPairs (depth t)).card : ℝ) ≤ (depth t : ℝ) * depth t := by
      exact_mod_cast hcard2
    have hH : (0 : ℝ) ≤ depth t := Nat.cast_nonneg _
    calc _ ≤ (depth t : ℝ) * c + ((offPairs (depth t)).card : ℝ) * c := add_le_add h1 h2
      _ ≤ (depth t : ℝ) * c + (depth t : ℝ) * depth t * c := by gcongr
      _ ≤ ((depth t : ℝ) + 1) ^ 2 * c := by nlinarith

end Stage

/-! ## The routed program -/

section Route

variable {t : ℝ} {n : ℕ}

/-- The cost arithmetic of the routed program: attachments `21 (h + 3) q`, degrees `3 h² q` and
middle graphs `(h + 1)² (18 + 288 K') q` sum to at most `(84 + 288 K') (h + 1)² q`. -/
theorem route_cost_arith {H K' q ca cd cp : ℝ} (hH : 0 ≤ H) (hq : 0 ≤ q)
    (hca : ca ≤ 21 * (H + 3) * q) (hcd : cd ≤ 3 * H ^ 2 * q)
    (hcp : cp ≤ (H + 1) ^ 2 * ((18 + 288 * K') * q)) :
    ca + cd + cp ≤ (84 + 288 * K') * (H + 1) ^ 2 * q := by
  have h1 : H + 3 ≤ 3 * (H + 1) ^ 2 := by nlinarith
  have h2 : H ^ 2 ≤ (H + 1) ^ 2 := by nlinarith
  have h1q : 21 * (H + 3) * q ≤ 21 * (3 * (H + 1) ^ 2) * q := by gcongr
  have h2q : 3 * H ^ 2 * q ≤ 3 * (H + 1) ^ 2 * q := by gcongr
  calc ca + cd + cp ≤ 21 * (3 * (H + 1) ^ 2) * q + 3 * (H + 1) ^ 2 * q +
        (H + 1) ^ 2 * ((18 + 288 * K') * q) := by linarith
    _ = (84 + 288 * K') * (H + 1) ^ 2 * q := by ring

/-- **The assembly** (Lemma 12 with the factors `B_ij`, and `factor_le`): if the middle graphs
satisfy `Q_ij ⪯ Q̂_ij ⪯ B_ij Q_ij` for all `1 ≤ i ≤ j ≤ h`, the routed graph
`J = K + 3 Σ_{i ≤ j} (F_ij + Q̂_ij)` satisfies `G ⪯ J ⪯ a(t) n^{1−t} G`. -/
theorem assembly_stage (hreg : Regime t n) {G : WeightedGraph (Fin n)} {D : RouteData (Fin n)}
    (hD : D.Valid G (loadPar t n)) (hDh : D.h = depth t) (Qd : ℕ → WeightedGraph (Fin n))
    (Qo : ℕ → ℕ → WeightedGraph (Fin n ⊕ Fin n))
    (hQd : ∀ i, 1 ≤ i → i ≤ depth t → SpectralApprox (midDiag G D i) (Qd i) (BPar t n i i))
    (hQo : ∀ i j, 1 ≤ i → i < j → j ≤ depth t →
      SpectralApprox (midOff G D i j) (Qo i j) (BPar t n i j)) :
    SpectralApprox G (routedJ G D Qd Qo) (aFac t * (n : ℝ) ^ (1 - t)) := by
  have hasm := assembly hD
    (fun i _ _ => zero_le_one.trans (one_le_loadPar hreg.one_le_n hreg.t_pos.le i))
    Qd Qo (BPar t n) (fun i j _ _ _ => one_le_BPar i j)
    (fun i hi1 hih => hQd i hi1 (hDh ▸ hih)) (fun i j hi1 hij hjh => hQo i j hi1 hij (hDh ▸ hjh))
  rw [hDh] at hasm
  exact hasm.mono (factor_le hreg.t_pos hreg.t_le hreg.one_le_n hreg.absorb (pairs (depth t))
    fun p hp => mem_pairs.mp hp)

/-- The cost of the routed program on every oracle: the attachments, the degrees and the middle
graphs. -/
theorem routeProg_cost (R : Family) (o : Finset (Fin n) → ℝ) :
    (routeProg t R n).cost o = (Attach.attach (attParams t n)).cost o +
      (degreesQuery ((Attach.attach (attParams t n)).eval o).toRouteData).cost o +
      (pairStage t R ((Attach.attach (attParams t n)).eval o).toRouteData
        ((degreesQuery ((Attach.attach (attParams t n)).eval o).toRouteData).eval o)).cost o := by
  simp only [routeProg, Comp.cost_bind, Comp.cost_map, add_assoc]

/-- **The routed program** (proof of Proposition 14 under `eq:absorb`, "Closing the
induction"): on the honest oracle it returns `J` with `G ⪯ J ⪯ a(t) n^{1−t} G`
(`assembly_stage`; the output built from the learned degrees is `routedJ` by `assemble_learned`),
using at most `(84 + 288 K') (h + 1)² n^{1+t}` queries. -/
theorem route_spec (hreg : Regime t n) {K' : ℝ} (hK' : 0 ≤ K') {R : Family}
    (hR : RecHyp t K' R) (G : WeightedGraph (Fin n)) :
    SpectralApprox G ((routeProg t R n).eval G.cut) (aFac t * (n : ℝ) ^ (1 - t)) ∧
      ((routeProg t R n).cost G.cut : ℝ) ≤
        (84 + 288 * K') * ((depth t : ℝ) + 1) ^ 2 * (n : ℝ) ^ (1 + t) := by
  obtain ⟨hD, hDh, hDr, hpool, hca⟩ :=
    attach_stage hreg.t_pos hreg.t_le hreg.one_le_n hreg.absorb G
  obtain ⟨hdeg, hcd⟩ := degrees_stage hreg.t_pos.le hreg.one_le_n hD hDh
  have hL : Learned t G ((Attach.attach (attParams t n)).eval G.cut).toRouteData
      ((degreesQuery ((Attach.attach (attParams t n)).eval G.cut).toRouteData).eval G.cut) :=
    ⟨hD, hDh, hDr, hpool, hdeg⟩
  obtain ⟨hQd, hQo, hcp⟩ := pairStage_spec hreg hK' hR hL
  refine ⟨?_, ?_⟩
  · simp only [routeProg, Comp.eval_bind, Comp.eval_map]
    rw [assemble_learned hD]
    exact assembly_stage hreg hD hDh _ _ hQd hQo
  · rw [routeProg_cost]
    push_cast
    exact route_cost_arith (Nat.cast_nonneg _) (by positivity) hca hcd hcp

end Route

/-! ## One exponent: the hypothesis of Lemma 7 and the statement `𝒯(t, K_t)` -/

section Step

variable {t : ℝ}

/-- The absolute constant `C = 288` of the cost bound `b(t) = C (h + 1)² (1 + N_t + K_{t'})`. -/
def Cprog : ℝ := 288

/-- The cost factor `b(t) = C (h + 1)² (1 + N_t + K')` of Proposition 14 ("Closing the
induction"), with `C = Cprog = 288` and `K'` the constant of the previous exponent (`K' = 0` at
the base `t = 1/2`). -/
def bFac (t K' : ℝ) : ℝ := Cprog * ((depth t : ℝ) + 1) ^ 2 * (1 + Nthr t + K')

/-- `b(t) ≥ 1`, as Lemma 7 requires. -/
theorem one_le_bFac (t : ℝ) {K' : ℝ} (hK' : 0 ≤ K') : 1 ≤ bFac t K' := by
  unfold bFac Cprog
  have hH : (1 : ℝ) ≤ ((depth t : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ depth t := Nat.cast_nonneg _
    nlinarith
  have hN : (0 : ℝ) ≤ Nthr t := Nat.cast_nonneg _
  have h1 : (1 : ℝ) ≤ 1 + Nthr t + K' := by linarith
  calc (1 : ℝ) = 1 * 1 * 1 := by ring
    _ ≤ 288 * ((depth t : ℝ) + 1) ^ 2 * (1 + Nthr t + K') := by
        gcongr
        norm_num

/-- `a(t) ≥ 2`. -/
theorem two_le_aFac (t : ℝ) : 2 ≤ aFac t := by
  unfold aFac
  have hH : (1 : ℝ) ≤ ((depth t : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ depth t := Nat.cast_nonneg _
    nlinarith
  have h20 : (1 : ℝ) ≤ 20 ^ depth t := one_le_pow₀ (by norm_num)
  have : (1 : ℝ) ≤ ((depth t : ℝ) + 1) ^ 2 * 20 ^ depth t := one_le_mul_of_one_le_of_one_le hH h20
  nlinarith

/-- **The program of Proposition 14 for `n` vertices** (the hypothesis of Lemma 7): for every
`n ≥ 2` and every graph `G` on `n` vertices, `gridProg t R n` returns on the honest oracle a graph
within factor `a(t) n^{1−t}` of `G` using at most `b(t) n^{1+t}` queries. If `eq:absorb` fails
(`n < N_t`), exact learning costs `n + C(n,2) ≤ n² ≤ N_t n^{1+t}` (`sq_le_Nthr_mul`) and gives
factor `49/25` (Proposition 4); otherwise `route_spec` applies. -/
theorem gridProg_spec (ht0 : 0 < t) (ht : t ≤ 1 / 2) {K' : ℝ} (hK' : 0 ≤ K') {R : Family}
    (hR : RecHyp t K' R) {n : ℕ} (hn : 2 ≤ n) (G : WeightedGraph (Fin n)) :
    SpectralApprox G ((gridProg t R n).eval G.cut) (aFac t * (n : ℝ) ^ (1 - t)) ∧
      ((gridProg t R n).cost G.cut : ℝ) ≤ bFac t K' * (n : ℝ) ^ (1 + t) := by
  have hq : 0 ≤ (n : ℝ) ^ (1 + t) := by positivity
  have hN : (0 : ℝ) ≤ Nthr t := Nat.cast_nonneg _
  have hH : (1 : ℝ) ≤ ((depth t : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ depth t := Nat.cast_nonneg _
    nlinarith
  by_cases hab : Absorb t n
  · rw [gridProg, ite_eq_left hab]
    obtain ⟨h1, h2⟩ := route_spec ⟨ht0, ht, by omega, hab⟩ hK' hR G
    refine ⟨h1, h2.trans ?_⟩
    unfold bFac Cprog
    have hc : 84 + 288 * K' ≤ 288 * (1 + Nthr t + K') := by linarith
    calc (84 + 288 * K') * ((depth t : ℝ) + 1) ^ 2 * (n : ℝ) ^ (1 + t)
        ≤ 288 * (1 + Nthr t + K') * ((depth t : ℝ) + 1) ^ 2 * (n : ℝ) ^ (1 + t) := by gcongr
      _ = 288 * ((depth t : ℝ) + 1) ^ 2 * (1 + Nthr t + K') * (n : ℝ) ^ (1 + t) := by ring
  · rw [gridProg, ite_eq_right hab, Blocks.learnProg_eval, Blocks.learnProg_cost]
    refine ⟨(BSS.compress_spectral G).mono ?_, ?_⟩
    · have hA : (1 : ℝ) ≤ (n : ℝ) ^ (1 - t) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
      have h2 := two_le_aFac t
      nlinarith
    · have hlt := lt_Nthr_of_not_absorb ht0 ht hab
      have hsq := sq_le_Nthr_mul ht0.le hlt.le
      have hnn : (((n + n.choose 2 : ℕ)) : ℝ) ≤ (n : ℝ) ^ 2 := by
        rw [sq]; exact_mod_cast Blocks.add_choose_two_le n
      have hNb : (Nthr t : ℝ) ≤ bFac t K' := by
        unfold bFac Cprog
        have h1 : (Nthr t : ℝ) ≤ 1 + Nthr t + K' := by linarith
        calc (Nthr t : ℝ) = 1 * 1 * Nthr t := by ring
          _ ≤ 288 * ((depth t : ℝ) + 1) ^ 2 * (1 + Nthr t + K') := by
              gcongr
              norm_num
      calc (((n + n.choose 2 : ℕ)) : ℝ) ≤ (n : ℝ) ^ 2 := hnn
        _ ≤ Nthr t * (n : ℝ) ^ (1 + t) := hsq
        _ ≤ bFac t K' * (n : ℝ) ^ (1 + t) := by gcongr

/-- **One exponent** (proof of Proposition 14, "Closing the induction"): Lemma 7 (`Blocks.blocks`)
applied to `gridProg` gives `𝒯(t, Cblk · a(t) · b(t))`. -/
theorem step (ht0 : 0 < t) (ht : t ≤ 1 / 2) {K' : ℝ} (hK' : 0 ≤ K') {R : Family}
    (hR : RecHyp t K' R) : TStatement t (Blocks.Cblk * aFac t * bFac t K') :=
  Blocks.blocks t (aFac t) (bFac t K') ht0 ht (one_le_aFac t) (one_le_bFac t hK')
    fun m hm => ⟨gridProg t R m, fun G => gridProg_spec ht0 ht hK' hR hm G⟩

/-- The absolute constant `C₁ = 1000 · Cblk · C + 14` of the recursion
`K_t ≤ exp(C₁/t)(1 + N_t + K_{t'})` (`blocks_const_le` with `C = Cprog = 288`). -/
def Crec : ℝ := 1000 * Blocks.Cblk * Cprog + 14

/-- `C₁ ≥ 0`, as `K_step` and `K_base` require. -/
theorem Crec_nonneg : 0 ≤ Crec := by
  unfold Crec Cprog Blocks.Cblk; norm_num

/-- **The recursion for the constants** (Proposition 14, "Closing the induction"):
`Cblk · a(t) · b(t) ≤ exp(C₁/t) (1 + N_t + K')`. -/
theorem step_const_le (ht0 : 0 < t) (ht : t ≤ 1 / 2) {K' : ℝ} (hK' : 0 ≤ K') :
    Blocks.Cblk * aFac t * bFac t K' ≤ Real.exp (Crec / t) * (1 + Nthr t + K') := by
  have hN : (0 : ℝ) ≤ Nthr t := Nat.cast_nonneg _
  exact blocks_const_le ht0 ht (by unfold Blocks.Cblk; norm_num) (by unfold Cprog; norm_num)
    (by positivity)

end Step

/-! ## The induction over exponents -/

/-- Definition 6 is monotone in the constant. -/
theorem tStatement_mono {t K K₂ : ℝ} (h : TStatement t K) (hK : K ≤ K₂) : TStatement t K₂ := by
  intro m hm β hβ hβm
  obtain ⟨P, hP⟩ := h m hm β hβ hβm
  refine ⟨P, fun G => ⟨(hP G).1, (hP G).2.1, (hP G).2.2.trans ?_⟩⟩
  have hβ0 : 0 < β := by linarith
  have h0 : 0 ≤ (m : ℝ) ^ 2 / β := by positivity
  calc K * (m : ℝ) ^ 2 / β = K * ((m : ℝ) ^ 2 / β) := by ring
    _ ≤ K₂ * ((m : ℝ) ^ 2 / β) := mul_le_mul_of_nonneg_right hK h0
    _ = K₂ * (m : ℝ) ^ 2 / β := by ring

/-- **Proposition 14** (`prop:grid`) with the explicit constant `C = gridC C₁ = 3 (C₁ + 10⁴)`:
`𝒯(t_k, exp(C f(t_k)))` for every grid point `t_k = ½ (2/3)^k`, by induction on `k`. The base
`t_0 = 1/2` has depth `h = 1`, so it makes no recursive call (`K' = 0`, `K_base`); the step from
`t_k` to `t_{k+1}` uses `𝒯(t_k, exp(C f(t_k)))` for the recursive calls, since
`3 t_{k+1}/2 = t_k` (`K_step`). -/
theorem prop14_explicit :
    ∀ k : ℕ, TStatement (gridPt k) (Real.exp (gridC Crec * gridF (gridPt k)))
  | 0 => by
      have ht0 := gridPt_pos 0
      have ht := gridPt_le_half 0
      have hdepth : depth (gridPt 0) = 1 := by rw [gridPt_zero]; exact depth_half
      -- `h = 1`: no recursive call, so any family of programs will do
      have hR : RecHyp (gridPt 0) 0 (fun m _ => .pure (0 : WeightedGraph (Fin m))) :=
        fun h => absurd h (by rw [hdepth]; omega)
      refine tStatement_mono (step ht0 ht le_rfl hR) ?_
      calc Blocks.Cblk * aFac (gridPt 0) * bFac (gridPt 0) 0
          ≤ Real.exp (Crec / gridPt 0) * (1 + Nthr (gridPt 0) + 0) := step_const_le ht0 ht le_rfl
        _ = Real.exp (Crec / gridPt 0) * (1 + Nthr (gridPt 0)) := by rw [add_zero]
        _ ≤ Real.exp (gridC Crec * gridF (gridPt 0)) := K_base Crec_nonneg ht0 ht
  | k + 1 => by
      have hT := prop14_explicit k
      have ht0 := gridPt_pos (k + 1)
      have ht := gridPt_le_half (k + 1)
      have hK' : 0 ≤ Real.exp (gridC Crec * gridF (gridPt k)) := (Real.exp_pos _).le
      have hR : RecHyp (gridPt (k + 1)) (Real.exp (gridC Crec * gridF (gridPt k)))
          (Rec.tProg hT) := fun _ =>
        ⟨gridPt_succ_le_third k, fun m hm β hβ hβm =>
          Rec.tProg_spec hT hm hβ (by rwa [three_halves_gridPt_succ] at hβm)⟩
      refine tStatement_mono (step ht0 ht hK' hR) ((step_const_le ht0 ht hK').trans ?_)
      apply K_step Crec_nonneg ht0 ht
      rw [three_halves_gridPt_succ]

/-- **Proposition 14** of det-sparsifier.tex (`prop:grid`): there is an absolute constant `C ≥ 0`
such that `𝒯(t, K_t)` holds with `K_t = exp(C f(t))`, `f(t) = t^{-2} ln(2/t)`, for every grid point
`t = ½ (2/3)^k`. -/
theorem prop14 : ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ k : ℕ,
    TStatement (Params.gridPt k) (Real.exp (Cg * Params.gridF (Params.gridPt k))) :=
  ⟨gridC Crec, by unfold gridC; linarith [Crec_nonneg], prop14_explicit⟩

end

end CutQueryComplexity.DeterministicSparsifier.Grid
