import CutQueryComplexity.DeterministicSparsifier.Interface
import CutQueryComplexity.UnitGlobalMinCut.Routing
import CutQueryComplexity.Search.Subst

/-! # Routing and the middle graphs (det-sparsifier.tex, Section 4.4, Lemma 11)

The input is routing data `D : RouteData V` with `D.Valid G ℓ` (Lemma 10, `lem:attach`). The
residual graph `R = G − K` is `G.subtract D.K` throughout.

**Definitions** (det-sparsifier.tex, the paragraph before Lemma 11).
* `typeSet D i` is the type set `V_i`; `pairGraph G D i j` is `R_ij`, the residual edges whose
  endpoints have the types `i` and `j`; `pairDeg G D i j v` is the degree `d_v^{ij}` of `v` in
  `R_ij`.
* `outerOf D d` is the outer graph of a degree table `d`: vertex `v` contributes `d v · p_v(a)` to
  the pair `va` (symmetrized). `outer G D i j = outerOf D (pairDeg G D i j)` is `F_ij`. Loops are
  dropped; `pairDeg_mul_p_self` shows (from the load bound `eq:load`) that they would carry zero
  weight anyway.
* `midWeight G D i j a b = Σ_{u ∈ V_i} Σ_{v ∈ V_j} R(u,v) p_u(a) p_v(b)`. The middle graph
  `midDiag G D i` (`Q_ii`) is the graph on `V` with this weight (`j = i`) on the pairs `a ≠ b`;
  for `i < j`, `midOff G D i j` (`Q_ij`) is the graph on the disjoint copies `V ⊕ V` (left copy
  for type `i`, right copy for type `j`) with this weight between `inl a` and `inr b`. The paper
  puts `Q_ii` on the pool `C_i` and `Q_ij` on disjoint copies of `C_i` and `C_j`; here the vertex
  sets are all of `V` (resp. two copies of `V`), and `midDiag_support`, `midOff_support` show
  that every edge lies inside the pools (resp. between the copies of `C_i` and `C_j`), so the
  paper's graphs are these graphs with isolated vertices removed.
* `proj Q` identifies the two copies of `V ⊕ V` and drops loops;
  `quad_proj : quad (proj Q) x = quad Q (Sum.elim x x)` (`Sum.elim x x = x ∘ Sum.elim id id`).

All graphs are clamped at zero (`max 0`), so they are graphs for all routing data; on valid data
the clamps are inactive (`midDiag_w`, `midOff_w_inl_inr`, `outerOf_w`).

**Lemma 11** (`lem:middle`). For a shore `T`, `massDiag D i T v` and `massOff D i j T v` are the
`p_v`-masses `z_v` of the representatives of `v` on `T` (on the copy of `v`'s type, `0` for
vertices of other types). `cut_midDiag` and `cut_midOff` prove `eq:sim`,
`c_{Q_ij}(T) = Σ_v d_v^{ij} z_v − zᵀ A_ij z`, and `cut_midDiag_unordered`,
`cut_midOff_unordered` its left-hand side `Σ_{uv ∈ R_ij} w(u,v) (z_u + z_v − 2 z_u z_v)` (the sum
over unordered pairs, written as half the ordered double sum).

**Programs.** `bilinQuery` computes a bilinear sum `1_Xᵀ A_ij 1_Y` with six cut queries: for
`i = j` by the overlap identity `eq:overlap` in `R_ii` (with the cached degrees `d^{ii}`), for
`i ≠ j` as two disjoint residual rectangles. Residual rectangles are
`Discovery.residualCross`, which subtracts the known `K` from three cut answers
(`lem:primitives`(a,c)). `simCut` writes `den · z_v` in binary with `⌊log₂(2 den)⌋` bits (so
the bit of `den` itself is included) and combines the `⌊log₂(2 den)⌋²` bilinear sums of the bit
sets. `midDiagQuery` and `midOffQuery` choose the denominator from public and learned data
(`denom`): `den = 1` when both types are below `h` (point masses by `RouteData.Valid.point`) or
every vertex of type `i` or `j` has a point-mass distribution (`PointPair`, a property of the
routing data alone, decided classically), and `den = r` otherwise. With `den = 1` every mass
`z_v` is `0` or `1` on valid data, so one bilinear sum suffices. Their specifications
`midDiagQuery_spec` and `midOffQuery_spec`: on the honest oracle `G.cut` they return the cut
value of `Q_ij`, with exactly `6 ⌊log₂(2 den)⌋²` queries on every oracle, hence at most
`6 ⌊log₂(2r)⌋²`. Six queries per cut, on every oracle and for arbitrary routing data, when
`i, j < h` (`cost_denom_point`), and whenever the types use point masses
(`cost_denom_pointPair`, `midDiagQuery_cost_point`, `midOffQuery_cost_point`).
`midDiag_simulate` and `midOff_simulate` package this for `Search.Comp.subst`. `degreesQuery`
computes all degrees `d_v^{ij}` from the row sums `w_R(v, V_s ∖ {v})` of the typed vertices into
the type sets, with at most `3 n h` queries (`degreesQuery_cost`; `degreesQuery_spec` states the
paper's `O(n h²)` as `3 n h²`).

Reuse: `Discovery.residualCross` and `Discovery.cross_overlap` (overlapping rectangles),
`UnitGlobalMinCut.sumList` and `nat_eq_sum_testBit` (dyadic sums, as in
`UnitGlobalMinCut.middleQuery`). `middleQuery` itself is not reused: its numerators have the
power-of-two denominator `2^m` and its rectangles are taken in the input graph, whereas here the
denominator is `r` (or `1`) and the rectangles are taken in `R_ij`.
-/

set_option autoImplicit false

namespace CutQueryComplexity.DeterministicSparsifier.Routing

open Finset Search Search.Comp

noncomputable section

/-! ## Definitions -/

section Definitions

variable {V : Type}

/-- The endpoints of `(u, v)` have the types `i` and `j`, in either order. -/
def TypePair (D : RouteData V) (i j : ℕ) (u v : V) : Prop :=
  (D.type u = i ∧ D.type v = j) ∨ (D.type u = j ∧ D.type v = i)

instance (D : RouteData V) (i j : ℕ) (u v : V) : Decidable (TypePair D i j u v) := by
  unfold TypePair; infer_instance

theorem typePair_comm (D : RouteData V) (i j : ℕ) (u v : V) :
    TypePair D i j u v ↔ TypePair D i j v u := by
  unfold TypePair; tauto

/-- `R_ij`: the residual edges (edges of `R = G − K`) whose endpoints have the types `i`
and `j`. -/
def pairGraph (G : WeightedGraph V) (D : RouteData V) (i j : ℕ) : WeightedGraph V where
  w u v := if TypePair D i j u v then (G.subtract D.K).w u v else 0
  symm u v := by
    by_cases h : TypePair D i j u v
    · rw [ite_eq_left h, ite_eq_left ((typePair_comm D i j u v).mp h), (G.subtract D.K).symm]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ((typePair_comm D i j u v).mpr h'))]
  nonneg u v := by
    split_ifs
    · exact (G.subtract D.K).nonneg u v
    · exact le_rfl
  diag v := by
    split_ifs
    · exact (G.subtract D.K).diag v
    · rfl

/-- Every vertex of type `i` or `j` has a point-mass distribution: `p_v` is the indicator of a
single representative. This is a property of the learned routing data only;
`RouteData.Valid.point` guarantees it for all types `1 ≤ i, j < h` (`pointPair_of_lt`). -/
def PointPair [DecidableEq V] (D : RouteData V) (i j : ℕ) : Prop :=
  ∀ v, (D.type v = i ∨ D.type v = j) → ∃ a, ∀ b, D.p v b = if b = a then 1 else 0

open Classical in
/-- The common denominator of the masses of the pair `(i, j)`: `1` when both types are below `h`
(point masses by `RouteData.Valid.point`) or every vertex of type `i` or `j` has a point mass in
the learned distributions (`PointPair`, decided classically on the routing data), and `r`
otherwise. -/
def denom [DecidableEq V] (D : RouteData V) (i j : ℕ) : ℕ :=
  if (i < D.h ∧ j < D.h) ∨ PointPair D i j then 1 else D.r

/-- The outer graph of a degree table `d`: vertex `v` contributes `d v · p_v(a)` to the pair `va`,
symmetrized; loops are dropped and the weights are clamped at zero, so that every table gives a
graph (the clamp is inactive for nonnegative tables, `outerOf_w`). -/
def outerOf [DecidableEq V] (D : RouteData V) (d : V → ℝ) : WeightedGraph V where
  w x y := if x = y then 0 else max 0 (d x * D.p x y + d y * D.p y x)
  symm x y := by
    by_cases h : x = y
    · subst h; rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), add_comm]
  nonneg x y := by
    split_ifs
    · exact le_rfl
    · exact le_max_left _ _
  diag x := ite_eq_left rfl

/-- Identify the two copies of `V ⊕ V` with their original labels and drop loops: the weight
of `ab` (`a ≠ b`) is the total weight between the copies of `a` and the copies of `b`. -/
def proj [DecidableEq V] (Q : WeightedGraph (V ⊕ V)) : WeightedGraph V where
  w a b := if a = b then 0 else
    Q.w (.inl a) (.inl b) + Q.w (.inl a) (.inr b) + Q.w (.inr a) (.inl b) + Q.w (.inr a) (.inr b)
  symm a b := by
    by_cases h : a = b
    · subst h; rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), Q.symm (.inl a) (.inl b),
        Q.symm (.inl a) (.inr b), Q.symm (.inr a) (.inl b), Q.symm (.inr a) (.inr b)]
      ring
  nonneg a b := by
    split_ifs
    · exact le_rfl
    · have := Q.nonneg (.inl a) (.inl b)
      have := Q.nonneg (.inl a) (.inr b)
      have := Q.nonneg (.inr a) (.inl b)
      have := Q.nonneg (.inr a) (.inr b)
      linarith
  diag a := ite_eq_left rfl

/-- The mass `z_v` of a shore `T` of `Q_ii`: the `p_v`-mass of `T` for `v` of type `i`, and `0`
for vertices of other types. -/
def massDiag (D : RouteData V) (i : ℕ) (T : Finset V) (v : V) : ℝ :=
  if D.type v = i then ∑ a ∈ T, D.p v a else 0

/-- The mass `z_v` of a shore `T ⊆ V ⊕ V` of `Q_ij` (`i < j`): the `p_v`-mass of the left part
`T.toLeft = {a | inl a ∈ T}` for `v` of type `i`, of the right part `T.toRight` for `v` of
type `j`, and `0` for vertices of other types. -/
def massOff [DecidableEq V] (D : RouteData V) (i j : ℕ) (T : Finset (V ⊕ V)) (v : V) : ℝ :=
  if D.type v = i then ∑ a ∈ T.toLeft, D.p v a
  else if D.type v = j then ∑ b ∈ T.toRight, D.p v b else 0

variable [Fintype V] [DecidableEq V]

/-- The type set `V_i`. -/
def typeSet (D : RouteData V) (i : ℕ) : Finset V := univ.filter fun v => D.type v = i

/-- The degree `d_v^{ij}` of `v` in `R_ij`. -/
def pairDeg (G : WeightedGraph V) (D : RouteData V) (i j : ℕ) (v : V) : ℝ :=
  (pairGraph G D i j).degree v

/-- `F_ij`: vertex `v` contributes `d_v^{ij} p_v(a)` to the pair `va`. -/
def outer (G : WeightedGraph V) (D : RouteData V) (i j : ℕ) : WeightedGraph V :=
  outerOf D (pairDeg G D i j)

/-- The middle weight `Σ_{u ∈ V_i} Σ_{v ∈ V_j} R(u,v) p_u(a) p_v(b)` of the pair `(a, b)`: the
total weight of the paths `u, a, b, v` of the edges `uv` with `u` of type `i` and `v` of type `j`
(ordered pairs `u, v`). -/
def midWeight (G : WeightedGraph V) (D : RouteData V) (i j : ℕ) (a b : V) : ℝ :=
  ∑ u ∈ typeSet D i, ∑ v ∈ typeSet D j, (G.subtract D.K).w u v * D.p u a * D.p v b

omit [DecidableEq V] in
theorem midWeight_swap (G : WeightedGraph V) (D : RouteData V) (i j : ℕ) (a b : V) :
    midWeight G D i j a b = midWeight G D j i b a := by
  unfold midWeight
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
  rw [(G.subtract D.K).symm]
  ring

/-- `Q_ii`, the middle graph of a diagonal pair, on `V`:
`Q_ii(a, b) = Σ_{u, v ∈ V_i} R(u,v) p_u(a) p_v(b)` (ordered pairs `u, v`) for `a ≠ b`. -/
def midDiag (G : WeightedGraph V) (D : RouteData V) (i : ℕ) : WeightedGraph V where
  w a b := if a = b then 0 else max 0 (midWeight G D i i a b)
  symm a b := by
    by_cases h : a = b
    · subst h; rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), midWeight_swap]
  nonneg a b := by
    split_ifs
    · exact le_rfl
    · exact le_max_left _ _
  diag a := ite_eq_left rfl

/-- The weight table of `Q_ij` (`i < j`) on `V ⊕ V`. -/
def midOffW (G : WeightedGraph V) (D : RouteData V) (i j : ℕ) : V ⊕ V → V ⊕ V → ℝ
  | .inl a, .inr b => max 0 (midWeight G D i j a b)
  | .inr b, .inl a => max 0 (midWeight G D i j a b)
  | .inl _, .inl _ => 0
  | .inr _, .inr _ => 0

/-- `Q_ij` for `i < j`, on the disjoint copies `V ⊕ V`: the left copy carries the
representatives of the type-`i` endpoints and the right copy those of the type-`j` endpoints;
the weight between `inl a` and `inr b` is `Σ_{u ∈ V_i} Σ_{v ∈ V_j} R(u,v) p_u(a) p_v(b)`. -/
def midOff (G : WeightedGraph V) (D : RouteData V) (i j : ℕ) : WeightedGraph (V ⊕ V) where
  w := midOffW G D i j
  symm x y := by cases x <;> cases y <;> rfl
  nonneg x y := by
    cases x <;> cases y
    · exact le_rfl
    · exact le_max_left _ _
    · exact le_max_left _ _
    · exact le_rfl
  diag x := by cases x <;> rfl

end Definitions

/-! ## Basic facts on valid routing data -/

section Basic

variable {V : Type} [Fintype V] [DecidableEq V] {G : WeightedGraph V} {D : RouteData V}
  {ℓ : ℕ → ℝ}

omit [DecidableEq V] in
theorem subtract_w_eq (hD : D.Valid G ℓ) (u v : V) :
    (G.subtract D.K).w u v = G.w u v - D.K.w u v :=
  max_eq_right (sub_nonneg.mpr (hD.K_le u v))

omit [DecidableEq V] in
theorem subtract_w_le (hD : D.Valid G ℓ) (u v : V) : (G.subtract D.K).w u v ≤ G.w u v := by
  rw [subtract_w_eq hD]; linarith [D.K.nonneg u v]

omit [DecidableEq V] in
theorem w_le_degree (H : WeightedGraph V) (u v : V) : H.w u v ≤ H.degree u :=
  single_le_sum (f := fun x => H.w u x) (fun x _ => H.nonneg u x) (mem_univ v)

omit [DecidableEq V] in
theorem degree_nonneg (H : WeightedGraph V) (u : V) : 0 ≤ H.degree u :=
  sum_nonneg fun v _ => H.nonneg u v

omit [DecidableEq V] in
/-- An endpoint of a residual edge has a type in `[1, h]`. -/
theorem one_le_type_left (hD : D.Valid G ℓ) {u v : V} (h : (G.subtract D.K).w u v ≠ 0) :
    1 ≤ D.type u :=
  hD.typed u (lt_of_lt_of_le (lt_of_le_of_ne ((G.subtract D.K).nonneg u v) (Ne.symm h))
    (w_le_degree _ u v))

omit [DecidableEq V] in
theorem one_le_type_right (hD : D.Valid G ℓ) {u v : V} (h : (G.subtract D.K).w u v ≠ 0) :
    1 ≤ D.type v :=
  one_le_type_left hD (u := v) (v := u) (by rwa [(G.subtract D.K).symm])

theorem sum_p_compl (hD : D.Valid G ℓ) {v : V} (hv : 1 ≤ D.type v) (S : Finset V) :
    ∑ a ∈ Sᶜ, D.p v a = 1 - ∑ a ∈ S, D.p v a := by
  have := sum_add_sum_compl S (D.p v)
  rw [hD.p_sum v hv] at this
  linarith

omit [DecidableEq V] in
theorem sum_p_nonneg (hD : D.Valid G ℓ) (v : V) (S : Finset V) : 0 ≤ ∑ a ∈ S, D.p v a :=
  sum_nonneg fun a _ => hD.p_nonneg v a

omit [DecidableEq V] in
theorem sum_p_le_one (hD : D.Valid G ℓ) {v : V} (hv : 1 ≤ D.type v) (S : Finset V) :
    ∑ a ∈ S, D.p v a ≤ 1 := by
  rw [← hD.p_sum v hv]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun a _ _ => hD.p_nonneg v a

omit [DecidableEq V] in
theorem midWeight_nonneg (hD : D.Valid G ℓ) (i j : ℕ) (a b : V) : 0 ≤ midWeight G D i j a b :=
  sum_nonneg fun u _ => sum_nonneg fun v _ =>
    mul_nonneg (mul_nonneg ((G.subtract D.K).nonneg u v) (hD.p_nonneg u a)) (hD.p_nonneg v b)

theorem midDiag_w (hD : D.Valid G ℓ) (i : ℕ) {a b : V} (hab : a ≠ b) :
    (midDiag G D i).w a b = midWeight G D i i a b := by
  change (if a = b then 0 else max 0 (midWeight G D i i a b)) = _
  rw [ite_eq_right hab, max_eq_right (midWeight_nonneg hD i i a b)]

omit [DecidableEq V] in
theorem midOff_w_inl_inr (hD : D.Valid G ℓ) (i j : ℕ) (a b : V) :
    (midOff G D i j).w (.inl a) (.inr b) = midWeight G D i j a b :=
  max_eq_right (midWeight_nonneg hD i j a b)

omit [DecidableEq V] in
theorem midOff_w_inr_inl (hD : D.Valid G ℓ) (i j : ℕ) (a b : V) :
    (midOff G D i j).w (.inr b) (.inl a) = midWeight G D i j a b :=
  max_eq_right (midWeight_nonneg hD i j a b)

omit [DecidableEq V] in
@[simp] theorem midOff_w_inl_inl (i j : ℕ) (a b : V) :
    (midOff G D i j).w (.inl a) (.inl b) = 0 := rfl

omit [DecidableEq V] in
@[simp] theorem midOff_w_inr_inr (i j : ℕ) (a b : V) :
    (midOff G D i j).w (.inr a) (.inr b) = 0 := rfl

omit [Fintype V] [DecidableEq V] in
theorem pairGraph_w_le (i j : ℕ) (u v : V) :
    (pairGraph G D i j).w u v ≤ (G.subtract D.K).w u v := by
  change (if TypePair D i j u v then (G.subtract D.K).w u v else 0) ≤ _
  split_ifs
  · exact le_rfl
  · exact (G.subtract D.K).nonneg u v

omit [DecidableEq V] in
theorem pairDeg_nonneg (i j : ℕ) (v : V) : 0 ≤ pairDeg G D i j v :=
  degree_nonneg _ v

omit [DecidableEq V] in
theorem pairDeg_le (i j : ℕ) (v : V) : pairDeg G D i j v ≤ (G.subtract D.K).degree v :=
  sum_le_sum fun u _ => pairGraph_w_le i j v u

omit [DecidableEq V] in
/-- A vertex with positive degree in `R_ij` has type `i` or `j`. -/
theorem type_of_pairDeg_ne {i j : ℕ} {v : V} (h : pairDeg G D i j v ≠ 0) :
    D.type v = i ∨ D.type v = j := by
  obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero h
  have hT : TypePair D i j v u := by
    by_contra hT
    exact hu (ite_eq_right hT)
  rcases hT with h1 | h1
  · exact Or.inl h1.1
  · exact Or.inr h1.1

omit [DecidableEq V] in
/-- Loops of the outer graph would carry zero weight: by the load bound `eq:load`,
`d_v^{ij} p_v(v) ≤ d^R_v p_v(v) ≤ ℓ_{type v} w_G(v, v) = 0`. -/
theorem pairDeg_mul_p_self (hD : D.Valid G ℓ) (i j : ℕ) (v : V) :
    pairDeg G D i j v * D.p v v = 0 := by
  have h0 : 0 ≤ pairDeg G D i j v * D.p v v :=
    mul_nonneg (pairDeg_nonneg i j v) (hD.p_nonneg v v)
  have hle : pairDeg G D i j v * D.p v v ≤ (G.subtract D.K).degree v * D.p v v :=
    mul_le_mul_of_nonneg_right (pairDeg_le i j v) (hD.p_nonneg v v)
  by_cases ht : 1 ≤ D.type v
  · have := hD.load v v ht
    rw [G.diag, mul_zero] at this
    linarith
  · have hdeg : (G.subtract D.K).degree v = 0 := by
      by_contra hne
      exact ht (hD.typed v (lt_of_le_of_ne (degree_nonneg _ v) (Ne.symm hne)))
    rw [hdeg, zero_mul] at hle
    linarith

theorem outerOf_w (hD : D.Valid G ℓ) {d : V → ℝ} (hd : ∀ v, 0 ≤ d v) {x y : V} (hxy : x ≠ y) :
    (outerOf D d).w x y = d x * D.p x y + d y * D.p y x := by
  change (if x = y then 0 else max 0 (d x * D.p x y + d y * D.p y x)) = _
  rw [ite_eq_right hxy, max_eq_right (add_nonneg (mul_nonneg (hd x) (hD.p_nonneg x y))
    (mul_nonneg (hd y) (hD.p_nonneg y x)))]

omit [DecidableEq V] in
/-- The middle weights are supported on the pools: `p_u(a) > 0` only for `a ∈ C_{type u}`. -/
theorem midWeight_support (hD : D.Valid G ℓ) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) {a b : V}
    (h : midWeight G D i j a b ≠ 0) : a ∈ D.pool i ∧ b ∈ D.pool j := by
  obtain ⟨u, hu, hu'⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨v, hv, hv'⟩ := exists_ne_zero_of_sum_ne_zero hu'
  have hut : D.type u = i := (mem_filter.mp hu).2
  have hvt : D.type v = j := (mem_filter.mp hv).2
  have hpa : D.p u a ≠ 0 := fun h0 => hv' (by rw [h0]; ring)
  have hpb : D.p v b ≠ 0 := fun h0 => hv' (by rw [h0]; ring)
  refine ⟨?_, ?_⟩
  · have := hD.p_pool u a (by omega) (lt_of_le_of_ne (hD.p_nonneg u a) (Ne.symm hpa))
    rwa [hut] at this
  · have := hD.p_pool v b (by omega) (lt_of_le_of_ne (hD.p_nonneg v b) (Ne.symm hpb))
    rwa [hvt] at this

/-- `Q_ii` lives on the pool `C_i`. -/
theorem midDiag_support (hD : D.Valid G ℓ) {i : ℕ} (hi : 1 ≤ i) {a b : V}
    (h : (midDiag G D i).w a b ≠ 0) : a ∈ D.pool i ∧ b ∈ D.pool i := by
  have hab : a ≠ b := by
    rintro rfl
    exact h ((midDiag G D i).diag a)
  rw [midDiag_w hD i hab] at h
  exact midWeight_support hD hi hi h

omit [DecidableEq V] in
/-- `Q_ij` (`i < j`) lives on the copies of the pools `C_i` (left) and `C_j` (right), and has
no edges inside a copy. -/
theorem midOff_support (hD : D.Valid G ℓ) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) {a b : V}
    (h : (midOff G D i j).w (.inl a) (.inr b) ≠ 0) : a ∈ D.pool i ∧ b ∈ D.pool j := by
  rw [midOff_w_inl_inr hD] at h
  exact midWeight_support hD hi hj h

end Basic

/-! ## The projection of a graph on the two copies -/

section Projection

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The quadratic form of the projection is the quadratic form of the graph on `V ⊕ V` at the
potential that is equal on the two copies of every vertex. -/
theorem quad_proj (Q : WeightedGraph (V ⊕ V)) (x : V → ℝ) :
    quad (proj Q) x = quad Q (Sum.elim x x) := by
  unfold quad
  congr 1
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases hab : a = b
  · subst hab
    simp
  · change (if a = b then 0 else _) * _ = _
    rw [ite_eq_right hab]
    ring

end Projection

/-! ## Lemma 11: the cut values of the middle graphs (`eq:sim`) -/

section Simulation

variable {V : Type} [Fintype V] [DecidableEq V] {G : WeightedGraph V} {D : RouteData V}
  {ℓ : ℕ → ℝ}

omit [DecidableEq V] in
/-- Sums against `R_ii` are sums over `V_i × V_i` against `R`. -/
theorem sum_pairGraph_diag (i : ℕ) (F : V → V → ℝ) :
    ∑ u, ∑ v, (pairGraph G D i i).w u v * F u v =
      ∑ u ∈ typeSet D i, ∑ v ∈ typeSet D i, (G.subtract D.K).w u v * F u v := by
  simp only [typeSet, sum_filter]
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : D.type u = i
  · rw [ite_eq_left hu]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : D.type v = i
    · rw [ite_eq_left hv]
      simp [pairGraph, TypePair, hu, hv]
    · rw [ite_eq_right hv]
      simp [pairGraph, TypePair, hu, hv]
  · rw [ite_eq_right hu]
    exact sum_eq_zero fun v _ => by simp [pairGraph, TypePair, hu]

omit [DecidableEq V] in
/-- Sums against `R_ij`, `i ≠ j`, are sums over `V_i × V_j` and `V_j × V_i` against `R`. -/
theorem sum_pairGraph_off {i j : ℕ} (hij : i ≠ j) (F : V → V → ℝ) :
    ∑ u, ∑ v, (pairGraph G D i j).w u v * F u v =
      ∑ u ∈ typeSet D i, ∑ v ∈ typeSet D j, (G.subtract D.K).w u v * F u v +
        ∑ u ∈ typeSet D j, ∑ v ∈ typeSet D i, (G.subtract D.K).w u v * F u v := by
  simp only [typeSet, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : D.type u = i
  · have hu' : D.type u ≠ j := fun h => hij (hu.symm.trans h)
    rw [ite_eq_left hu, ite_eq_right hu', add_zero]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : D.type v = j
    · rw [ite_eq_left hv]
      simp [pairGraph, TypePair, hu, hv]
    · rw [ite_eq_right hv]
      simp [pairGraph, TypePair, hu, hv, hij]
  · rw [ite_eq_right hu, zero_add]
    by_cases hu' : D.type u = j
    · rw [ite_eq_left hu']
      refine sum_congr rfl fun v _ => ?_
      by_cases hv : D.type v = i
      · rw [ite_eq_left hv]
        simp [pairGraph, TypePair, hu', hv]
      · rw [ite_eq_right hv]
        simp [pairGraph, TypePair, hu', hv, Ne.symm hij]
    · rw [ite_eq_right hu']
      exact sum_eq_zero fun v _ => by simp [pairGraph, TypePair, hu, hu']

omit [Fintype V] [DecidableEq V] in
/-- Exchanging the path sums: `Σ_{a ∈ S} Σ_{b ∈ S'} Σ_{u ∈ A} Σ_{v ∈ B} F(u,v) p_u(a) p_v(b) =
Σ_{u ∈ A} Σ_{v ∈ B} F(u,v) p_u(S) p_v(S')`. -/
theorem sum_route_exchange (A B S S' : Finset V) (F p : V → V → ℝ) :
    ∑ a ∈ S, ∑ b ∈ S', ∑ u ∈ A, ∑ v ∈ B, F u v * p u a * p v b =
      ∑ u ∈ A, ∑ v ∈ B, F u v * ((∑ a ∈ S, p u a) * ∑ b ∈ S', p v b) := by
  rw [UnitGlobalMinCut.sum_comm4]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [sum_mul_sum, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun b _ => by ring

omit [DecidableEq V] in
/-- `Σ_{u,v} A(u,v) z_u (1 − z_v) = Σ_v d_v z_v − zᵀ A z`. -/
theorem sum_mul_one_sub (H : WeightedGraph V) (z : V → ℝ) :
    ∑ u, ∑ v, H.w u v * (z u * (1 - z v)) =
      ∑ u, H.degree u * z u - ∑ u, ∑ v, H.w u v * z u * z v := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [WeightedGraph.degree, sum_mul, ← sum_sub_distrib]
  exact sum_congr rfl fun v _ => by ring

omit [DecidableEq V] in
/-- The left-hand side of `eq:sim`: the sum over the edges `uv` (unordered pairs, half the
ordered double sum) of `w(u,v) (z_u + z_v − 2 z_u z_v)` is `Σ_{u,v} A(u,v) z_u (1 − z_v)`. -/
theorem sim_unordered (H : WeightedGraph V) (z : V → ℝ) :
    (∑ u, ∑ v, H.w u v * (z u + z v - 2 * z u * z v)) / 2 =
      ∑ u, ∑ v, H.w u v * (z u * (1 - z v)) := by
  have hswap : ∑ u, ∑ v, H.w u v * (z v * (1 - z u)) =
      ∑ u, ∑ v, H.w u v * (z u * (1 - z v)) := by
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [H.symm]
  have hsplit : ∑ u, ∑ v, H.w u v * (z u + z v - 2 * z u * z v) =
      ∑ u, ∑ v, H.w u v * (z u * (1 - z v)) + ∑ u, ∑ v, H.w u v * (z v * (1 - z u)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => by ring
  rw [hsplit, hswap]
  ring

/-- **Lemma 11** (`lem:middle`, `eq:sim`) for a diagonal pair: for every shore `T` of `Q_ii`,
with `z_v` the `p_v`-mass of `T` for `v` of type `i` (and `0` otherwise),
`c_{Q_ii}(T) = Σ_v d_v^{ii} z_v − zᵀ A_ii z`. -/
theorem cut_midDiag (hD : D.Valid G ℓ) (i : ℕ) (T : Finset V) :
    (midDiag G D i).cut T = ∑ v, pairDeg G D i i v * massDiag D i T v -
      ∑ u, ∑ v, (pairGraph G D i i).w u v * massDiag D i T u * massDiag D i T v := by
  unfold pairDeg
  rw [← sum_mul_one_sub, sum_pairGraph_diag]
  have h1 : (midDiag G D i).cut T = ∑ a ∈ T, ∑ b ∈ Tᶜ, midWeight G D i i a b := by
    unfold WeightedGraph.cut
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
    have hab : a ≠ b := by
      rintro rfl
      exact (mem_compl.mp hb) ha
    exact midDiag_w hD i hab
  rw [h1]
  unfold midWeight
  rw [sum_route_exchange]
  refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
  have hu' : D.type u = i := (mem_filter.mp hu).2
  have hv' : D.type v = i := (mem_filter.mp hv).2
  rw [massDiag, ite_eq_left hu', massDiag, ite_eq_left hv']
  by_cases hR : (G.subtract D.K).w u v = 0
  · rw [hR, zero_mul, zero_mul]
  · rw [sum_p_compl hD (one_le_type_right hD hR)]

theorem toLeft_compl (T : Finset (V ⊕ V)) : (Tᶜ).toLeft = (T.toLeft)ᶜ := by
  ext a; simp

theorem toRight_compl (T : Finset (V ⊕ V)) : (Tᶜ).toRight = (T.toRight)ᶜ := by
  ext b; simp

/-- The cut of `Q_ij` (`i < j`) at `T`: the weight from the left part of `T` to the right part of
its complement, plus the weight from the left part of the complement to the right part of `T`. -/
theorem cut_midOff_eq (hD : D.Valid G ℓ) (i j : ℕ) (T : Finset (V ⊕ V)) :
    (midOff G D i j).cut T =
      ∑ a ∈ T.toLeft, ∑ b ∈ (T.toRight)ᶜ, midWeight G D i j a b +
        ∑ a ∈ (T.toLeft)ᶜ, ∑ b ∈ T.toRight, midWeight G D i j a b := by
  unfold WeightedGraph.cut
  simp only [sum_sum_eq_sum_toLeft_add_sum_toRight, toLeft_compl, toRight_compl,
    midOff_w_inl_inl, midOff_w_inr_inr, midOff_w_inl_inr hD, midOff_w_inr_inl hD,
    sum_const_zero, zero_add, add_zero]
  rw [sum_comm (s := T.toRight)]

/-- **Lemma 11** (`lem:middle`, `eq:sim`) for a pair `i < j` (any `i ≠ j`): for every shore
`T ⊆ V ⊕ V` of `Q_ij`, with `z_v` the `p_v`-mass of the left part of `T` for `v` of type `i`, of
the right part for `v` of type `j` (and `0` otherwise),
`c_{Q_ij}(T) = Σ_v d_v^{ij} z_v − zᵀ A_ij z`. -/
theorem cut_midOff (hD : D.Valid G ℓ) {i j : ℕ} (hij : i ≠ j) (T : Finset (V ⊕ V)) :
    (midOff G D i j).cut T = ∑ v, pairDeg G D i j v * massOff D i j T v -
      ∑ u, ∑ v, (pairGraph G D i j).w u v * massOff D i j T u * massOff D i j T v := by
  unfold pairDeg
  rw [← sum_mul_one_sub, sum_pairGraph_off hij, cut_midOff_eq hD]
  unfold midWeight
  rw [sum_route_exchange, sum_route_exchange]
  have hzi : ∀ u ∈ typeSet D i, massOff D i j T u = ∑ a ∈ T.toLeft, D.p u a := fun u hu => by
    rw [massOff, ite_eq_left (mem_filter.mp hu).2]
  have hzj : ∀ v ∈ typeSet D j, massOff D i j T v = ∑ b ∈ T.toRight, D.p v b := fun v hv => by
    have hv' : D.type v = j := (mem_filter.mp hv).2
    rw [massOff, ite_eq_right (fun h => hij (h.symm.trans hv')), ite_eq_left hv']
  congr 1
  · refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
    rw [hzi u hu, hzj v hv]
    by_cases hR : (G.subtract D.K).w u v = 0
    · rw [hR, zero_mul, zero_mul]
    · rw [sum_p_compl hD (one_le_type_right hD hR)]
  · rw [sum_comm]
    refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
    rw [hzj u hu, hzi v hv, (G.subtract D.K).symm v u]
    by_cases hR : (G.subtract D.K).w u v = 0
    · rw [hR, zero_mul, zero_mul]
    · rw [sum_p_compl hD (one_le_type_right hD hR)]
      ring

/-- `eq:sim` with its left-hand side, diagonal pairs: `c_{Q_ii}(T)` is the sum over the edges
`uv ∈ R_ii` (unordered pairs: half the ordered double sum) of `w(u,v) (z_u + z_v − 2 z_u z_v)`. -/
theorem cut_midDiag_unordered (hD : D.Valid G ℓ) (i : ℕ) (T : Finset V) :
    (midDiag G D i).cut T = (∑ u, ∑ v, (pairGraph G D i i).w u v *
      (massDiag D i T u + massDiag D i T v - 2 * massDiag D i T u * massDiag D i T v)) / 2 := by
  rw [sim_unordered, sum_mul_one_sub, cut_midDiag hD]
  rfl

/-- `eq:sim` with its left-hand side, pairs `i ≠ j`. -/
theorem cut_midOff_unordered (hD : D.Valid G ℓ) {i j : ℕ} (hij : i ≠ j) (T : Finset (V ⊕ V)) :
    (midOff G D i j).cut T = (∑ u, ∑ v, (pairGraph G D i j).w u v *
      (massOff D i j T u + massOff D i j T v - 2 * massOff D i j T u * massOff D i j T v)) / 2 := by
  rw [sim_unordered, sum_mul_one_sub, cut_midOff hD hij]
  rfl

end Simulation

/-! ## Lemma 11: the programs -/

section Programs

variable {V : Type} [Fintype V] [DecidableEq V] {G : WeightedGraph V} {D : RouteData V}
  {ℓ : ℕ → ℝ}

theorem residualCross_cost (K : WeightedGraph V) (S T : Finset V) (o : Finset V → ℝ) :
    (Discovery.residualCross K S T).cost o = 3 := by
  simp [Discovery.residualCross]

omit [Fintype V] in
/-- The weight of `R_ij` between two sets in terms of the residual graph. -/
theorem pairGraph_cross [Fintype V] (i j : ℕ) (S T : Finset V) :
    (pairGraph G D i j).cross S T =
      if i = j then (G.subtract D.K).cross (S ∩ typeSet D i) (T ∩ typeSet D i)
      else (G.subtract D.K).cross (S ∩ typeSet D i) (T ∩ typeSet D j) +
        (G.subtract D.K).cross (S ∩ typeSet D j) (T ∩ typeSet D i) := by
  rw [WeightedGraph.cross_eq_sum_ite]
  split_ifs with hij
  · subst hij
    rw [WeightedGraph.cross_eq_sum_ite]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    simp only [pairGraph, TypePair, typeSet, mem_inter, mem_filter, mem_univ, true_and, or_self]
    split_ifs <;> simp_all
  · rw [WeightedGraph.cross_eq_sum_ite, WeightedGraph.cross_eq_sum_ite, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    simp only [pairGraph, TypePair, typeSet, mem_inter, mem_filter, mem_univ, true_and]
    by_cases h1 : D.type u = i
    · have h3 : D.type u ≠ j := fun h => hij (h1.symm.trans h)
      split_ifs <;> simp_all
    · split_ifs <;> simp_all

/-- `1_Xᵀ A_ij 1_Y`, the weight of `R_ij` between two possibly overlapping sets, from six cut
queries: for `i = j` by the overlap identity `eq:overlap` in `R_ii` with the degrees
`d = d^{ii}` known, and for `i ≠ j` from two disjoint residual rectangles (`V_i ∩ V_j = ∅`). -/
def bilinQuery (D : RouteData V) (d : V → ℝ) (i j : ℕ) (X Y : Finset V) :
    Comp (Finset V) ℝ ℝ :=
  if i = j then
    (Discovery.residualCross D.K (X ∩ Y ∩ typeSet D i) ((X ∪ Y)ᶜ ∩ typeSet D i)).bind fun a =>
      (Discovery.residualCross D.K (X \ Y ∩ typeSet D i) (Y \ X ∩ typeSet D i)).map fun b =>
        ∑ v ∈ X ∩ Y, d v - a + b
  else
    (Discovery.residualCross D.K (X ∩ typeSet D i) (Y ∩ typeSet D j)).bind fun a =>
      (Discovery.residualCross D.K (X ∩ typeSet D j) (Y ∩ typeSet D i)).map fun b => a + b

theorem bilinQuery_cost (D : RouteData V) (d : V → ℝ) (i j : ℕ) (X Y : Finset V)
    (o : Finset V → ℝ) : (bilinQuery D d i j X Y).cost o = 6 := by
  unfold bilinQuery
  split_ifs <;> simp [residualCross_cost]

theorem bilinQuery_eval (hD : D.Valid G ℓ) {d : V → ℝ} {i j : ℕ}
    (hd : ∀ v, d v = pairDeg G D i j v) (X Y : Finset V) :
    (bilinQuery D d i j X Y).eval G.cut = (pairGraph G D i j).cross X Y := by
  unfold bilinQuery
  split_ifs with hij
  · subst hij
    have h1 := Discovery.residualCross_spec G D.K hD.K_le
      (S := X ∩ Y ∩ typeSet D i) (T := (X ∪ Y)ᶜ ∩ typeSet D i)
      (by rw [Finset.disjoint_left]; intro x hx hx'; simp at hx hx'; tauto)
    have h2 := Discovery.residualCross_spec G D.K hD.K_le
      (S := X \ Y ∩ typeSet D i) (T := Y \ X ∩ typeSet D i)
      (by rw [Finset.disjoint_left]; intro x hx hx'; simp at hx hx'; tauto)
    simp only [eval_bind, eval_map, h1.1, h2.1]
    rw [Discovery.cross_overlap (pairGraph G D i i) X Y, pairGraph_cross, pairGraph_cross,
      ite_eq_left rfl, ite_eq_left rfl]
    simp only [hd, pairDeg]
  · have hdisj : ∀ S T : Finset V, ∀ k l : ℕ, k ≠ l →
        Disjoint (S ∩ typeSet D k) (T ∩ typeSet D l) := by
      intro S T k l hkl
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [typeSet, mem_inter, mem_filter, mem_univ, true_and] at hx hx'
      exact hkl (hx.2.symm.trans hx'.2)
    have h1 := Discovery.residualCross_spec G D.K hD.K_le (hdisj X Y i j hij)
    have h2 := Discovery.residualCross_spec G D.K hD.K_le (hdisj X Y j i (Ne.symm hij))
    simp only [eval_bind, eval_map, h1.1, h2.1]
    rw [pairGraph_cross, ite_eq_right hij]

/-- The vertices whose numerator has bit `b`. -/
def bitSet (num : V → ℕ) (b : ℕ) : Finset V := univ.filter fun v => (num v).testBit b

/-- `zᵀ A_ij z` for `z = num / den` with `num < 2^B`, as the combination
`Σ_{b, c < B} 2^b 2^c 1_{X_b}ᵀ A_ij 1_{X_c} / den²` of the `B²` bilinear sums of the bit sets
`X_b`. -/
def quadQuery (D : RouteData V) (d : V → ℝ) (i j : ℕ) (num : V → ℕ) (B den : ℕ) :
    Comp (Finset V) ℝ ℝ :=
  UnitGlobalMinCut.sumList (fun bc : ℕ × ℕ =>
      (bilinQuery D d i j (bitSet num bc.1) (bitSet num bc.2)).map
        fun x => x * ((2 : ℝ) ^ bc.1 * 2 ^ bc.2 / ((den : ℝ) * den)))
    (range B ×ˢ range B).toList

theorem quadQuery_cost (D : RouteData V) (d : V → ℝ) (i j : ℕ) (num : V → ℕ) (B den : ℕ)
    (o : Finset V → ℝ) : (quadQuery D d i j num B den).cost o = 6 * B ^ 2 := by
  simp only [quadQuery, UnitGlobalMinCut.sumList_cost, cost_map, bilinQuery_cost]
  rw [sum_map_toList, sum_const, card_product, card_range, smul_eq_mul]
  ring

theorem quadQuery_eval (hD : D.Valid G ℓ) {d : V → ℝ} {i j : ℕ}
    (hd : ∀ v, d v = pairDeg G D i j v) {num : V → ℕ} {B den : ℕ}
    (hnum : ∀ v, num v < 2 ^ B) :
    (quadQuery D d i j num B den).eval G.cut =
      ∑ u, ∑ v, (pairGraph G D i j).w u v * ((num u : ℝ) / den) * ((num v : ℝ) / den) := by
  simp only [quadQuery, UnitGlobalMinCut.sumList_eval, eval_map, bilinQuery_eval hD hd]
  rw [sum_map_toList, sum_product]
  simp only [WeightedGraph.cross_eq_sum_ite, sum_mul]
  rw [UnitGlobalMinCut.sum_comm4]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have hterm : ∀ b c, (if u ∈ bitSet num b ∧ v ∈ bitSet num c then
      (pairGraph G D i j).w u v else 0) * ((2 : ℝ) ^ b * 2 ^ c / ((den : ℝ) * den)) =
      (pairGraph G D i j).w u v / ((den : ℝ) * den) *
        ((if (num u).testBit b then (2 : ℝ) ^ b else 0) *
          (if (num v).testBit c then (2 : ℝ) ^ c else 0)) := by
    intro b c
    simp only [bitSet, mem_filter, mem_univ, true_and]
    split_ifs <;> simp_all
    all_goals ring
  simp_rw [hterm, ← mul_sum, ← sum_mul, ← nat_eq_sum_testBit _ _ (hnum u),
    ← nat_eq_sum_testBit _ _ (hnum v)]
  ring

/-- The numerator `⌊den · z_v⌋₊` of a mass. -/
def numer (den : ℕ) (z : V → ℝ) (v : V) : ℕ := ⌊(den : ℝ) * z v⌋₊

/-- The cut value `Σ_v d_v z_v − zᵀ A_ij z` (`eq:sim`) at the mass vector `z`, writing every
`den · z_v` in binary with `⌊log₂(2 den)⌋` bits, which include the bit of `den` itself. -/
def simCut (D : RouteData V) (d : V → ℝ) (i j : ℕ) (den : ℕ) (z : V → ℝ) :
    Comp (Finset V) ℝ ℝ :=
  (quadQuery D d i j (numer den z) (Nat.log 2 (2 * den)) den).map fun s => ∑ v, d v * z v - s

theorem simCut_cost (D : RouteData V) (d : V → ℝ) (i j den : ℕ) (z : V → ℝ)
    (o : Finset V → ℝ) : (simCut D d i j den z).cost o = 6 * Nat.log 2 (2 * den) ^ 2 := by
  rw [simCut, cost_map, quadQuery_cost]

omit [Fintype V] [DecidableEq V] in
/-- Every `k ≤ den` has at most `⌊log₂(2 den)⌋` binary digits. -/
theorem lt_two_pow_log {k den : ℕ} (hden : 0 < den) (hk : k ≤ den) :
    k < 2 ^ Nat.log 2 (2 * den) := by
  rw [mul_comm, Nat.log_mul_base (by norm_num) hden.ne']
  exact lt_of_le_of_lt hk (Nat.lt_pow_succ_log_self (by norm_num) den)

theorem simCut_eval (hD : D.Valid G ℓ) {d : V → ℝ} {i j : ℕ}
    (hd : ∀ v, d v = pairDeg G D i j v) {den : ℕ} (hden : 0 < den) {z : V → ℝ}
    (hz : ∀ v, ∃ k : ℕ, k ≤ den ∧ z v = k / den) :
    (simCut D d i j den z).eval G.cut =
      ∑ v, pairDeg G D i j v * z v - ∑ u, ∑ v, (pairGraph G D i j).w u v * z u * z v := by
  have hdenR : (den : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
  have hnum : ∀ v, numer den z v ≤ den ∧ ((numer den z v : ℕ) : ℝ) / den = z v := by
    intro v
    obtain ⟨k, hk, hzk⟩ := hz v
    have hk' : numer den z v = k := by
      rw [numer, hzk, mul_div_cancel₀ _ hdenR, Nat.floor_natCast]
    rw [hk', hzk]
    exact ⟨hk, rfl⟩
  have hnum' : ∀ v, ((numer den z v : ℕ) : ℝ) / den = z v := fun v => (hnum v).2
  simp only [simCut, eval_map, quadQuery_eval hD hd (fun v => lt_two_pow_log hden (hnum v).1),
    hnum', hd]

omit [DecidableEq V] in
/-- With the dyadic probabilities of Lemma 10, the `p_v`-mass of any set is `k / r` with
`k ≤ r`. -/
theorem sum_p_dyadic (hD : D.Valid G ℓ) {v : V} (hv : 1 ≤ D.type v) (S : Finset V) :
    ∃ k : ℕ, k ≤ D.r ∧ ∑ a ∈ S, D.p v a = k / D.r := by
  choose k hk using fun a => hD.dyadic v a hv
  have hr : (0 : ℝ) < D.r := by exact_mod_cast hD.r_pos
  have hsum : ∑ a ∈ S, D.p v a = ((∑ a ∈ S, k a : ℕ) : ℝ) / D.r := by
    rw [Nat.cast_sum, sum_div]
    exact sum_congr rfl fun a _ => hk a
  refine ⟨∑ a ∈ S, k a, ?_, hsum⟩
  have hle := sum_p_le_one hD hv S
  rw [hsum, div_le_one hr] at hle
  exact_mod_cast hle

/-- The common denominator is positive. -/
theorem denom_pos (hD : D.Valid G ℓ) (i j : ℕ) : 0 < denom D i j := by
  unfold denom
  split_ifs
  · exact one_pos
  · exact hD.r_pos

/-- `RouteData.Valid.point`: all types `1 ≤ i, j < h` use point masses. -/
theorem pointPair_of_lt (hD : D.Valid G ℓ) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hih : i < D.h)
    (hjh : j < D.h) : PointPair D i j := by
  intro v hv
  have hv1 : 1 ≤ D.type v := by rcases hv with h | h <;> omega
  have hvh : D.type v < D.h := by rcases hv with h | h <;> omega
  obtain ⟨a₀, ha₀⟩ := hD.point v hv1 hvh
  exact ⟨a₀, fun b => by rw [ha₀ b]; split_ifs <;> rfl⟩

/-- The `p_v`-mass of any set, for `v` of type `i` or `j`, is a multiple `k / den` of the
common denominator `den = denom D i j`, with `k ≤ den`: for point-mass types (in particular for
types below `h`) it is `0` or `1`, and otherwise it is a multiple of `1 / r`
(`RouteData.Valid.dyadic`). -/
theorem sum_p_denom (hD : D.Valid G ℓ) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) {v : V}
    (hv : D.type v = i ∨ D.type v = j) (S : Finset V) :
    ∃ k : ℕ, k ≤ denom D i j ∧ ∑ a ∈ S, D.p v a = k / denom D i j := by
  have hv1 : 1 ≤ D.type v := by rcases hv with h | h <;> omega
  unfold denom
  split_ifs with hh
  · have hP : PointPair D i j := hh.elim (fun h => pointPair_of_lt hD hi hj h.1 h.2) id
    obtain ⟨a₀, ha₀⟩ := hP v hv
    refine ⟨if a₀ ∈ S then 1 else 0, by split_ifs <;> norm_num, ?_⟩
    rw [sum_congr rfl fun a _ => ha₀ a, sum_ite_eq']
    split_ifs <;> simp
  · exact sum_p_dyadic hD hv1 S

theorem massDiag_denom (hD : D.Valid G ℓ) {i : ℕ} (hi : 1 ≤ i) (T : Finset V) (v : V) :
    ∃ k : ℕ, k ≤ denom D i i ∧ massDiag D i T v = k / denom D i i := by
  unfold massDiag
  split_ifs with hv
  · exact sum_p_denom hD hi hi (Or.inl hv) T
  · exact ⟨0, Nat.zero_le _, by simp⟩

theorem massOff_denom (hD : D.Valid G ℓ) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (T : Finset (V ⊕ V)) (v : V) :
    ∃ k : ℕ, k ≤ denom D i j ∧ massOff D i j T v = k / denom D i j := by
  unfold massOff
  split_ifs with hvi hvj
  · exact sum_p_denom hD hi hj (Or.inl hvi) _
  · exact sum_p_denom hD hi hj (Or.inr hvj) _
  · exact ⟨0, Nat.zero_le _, by simp⟩

theorem cost_denom_le (hD : D.Valid G ℓ) (i j : ℕ) :
    6 * Nat.log 2 (2 * denom D i j) ^ 2 ≤ 6 * Nat.log 2 (2 * D.r) ^ 2 := by
  unfold denom
  split_ifs
  · have hr := hD.r_pos
    have : Nat.log 2 (2 * 1) ≤ Nat.log 2 (2 * D.r) := Nat.log_mono_right (by omega)
    exact Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left this 2)
  · exact le_rfl

omit [Fintype V] in
/-- For types below `h` the denominator is `1` and the simulation costs `6 ⌊log₂ 2⌋² = 6`, for
arbitrary routing data. -/
theorem cost_denom_point {i j : ℕ} (hi : i < D.h) (hj : j < D.h) :
    6 * Nat.log 2 (2 * denom D i j) ^ 2 = 6 := by
  unfold denom
  rw [ite_eq_left (Or.inl ⟨hi, hj⟩)]
  decide

omit [Fintype V] in
/-- For point-mass types (`PointPair`, read off the learned distributions) the denominator is `1`
and the simulation costs `6 ⌊log₂ 2⌋² = 6`. -/
theorem cost_denom_pointPair {i j : ℕ} (h : PointPair D i j) :
    6 * Nat.log 2 (2 * denom D i j) ^ 2 = 6 := by
  unfold denom
  rw [ite_eq_left (Or.inr h)]
  decide

/-- The program of **Lemma 11** (`lem:middle`) for a diagonal pair: the cut value of `Q_ii` at
a shore `T ⊆ V`, from the routing data and the cached degrees `d = d^{ii}`. -/
def midDiagQuery (D : RouteData V) (d : V → ℝ) (i : ℕ) (T : Finset V) : Comp (Finset V) ℝ ℝ :=
  simCut D d i i (denom D i i) (massDiag D i T)

/-- The program of **Lemma 11** (`lem:middle`) for a pair `i < j`: the cut value of `Q_ij` at a
shore `T ⊆ V ⊕ V`, from the routing data and the cached degrees `d = d^{ij}`. -/
def midOffQuery (D : RouteData V) (d : V → ℝ) (i j : ℕ) (T : Finset (V ⊕ V)) :
    Comp (Finset V) ℝ ℝ :=
  simCut D d i j (denom D i j) (massOff D i j T)

theorem midDiagQuery_cost (D : RouteData V) (d : V → ℝ) (i : ℕ) (T : Finset V)
    (o : Finset V → ℝ) :
    (midDiagQuery D d i T).cost o = 6 * Nat.log 2 (2 * denom D i i) ^ 2 :=
  simCut_cost D d i i _ _ o

theorem midOffQuery_cost (D : RouteData V) (d : V → ℝ) (i j : ℕ) (T : Finset (V ⊕ V))
    (o : Finset V → ℝ) :
    (midOffQuery D d i j T).cost o = 6 * Nat.log 2 (2 * denom D i j) ^ 2 :=
  simCut_cost D d i j _ _ o

/-- **Lemma 11** (`lem:middle`), point masses, diagonal pairs: if every vertex of type `i` has a
point-mass distribution, then the simulator uses the denominator `1` (one bilinear sum) and every
cut of `Q_ii` costs exactly `6` queries, on every oracle. -/
theorem midDiagQuery_cost_point (D : RouteData V) (d : V → ℝ) {i : ℕ}
    (h : ∀ v, D.type v = i → ∃ a, ∀ b, D.p v b = if b = a then 1 else 0) (T : Finset V)
    (o : Finset V → ℝ) : (midDiagQuery D d i T).cost o = 6 := by
  rw [midDiagQuery_cost]
  exact cost_denom_pointPair fun v hv => h v (hv.elim id id)

/-- **Lemma 11** (`lem:middle`), point masses, pairs `i ≠ j`: if every vertex of type `i` or `j`
has a point-mass distribution, then the simulator uses the denominator `1` (one bilinear sum)
and every cut of `Q_ij` costs exactly `6` queries, on every oracle. -/
theorem midOffQuery_cost_point (D : RouteData V) (d : V → ℝ) {i j : ℕ}
    (h : ∀ v, (D.type v = i ∨ D.type v = j) → ∃ a, ∀ b, D.p v b = if b = a then 1 else 0)
    (T : Finset (V ⊕ V)) (o : Finset V → ℝ) : (midOffQuery D d i j T).cost o = 6 := by
  rw [midOffQuery_cost]
  exact cost_denom_pointPair h

/-- **Lemma 11** (`lem:middle`), diagonal pairs `1 ≤ i`: on the honest oracle `G.cut`, with the
cached degrees `d = d^{ii}`, `midDiagQuery` returns the cut value of `Q_ii` at `T`, with at most
`6 ⌊log₂(2r)⌋²` queries, and with exactly `6` queries when `i < h` (`cost_denom_point`; more
generally whenever type `i` uses point masses, `midDiagQuery_cost_point`). -/
theorem midDiagQuery_spec (hD : D.Valid G ℓ) {i : ℕ} (hi : 1 ≤ i) {d : V → ℝ}
    (hd : ∀ v, d v = pairDeg G D i i v) (T : Finset V) :
    (midDiagQuery D d i T).eval G.cut = (midDiag G D i).cut T ∧
      (midDiagQuery D d i T).cost G.cut ≤ 6 * Nat.log 2 (2 * D.r) ^ 2 ∧
      (i < D.h → (midDiagQuery D d i T).cost G.cut = 6) := by
  refine ⟨?_, ?_, fun hih => ?_⟩
  · rw [midDiagQuery, simCut_eval hD hd (denom_pos hD i i) (massDiag_denom hD hi T),
      cut_midDiag hD]
  · rw [midDiagQuery_cost]
    exact cost_denom_le hD i i
  · rw [midDiagQuery_cost]
    exact cost_denom_point hih hih

/-- **Lemma 11** (`lem:middle`), pairs `1 ≤ i < j`: on the honest oracle `G.cut`, with the cached
degrees `d = d^{ij}`, `midOffQuery` returns the cut value of `Q_ij` at `T ⊆ V ⊕ V`, with at most
`6 ⌊log₂(2r)⌋²` queries, and with exactly `6` queries when `j < h` (`cost_denom_point`; more
generally whenever both types use point masses, `midOffQuery_cost_point`). -/
theorem midOffQuery_spec (hD : D.Valid G ℓ) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) {d : V → ℝ}
    (hd : ∀ v, d v = pairDeg G D i j v) (T : Finset (V ⊕ V)) :
    (midOffQuery D d i j T).eval G.cut = (midOff G D i j).cut T ∧
      (midOffQuery D d i j T).cost G.cut ≤ 6 * Nat.log 2 (2 * D.r) ^ 2 ∧
      (j < D.h → (midOffQuery D d i j T).cost G.cut = 6) := by
  refine ⟨?_, ?_, fun hjh => ?_⟩
  · rw [midOffQuery, simCut_eval hD hd (denom_pos hD i j)
      (massOff_denom hD hi (by omega) T), cut_midOff hD (by omega)]
  · rw [midOffQuery_cost]
    exact cost_denom_le hD i j
  · rw [midOffQuery_cost]
    exact cost_denom_point (by omega) hjh

/-- Simulating a cut-query program on `Q_ii` (`Search.Comp.subst`, `lem:middle`): it returns what
it returns on the honest oracle of `Q_ii`, with at most `6 ⌊log₂(2r)⌋²` queries to `G` per
simulated query, and with `6` per simulated query when `i < h`. -/
theorem midDiag_simulate (hD : D.Valid G ℓ) {i : ℕ} (hi : 1 ≤ i) {d : V → ℝ}
    (hd : ∀ v, d v = pairDeg G D i i v) {β : Type} (c : Comp (Finset V) ℝ β) :
    (c.subst (midDiagQuery D d i)).eval G.cut = c.eval (midDiag G D i).cut ∧
      (c.subst (midDiagQuery D d i)).cost G.cut ≤
        6 * Nat.log 2 (2 * D.r) ^ 2 * c.cost (midDiag G D i).cut ∧
      (i < D.h → (c.subst (midDiagQuery D d i)).cost G.cut ≤ 6 * c.cost (midDiag G D i).cut) := by
  have h := fun T => (midDiagQuery_spec hD hi hd T).1
  refine ⟨eval_subst _ _ _ h c, cost_subst_le _ _ _ h (fun T => (midDiagQuery_spec hD hi hd T).2.1) c,
    fun hih => cost_subst_le _ _ _ h (fun T => ((midDiagQuery_spec hD hi hd T).2.2 hih).le) c⟩

/-- Simulating a cut-query program on `Q_ij`, `1 ≤ i < j` (`Search.Comp.subst`, `lem:middle`):
it returns what it returns on the honest oracle of `Q_ij`, with at most `6 ⌊log₂(2r)⌋²` queries to
`G` per simulated query, and with `6` per simulated query when `j < h`. -/
theorem midOff_simulate (hD : D.Valid G ℓ) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) {d : V → ℝ}
    (hd : ∀ v, d v = pairDeg G D i j v) {β : Type} (c : Comp (Finset (V ⊕ V)) ℝ β) :
    (c.subst (midOffQuery D d i j)).eval G.cut = c.eval (midOff G D i j).cut ∧
      (c.subst (midOffQuery D d i j)).cost G.cut ≤
        6 * Nat.log 2 (2 * D.r) ^ 2 * c.cost (midOff G D i j).cut ∧
      (j < D.h →
        (c.subst (midOffQuery D d i j)).cost G.cut ≤ 6 * c.cost (midOff G D i j).cut) := by
  have h := fun T => (midOffQuery_spec hD hi hij hd T).1
  refine ⟨eval_subst _ _ _ h c,
    cost_subst_le _ _ _ h (fun T => (midOffQuery_spec hD hi hij hd T).2.1) c,
    fun hjh => cost_subst_le _ _ _ h (fun T => ((midOffQuery_spec hD hi hij hd T).2.2 hjh).le) c⟩

/-! ### The degrees `d_v^{ij}` -/

/-- The row sum `w_R(v, V_s ∖ {v})` of `v` into the type set `V_s`: one residual rectangle,
three queries. -/
def rowQuery (D : RouteData V) (v : V) (s : ℕ) : Comp (Finset V) ℝ ℝ :=
  Discovery.residualCross D.K {v} ((typeSet D s).erase v)

/-- The typed vertices. -/
def typedSet (D : RouteData V) : Finset V := univ.filter fun v => 1 ≤ D.type v

/-- The row sums to compute: every typed vertex against every type `1, …, h`. -/
def rowList (D : RouteData V) : List (V × ℕ) := (typedSet D ×ˢ Icc 1 D.h).toList

/-- All row sums of the typed vertices into the type sets (`0` at the pairs not listed). -/
def rowSumsQuery (D : RouteData V) : Comp (Finset V) ℝ (V → ℕ → ℝ) :=
  (tabulate (fun vs : V × ℕ => rowQuery D vs.1 vs.2) (rowList D)).map
    fun tab v s => (tab (v, s)).getD 0

/-- The degree `d_v^{ij}` read off the row sums: the row sum of `v` into the type set of the
other type of the pair. -/
def degOf (D : RouteData V) (row : V → ℕ → ℝ) (i j : ℕ) (v : V) : ℝ :=
  if D.type v = i then row v j else if D.type v = j then row v i else 0

/-- The type-restricted degrees `d_v^{ij}` of all pairs, from the row sums. -/
def degreesQuery (D : RouteData V) : Comp (Finset V) ℝ (ℕ → ℕ → V → ℝ) :=
  (rowSumsQuery D).map (degOf D)

/-- `d_v^{ij}` is the row sum of `v` into the type set of the other type of the pair. -/
theorem pairDeg_eq_row (i j : ℕ) (v : V) :
    pairDeg G D i j v =
      if D.type v = i then (G.subtract D.K).cross {v} ((typeSet D j).erase v)
      else if D.type v = j then (G.subtract D.K).cross {v} ((typeSet D i).erase v) else 0 := by
  have hrow : ∀ s, (G.subtract D.K).cross {v} ((typeSet D s).erase v) =
      ∑ u, if D.type u = s then (G.subtract D.K).w v u else 0 := by
    intro s
    rw [WeightedGraph.cross, sum_singleton, sum_erase _ ((G.subtract D.K).diag v), typeSet,
      sum_filter]
  unfold pairDeg WeightedGraph.degree
  split_ifs with h1 h2
  · rw [hrow]
    refine sum_congr rfl fun u _ => ?_
    have hiff : TypePair D i j v u ↔ D.type u = j := by
      unfold TypePair
      constructor
      · rintro (h | h)
        · exact h.2
        · rw [← h.1, h1, h.2]
      · intro h
        exact Or.inl ⟨h1, h⟩
    change (if TypePair D i j v u then _ else _) = _
    by_cases hu : D.type u = j
    · rw [ite_eq_left (hiff.mpr hu), ite_eq_left hu]
    · rw [ite_eq_right (fun h => hu (hiff.mp h)), ite_eq_right hu]
  · rw [hrow]
    refine sum_congr rfl fun u _ => ?_
    have hiff : TypePair D i j v u ↔ D.type u = i := by
      unfold TypePair
      constructor
      · rintro (h | h)
        · exact absurd h.1 h1
        · exact h.2
      · intro h
        exact Or.inr ⟨h2, h⟩
    change (if TypePair D i j v u then _ else _) = _
    by_cases hu : D.type u = i
    · rw [ite_eq_left (hiff.mpr hu), ite_eq_left hu]
    · rw [ite_eq_right (fun h => hu (hiff.mp h)), ite_eq_right hu]
  · refine sum_eq_zero fun u _ => ?_
    have : ¬ TypePair D i j v u := by
      unfold TypePair
      rintro (h | h)
      · exact h1 h.1
      · exact h2 h.1
    exact ite_eq_right this

/-- The degree program computes every `d_v^{ij}`, `1 ≤ i, j ≤ h`, on the honest oracle. -/
theorem degreesQuery_eval (hD : D.Valid G ℓ) {i j : ℕ} (hi : 1 ≤ i) (hih : i ≤ D.h)
    (hj : 1 ≤ j) (hjh : j ≤ D.h) (v : V) :
    (degreesQuery D).eval G.cut i j v = pairDeg G D i j v := by
  have hrow : ∀ s, 1 ≤ s → s ≤ D.h → 1 ≤ D.type v →
      (rowSumsQuery D).eval G.cut v s = (G.subtract D.K).cross {v} ((typeSet D s).erase v) := by
    intro s hs1 hs2 hv
    simp only [rowSumsQuery, eval_map, eval_tabulate]
    have hmem : (v, s) ∈ rowList D := by
      simp [rowList, typedSet, hv, hs1, hs2]
    rw [ite_eq_left hmem, Option.getD_some]
    exact (Discovery.residualCross_spec G D.K hD.K_le
      (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase v _))).1
  simp only [degreesQuery, eval_map]
  rw [pairDeg_eq_row]
  unfold degOf
  split_ifs with h1 h2
  · exact hrow j hj hjh (h1 ▸ hi)
  · exact hrow i hi hih (h2 ▸ hj)
  · rfl

/-- The degree program uses at most `3 n h` queries on every oracle. -/
theorem degreesQuery_cost (D : RouteData V) (o : Finset V → ℝ) :
    (degreesQuery D).cost o ≤ 3 * Fintype.card V * D.h := by
  simp only [degreesQuery, rowSumsQuery, cost_map]
  refine (cost_tabulate_le o (fun vs : V × ℕ => rowQuery D vs.1 vs.2) (rowList D) (c := 3)
    (fun b _ => (residualCross_cost _ _ _ o).le)).trans ?_
  rw [rowList, length_toList, card_product, Nat.card_Icc, Nat.add_sub_cancel]
  have : (typedSet D).card ≤ Fintype.card V := card_le_univ _
  calc 3 * ((typedSet D).card * D.h) ≤ 3 * (Fintype.card V * D.h) :=
        Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right D.h this)
    _ = 3 * Fintype.card V * D.h := by ring

/-- The degree program has `O(n h²)` queries, as in the paper (in fact `3 n h`). -/
theorem degreesQuery_spec (hD : D.Valid G ℓ) :
    (∀ i j, 1 ≤ i → i ≤ D.h → 1 ≤ j → j ≤ D.h → ∀ v,
      (degreesQuery D).eval G.cut i j v = pairDeg G D i j v) ∧
      (degreesQuery D).cost G.cut ≤ 3 * Fintype.card V * D.h ^ 2 := by
  refine ⟨fun i j hi hih hj hjh v => degreesQuery_eval hD hi hih hj hjh v, ?_⟩
  refine (degreesQuery_cost D G.cut).trans ?_
  have h1 : 1 ≤ D.h := hD.one_le_h
  calc 3 * Fintype.card V * D.h = 3 * Fintype.card V * D.h * 1 := by ring
    _ ≤ 3 * Fintype.card V * D.h * D.h := Nat.mul_le_mul_left _ h1
    _ = 3 * Fintype.card V * D.h ^ 2 := by ring

end Programs

end

end CutQueryComplexity.DeterministicSparsifier.Routing
