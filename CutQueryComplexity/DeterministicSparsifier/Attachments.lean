import CutQueryComplexity.DeterministicSparsifier.Rows

/-! # Attachments (det-sparsifier.tex, Section 4.3, Lemma 10)

The attachment construction gives every vertex a distribution over representatives, chosen in
`h` rounds, from the parameters `h ≥ 1`, integers `s₁, …, s_h ≥ 2` (`s i`), a power of two `r`,
and public covering lists `lists s U` (Lemma 9, `CoverProvider`; their existence is proved
elsewhere, and everything here is parametric in them). Write `P_i = s₁ ⋯ s_i` (`prodS s i`),
`n = |V|` and `L = ⌈log₂(2n)⌉` (`logLen n`).

* **Peeling** (`peelAll`): Lemma 8 with `s = s₁` on the row of every vertex; `K` (`Kgraph`) is
  the explicit graph of all removed entries, each counted once; `ω_v = resRow G v F_v` (`omega`)
  is the row of `v` after subtracting only the entries `F_v` removed in its own row, and `μ_v`
  its mass (`Peeled.rem`, `mu_eq`). The residual graph `R = G − K` has `d^R_v ≤ μ_v`
  (`degree_subtract_le`). A subset sum of `ω_v` is one rectangle (`Rows.onRow`).
* **Rounds** (`roundProg`, `rounds`): every vertex with `μ_v > 0` starts active with parent set
  `V` (`initStatus`). In round `i`, each active row is queried on every set of the public list
  of its parent (`tableFor`), and Lemma 9's greedy choice is made separately inside each parent
  set (`assign`), on the normalized restriction of `ω_v` to the parent. In round one, a positive
  row that removed `s₁` entries (`IsExc`) uses the uniform measure on those entries instead and
  attaches with probability one to a removed neighbour in its chosen set `Z_v^1` (type 1). At
  depth `i < h` a row searches `Z_v^i` for an entry heavier than `T_v^i / s_{i+1}`, splitting only
  nodes above this threshold (`Rows.heavy`); a successful row becomes type `i` and attaches with
  probability one to the heavy entry found; the others stay active with parent `Z_v^i`.
* **The last round**: at depth `h`, `Rows.select` pads `Z_v^h` to a power of two, keeps a heavier
  half until at most `r` candidates remain, reads their weights and assigns `r` slots within the
  capacities `⌊2 r w_a / T⌋`; these rows are type `h`.

The round records are kept in the output (`Out`): `Out.status i` are the statuses at the start
of round `i`, `Out.Z i v = Z_v^i`, `Out.T i v = T_v^i`, `Out.pool i = C_i`.

`attach_spec` is **Lemma 10** (`lem:attach`): on the honest oracle, the routing data
`Out.toRouteData` is valid (`RouteData.Valid`) with the loads `ell` of `eq:load`, the bounds
`eq:pools` hold (`Bounds`), and the construction uses at most
`(3 Ccov + 9) n (L Σ_{i ≤ h} s_i + r + L)` cut queries.

Remarks on the formalization.
* `C_i` (`Out.pool i`) is the union of the subsets chosen in round `i` that were assigned to
  rows. The formal greedy (`Rows.greedy`) runs exactly `L` rounds; on the honest oracle each
  choice made while rows are unassigned assigns at least one of them, and later choices assign
  none, so this is the paper's `C_i`.
* Ties and "label order" use the public order of `Finset.toList`: the exception attaches to the
  first removed entry of `Z_v^1`, a depth test to the first heavy entry of `Z_v^i`, and the last
  round fills slots in the order of the candidates.
* An active row without a chosen subset (impossible on the honest oracle) becomes idle, so the
  program is total on every oracle; `K` is a well-formed graph on every oracle (clamped values).
* The load is proved in the stronger form `μ_v p_v(a) ≤ ℓ_{type v} w_G(v, a)` (`AttInv`), and
  `d^R_v ≤ μ_v` gives `eq:load`. `ell h s r n i` equals `ℓ_h` for every `i ≥ h`.
-/

set_option autoImplicit false

namespace CutQueryComplexity.DeterministicSparsifier.Attach

open Search Search.Comp WeightedGraph Finset Rows

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `P_i = s₁ ⋯ s_i` (det-sparsifier.tex, Section 4.3). -/
def prodS (s : ℕ → ℕ) (i : ℕ) : ℕ := ∏ k ∈ Finset.range i, s (k + 1)

/-- The load bounds `ℓ_i` of `eq:load`: `ℓ_i = 2^i P_i s_{i+1}` for `i < h` and
`ℓ_h = 4 · 2^h max{P_h, 5^h n / r}`. -/
def ell (h : ℕ) (s : ℕ → ℕ) (r n : ℕ) (i : ℕ) : ℝ :=
  if i < h then 2 ^ i * (prodS s i : ℝ) * s (i + 1)
  else 4 * 2 ^ h * max (prodS s h : ℝ) (5 ^ h * n / r)

/-- The parameters of the construction: the depth `h`, the integers `s i`, the power of two
`r`, and the public covering lists. -/
structure Params (V : Type) where
  h : ℕ
  s : ℕ → ℕ
  r : ℕ
  lists : ℕ → Finset V → List (Finset V)

/-- The status of a row between rounds: without residual mass (`idle`), active with its parent
set and the parent's known mass, or attached with its type and distribution. -/
inductive Status (V : Type) where
  | idle : Status V
  | active (U : Finset V) (m : ℝ) : Status V
  | done (ty : ℕ) (p : V → ℝ) : Status V

/-- The parent set of an active row. -/
def Status.parent : Status V → Option (Finset V)
  | .active U _ => some U
  | _ => none

/-- The known parent mass of an active row. -/
def Status.mass : Status V → ℝ
  | .active _ m => m
  | _ => 0

/-! ## The program -/

/-- Peeling the row of `v` (Lemma 8 with `s = s₁`): its total, then `peel`; each subset sum is
a rectangle. -/
def peelRow (s₁ : ℕ) (v : V) : Comp (Finset V) ℝ (Peeled V) :=
  onRow v ∅ ((ask (univ.erase v)).bind fun m => peel s₁ (univ.erase v).toList m)

/-- Peeling every row. -/
def peelAll (s₁ : ℕ) : Comp (Finset V) ℝ (V → Peeled V) :=
  forFun (peelRow s₁) (fun _ => ⟨∅, fun _ => 0, 0⟩) univ.toList

/-- The learned value of the entry `(u, v)` in the row of `u`, if removed there (clamped). -/
def kval (pe : V → Peeled V) (u v : V) : ℝ :=
  if v ∈ (pe u).out ∧ u ≠ v then max 0 ((pe u).val v) else 0

/-- The explicit graph `K` of all removed entries, each counted once. -/
def Kgraph (pe : V → Peeled V) : WeightedGraph V where
  w u v := max (kval pe u v) (kval pe v u)
  symm _ _ := max_comm _ _
  nonneg u v := le_max_of_le_left (by unfold kval; split_ifs <;> simp)
  diag v := by simp [kval]

/-- The uniform measure on `F`. -/
def unif (F : Finset V) (u : V) : ℝ := if u ∈ F then 1 / F.card else 0

/-- The point mass at `a`. -/
def point (a b : V) : ℝ := if b = a then 1 else 0

/-- The round-one exception: a row that removed `s₁` entries. -/
def IsExc (P : Params V) (pe : V → Peeled V) (i : ℕ) (v : V) : Prop :=
  i = 1 ∧ (pe v).out.card = P.s 1

instance (P : Params V) (pe : V → Peeled V) (i : ℕ) (v : V) : Decidable (IsExc P pe i v) := by
  unfold IsExc; infer_instance

/-- The queries of round `i` for the row of `v`: its subset sums on every set of the public
list of its parent (none for an exception, which uses the uniform measure). -/
def tableFor (P : Params V) (pe : V → Peeled V) (i : ℕ) (st : V → Status V) (v : V) :
    Comp (Finset V) ℝ (Finset V → ℝ) :=
  match st v with
  | .active U _ => if IsExc P pe i v then .pure fun _ => 0
      else onRow v (pe v).out (table (P.lists (P.s i) U))
  | _ => .pure fun _ => 0

/-- Whether the row of `v` qualifies for `Z` in round `i`: its normalized restriction puts mass
at least `1/(2 s_i)` on `Z`. -/
def qual (P : Params V) (pe : V → Peeled V) (i : ℕ) (st : V → Status V)
    (tab : V → Finset V → ℝ) (v : V) (Z : Finset V) : Bool :=
  match st v with
  | .active _ m => if IsExc P pe i v then decide (1 / (2 * P.s i : ℝ) ≤ ∑ u ∈ Z, unif (pe v).out u)
      else decide (1 / (2 * P.s i : ℝ) ≤ tab v Z / m)
  | _ => false

/-- The active rows assigned to the parent set `U`. -/
def rowsOf (st : V → Status V) (U : Finset V) : Finset V :=
  univ.filter fun v => (st v).parent = some U

/-- The chosen subset `Z_v^i` of an active row: Lemma 9's greedy choice inside its parent. -/
def assign (P : Params V) (pe : V → Peeled V) (i : ℕ) (st : V → Status V)
    (tab : V → Finset V → ℝ) (v : V) : Option (Finset V) :=
  match st v with
  | .active U _ => greedy (P.lists (P.s i) U) (qual P pe i st tab) (logLen (Fintype.card V))
      (rowsOf st U) v
  | _ => none

/-- The rest of round `i` for the row of `v`: the exception attaches to a removed neighbour in
`Z_v^1`; at depth `i < h` the depth test; at depth `h` the last round. -/
def stepFor (P : Params V) (pe : V → Peeled V) (i : ℕ) (st : V → Status V)
    (tab : V → Finset V → ℝ) (v : V) : Comp (Finset V) ℝ (Status V) :=
  match st v with
  | .active _ _ =>
    match assign P pe i st tab v with
    | some Z =>
      if IsExc P pe i v then .pure (.done 1 (point ((Z ∩ (pe v).out).toList.headD v)))
      else if i < P.h then
        (onRow v (pe v).out (heavy (tab v Z / P.s (i + 1)) Z.toList (tab v Z))).map fun
          | some a => .done i (point a)
          | none => .active Z (tab v Z)
      else (onRow v (pe v).out (select P.r Z (tab v Z))).map fun p => .done i p
    | none => .pure .idle
  | .idle => .pure .idle
  | .done ty p => .pure (.done ty p)

/-- The record of one round: the queried tables, the chosen subsets, and the next statuses. -/
structure RoundOut (V : Type) where
  tab : V → Finset V → ℝ
  Z : V → Option (Finset V)
  next : V → Status V

/-- The empty record. -/
def RoundOut.empty : RoundOut V := ⟨fun _ _ => 0, fun _ => none, fun _ => .idle⟩

/-- Round `i` from the statuses `st`. -/
def roundProg (P : Params V) (pe : V → Peeled V) (i : ℕ) (st : V → Status V) :
    Comp (Finset V) ℝ (RoundOut V) :=
  (forFun (tableFor P pe i st) (fun _ _ => 0) univ.toList).bind fun tab =>
    (forFun (stepFor P pe i st tab) (fun _ => .idle) univ.toList).map fun nx =>
      ⟨tab, assign P pe i st tab, nx⟩

/-- Every vertex with `μ_v > 0` starts active with parent set `V`. -/
def initStatus (pe : V → Peeled V) (v : V) : Status V :=
  if 0 < (pe v).rem then .active univ (pe v).rem else .idle

/-- The statuses at the start of round `i`, from the records of the earlier rounds. -/
def before (pe : V → Peeled V) (H : ℕ → RoundOut V) (i : ℕ) : V → Status V :=
  if i ≤ 1 then initStatus pe else (H (i - 1)).next

/-- Rounds `1, …, k`, recorded at their indices. -/
def rounds (P : Params V) (pe : V → Peeled V) : ℕ → Comp (Finset V) ℝ (ℕ → RoundOut V)
  | 0 => .pure fun _ => RoundOut.empty
  | k + 1 => (rounds P pe k).bind fun H =>
      (roundProg P pe (k + 1) (before pe H (k + 1))).map fun ro => Function.update H (k + 1) ro

/-- The output of the construction: the peeled rows, the round records, and `h`, `r`. -/
structure Out (V : Type) where
  pe : V → Peeled V
  H : ℕ → RoundOut V
  h : ℕ
  r : ℕ

/-- **The attachment construction** of det-sparsifier.tex, Section 4.3. -/
def attach (P : Params V) : Comp (Finset V) ℝ (Out V) :=
  (peelAll (P.s 1)).bind fun pe => (rounds P pe P.h).map fun H => ⟨pe, H, P.h, P.r⟩

namespace Out

/-- The explicit graph `K` of all removed entries. -/
def K (o : Out V) : WeightedGraph V := Kgraph o.pe

/-- The residual mass `μ_v`. -/
def μ (o : Out V) (v : V) : ℝ := (o.pe v).rem

/-- The statuses at the start of round `i`. -/
def status (o : Out V) (i : ℕ) : V → Status V := before o.pe o.H i

/-- The final statuses. -/
def final (o : Out V) : V → Status V := o.status (o.h + 1)

/-- The type of a vertex (`0` without attachment). -/
def type (o : Out V) (v : V) : ℕ :=
  match o.final v with
  | .done ty _ => ty
  | _ => 0

/-- The representative distribution of a vertex (zero without attachment). -/
def p (o : Out V) (v : V) : V → ℝ :=
  match o.final v with
  | .done _ q => q
  | _ => fun _ => 0

/-- The pool `C_i`: the union of the subsets chosen in round `i` and assigned to rows (on the
honest oracle, all subsets chosen in round `i`). -/
def pool (o : Out V) (i : ℕ) : Finset V := univ.biUnion fun v => ((o.H i).Z v).getD ∅

/-- The chosen subset `Z_v^i`. -/
def Z (o : Out V) (i : ℕ) (v : V) : Option (Finset V) := (o.H i).Z v

/-- The mass `T_v^i = ω_v(Z_v^i)` read in round `i`, as stored in the round's table. A first-round
exception (a row that removed `s₁` entries and attaches to a removed neighbour) skips this query: its
stored value, and so `T`, is `0` even when `ω_v(Z_v^1) > 0`. `Bounds.row` states `T = ω_v(Z)` only
for rows that are not exceptions. -/
def T (o : Out V) (i : ℕ) (v : V) : ℝ := ((o.H i).Z v).elim 0 fun Z => (o.H i).tab v Z

/-- The routing data of Lemma 10. -/
def toRouteData (o : Out V) : RouteData V := ⟨o.K, o.h, o.type, o.p, o.pool, o.r⟩

end Out

/-! ## Evaluation and cost of the program -/

section Eval

variable (o : Finset V → ℝ)

/-- `forFun` over all vertices returns every answer. -/
theorem eval_forFun_univ {β : Type} (f : V → Comp (Finset V) ℝ β) (d : V → β) :
    (forFun f d univ.toList).eval o = fun v => (f v).eval o := by
  rw [eval_forFun]; funext v; simp

/-- `forFun` over all vertices costs the sum of the costs. -/
theorem cost_forFun_univ {β : Type} (f : V → Comp (Finset V) ℝ β) (d : V → β) :
    (forFun f d univ.toList).cost o = ∑ v, (f v).cost o := by
  rw [cost_forFun, Finset.sum_map_toList]

/-- The honest tables of round `i`. -/
def tabOf (P : Params V) (pe : V → Peeled V) (i : ℕ) (st : V → Status V) :
    V → Finset V → ℝ :=
  fun v => (tableFor P pe i st v).eval o

/-- The record of round `i`. -/
theorem roundProg_eval (P : Params V) (pe : V → Peeled V) (i : ℕ) (st : V → Status V) :
    (roundProg P pe i st).eval o = ⟨tabOf o P pe i st, assign P pe i st (tabOf o P pe i st),
      fun v => (stepFor P pe i st (tabOf o P pe i st) v).eval o⟩ := by
  simp only [roundProg, eval_bind, eval_map, eval_forFun_univ]
  rfl

/-- The cost of round `i`: the tables and the rest of the round, per row. -/
theorem roundProg_cost (P : Params V) (pe : V → Peeled V) (i : ℕ) (st : V → Status V) :
    (roundProg P pe i st).cost o = ∑ v, (tableFor P pe i st v).cost o +
      ∑ v, (stepFor P pe i st (tabOf o P pe i st) v).cost o := by
  simp only [roundProg, cost_bind, cost_map, cost_forFun_univ, eval_forFun_univ]
  rfl

/-- The records after `k + 1` rounds. -/
theorem rounds_eval_succ (P : Params V) (pe : V → Peeled V) (k : ℕ) :
    (rounds P pe (k + 1)).eval o = Function.update ((rounds P pe k).eval o) (k + 1)
      ((roundProg P pe (k + 1) (before pe ((rounds P pe k).eval o) (k + 1))).eval o) := by
  simp only [rounds, eval_bind, eval_map]

/-- The cost of `k + 1` rounds. -/
theorem rounds_cost_succ (P : Params V) (pe : V → Peeled V) (k : ℕ) :
    (rounds P pe (k + 1)).cost o = (rounds P pe k).cost o +
      (roundProg P pe (k + 1) (before pe ((rounds P pe k).eval o) (k + 1))).cost o := by
  simp only [rounds, cost_bind, cost_map]

/-- Later rounds do not change earlier records. -/
theorem rounds_eval_stable (P : Params V) (pe : V → Peeled V) :
    ∀ k j : ℕ, j ≤ k → (rounds P pe k).eval o j = (rounds P pe (k + 1)).eval o j := by
  intro k j hj
  rw [rounds_eval_succ, Function.update_of_ne (by omega)]

/-- Later rounds do not change earlier records. -/
theorem rounds_eval_stable' (P : Params V) (pe : V → Peeled V) (k : ℕ) :
    ∀ m j : ℕ, j ≤ k → (rounds P pe k).eval o j = (rounds P pe (k + m)).eval o j
  | 0, j, _ => rfl
  | m + 1, j, hj => by
      rw [rounds_eval_stable' P pe k m j hj, rounds_eval_stable o P pe (k + m) j (by omega)]
      rfl

omit [DecidableEq V] in
/-- The statuses before round `i` depend only on the record of round `i − 1`. -/
theorem before_stable (pe : V → Peeled V) (H H' : ℕ → RoundOut V) (i : ℕ)
    (h : H (i - 1) = H' (i - 1)) : before pe H i = before pe H' i := by
  unfold before; split_ifs <;> simp [h]

end Eval

/-! ## Facts about the parameters -/

/-- `P_{i+1} = P_i s_{i+1}`. -/
theorem prodS_succ (s : ℕ → ℕ) (i : ℕ) : prodS s (i + 1) = prodS s i * s (i + 1) := by
  simp [prodS, Finset.prod_range_succ]

/-- `P_i > 0` when `s_1, …, s_i ≥ 1`. -/
theorem prodS_pos {s : ℕ → ℕ} {i : ℕ} (hs : ∀ k, 1 ≤ k → k ≤ i → 1 ≤ s k) : 0 < prodS s i := by
  unfold prodS
  exact Finset.prod_pos fun k hk => by
    have := hs (k + 1) (by omega) (by simp at hk; omega); omega

/-- The loads are nonnegative. -/
theorem ell_nonneg (h : ℕ) (s : ℕ → ℕ) (r n i : ℕ) : 0 ≤ ell h s r n i := by
  unfold ell; split_ifs <;> positivity

/-! ## The honest analysis -/

/-- The hypotheses of Lemma 10: public covering lists for `n = |V|` (Lemma 9), `h ≥ 1`,
`s_i ≥ 2` for `1 ≤ i ≤ h`, and `r` a power of two. -/
structure Hyp (P : Params V) (Ccov : ℕ) : Prop where
  prov : CoverProvider Ccov (Fintype.card V) P.lists
  one_le_h : 1 ≤ P.h
  two_le_s : ∀ i, 1 ≤ i → i ≤ P.h → 2 ≤ P.s i
  r_pow : ∃ j, P.r = 2 ^ j

variable (G : WeightedGraph V) (P : Params V) (pe : V → Peeled V)

/-- The residual row `ω_v`: the row of `v` after subtracting the entries removed in it. -/
def omega (v : V) : V → ℝ := resRow G v (pe v).out

/-- The parent sets of the active rows. -/
def parentsOf (st : V → Status V) : Finset (Finset V) :=
  univ.biUnion fun v => (st v).parent.toFinset

/-- The union of the chosen subsets of a round. -/
def poolOf (Zf : V → Option (Finset V)) : Finset V := univ.biUnion fun v => (Zf v).getD ∅

/-- The invariant of an active row `v` with parent `U` of known mass `m` at the start of round
`i`: the mass is exact, `μ_v > 0`, `m ≥ μ_v / (2^{i−1} P_{i−1})`,
`|U| ≤ 5^{i−1} n / P_{i−1}`, `U = V` in round one, and (except for the round-one exception) the
entry cap `ω_v(u) ≤ m / s_i` on `U`. -/
structure ActInv (i : ℕ) (v : V) (U : Finset V) (m : ℝ) : Prop where
  le_h : i ≤ P.h
  mass : m = ∑ u ∈ U, omega G pe v u
  mu_pos : 0 < (pe v).rem
  mass_ge : (pe v).rem / (2 ^ (i - 1) * prodS P.s (i - 1)) ≤ m
  card_le : (U.card : ℝ) ≤ 5 ^ (i - 1) * Fintype.card V / prodS P.s (i - 1)
  first : i = 1 → U = univ
  cap : ¬ IsExc P pe i v → ∀ u ∈ U, omega G pe v u ≤ m / P.s i

/-- The properties of an attachment of type `ty` with distribution `p`: the conditions of
`RouteData.Valid`, with the load bound stated with `μ_v ≥ d^R_v`. -/
structure AttInv (v : V) (ty : ℕ) (p : V → ℝ) : Prop where
  ty_pos : 1 ≤ ty
  ty_le : ty ≤ P.h
  nonneg : ∀ a, 0 ≤ p a
  sum_one : ∑ a, p a = 1
  load : ∀ a, (pe v).rem * p a ≤ ell P.h P.s P.r (Fintype.card V) ty * G.w v a
  point : ty < P.h → ∃ a, ∀ b, p b = if b = a then 1 else 0
  dyadic : ∀ a, ∃ k : ℕ, p a = k / P.r

/-- The invariant at the start of round `i`, given the records `H` of the earlier rounds. -/
structure Good (i : ℕ) (H : ℕ → RoundOut V) (st : V → Status V) : Prop where
  act : ∀ v U m, st v = .active U m → ActInv G P pe i v U m
  idle : ∀ v, st v = .idle → ¬ 0 < (pe v).rem
  done : ∀ v ty p, st v = .done ty p → ty < i ∧ AttInv G P pe v ty p ∧
    ∃ Z, (H ty).Z v = some Z ∧ ∀ a, p a ≠ 0 → a ∈ Z
  parents : (parentsOf st).card ≤ logLen (Fintype.card V) ^ (i - 1)

section PeelFacts

variable {G P pe}

omit [Fintype V] in
/-- `ω_v ≥ 0`. -/
theorem omega_nonneg (v u : V) : 0 ≤ omega G pe v u := resRow_nonneg G v _ u

omit [Fintype V] in
/-- `ω_v(u) ≤ w_G(v, u)`. -/
theorem omega_le (v u : V) : omega G pe v u ≤ G.w v u := resRow_le G v _ u

omit [Fintype V] in
/-- `ω_v` vanishes on the entries removed in the row of `v`. -/
theorem omega_of_mem {v u : V} (hu : u ∈ (pe v).out) : omega G pe v u = 0 := by
  simp [omega, resRow, hu]

/-- `μ_v` is the mass of `ω_v`. -/
theorem mu_eq {v : V} (hpe : PeelSpec (G.w v) (P.s 1) (univ.erase v) (pe v)) :
    (pe v).rem = ∑ u, omega G pe v u := by
  rw [hpe.rem_eq]
  simp only [omega, resRow]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext u; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, Finset.mem_filter,
    Finset.mem_insert, not_or, true_and, and_true]

/-- `μ_v ≥ 0`. -/
theorem mu_nonneg {v : V} (hpe : PeelSpec (G.w v) (P.s 1) (univ.erase v) (pe v)) :
    0 ≤ (pe v).rem := by
  rw [mu_eq hpe]; exact Finset.sum_nonneg fun u _ => omega_nonneg v u

end PeelFacts



/-! ## Peeling, the learned graph and the residual degrees -/

section Peeling

variable {G pe}

omit [Fintype V] in
/-- The row of `v` in `G` (with the zero diagonal entry) is `resRow G v ∅`. -/
theorem resRow_empty (v : V) : resRow G v ∅ = G.w v := by
  funext u
  by_cases h : u = v
  · subst h; simp [resRow, G.diag]
  · simp [resRow, h]

/-- Peeling the row of `v` (Lemma 8 with `s = s₁`) on the honest oracle: its guarantee, with at
most `3 (1 + 2 s₁ ⌈log₂ (n − 1)⌉)` cut queries. -/
theorem peelRow_spec {s₁ : ℕ} (hs : 1 ≤ s₁) (v : V) :
    PeelSpec (G.w v) s₁ (univ.erase v) ((peelRow s₁ v).eval G.cut) ∧
      (peelRow s₁ v).cost G.cut ≤ 3 * (1 + 2 * s₁ * Nat.clog 2 (Fintype.card V - 1)) := by
  have hW : ((univ : Finset V).erase v).toList.Nodup := Finset.nodup_toList _
  have hWf : ((univ : Finset V).erase v).toList.toFinset = univ.erase v := Finset.toList_toFinset _
  have hlen : ((univ : Finset V).erase v).toList.length = Fintype.card V - 1 := by
    rw [Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  obtain ⟨hspec, hcost⟩ := peel_spec (G.w v) (G.nonneg v) hs hW
    (m := sums (G.w v) (univ.erase v)) (by rw [hWf]; rfl)
  rw [hWf, hlen] at *
  refine ⟨?_, ?_⟩
  · rw [peelRow, eval_onRow, resRow_empty, eval_bind, eval_ask]
    exact hspec
  · calc (peelRow s₁ v).cost G.cut ≤ 3 * ((ask (univ.erase v)).bind fun m =>
          peel s₁ (univ.erase v).toList m).cost (sums (resRow G v ∅)) := cost_onRow_le _ _ _ _
      _ ≤ 3 * (1 + 2 * s₁ * Nat.clog 2 (Fintype.card V - 1)) := by
          rw [resRow_empty, cost_bind, cost_ask, eval_ask]
          omega

/-- The peeled row of `v`. -/
theorem peelAll_eval (s₁ : ℕ) (v : V) :
    ((peelAll s₁).eval G.cut) v = (peelRow s₁ v).eval G.cut := by
  rw [peelAll, eval_forFun_univ]

/-- The cost of peeling every row. -/
theorem peelAll_cost (s₁ : ℕ) : (peelAll s₁).cost G.cut = ∑ v, (peelRow s₁ v).cost G.cut := by
  rw [peelAll, cost_forFun_univ]

variable {s₁ : ℕ} (hpe : ∀ v, PeelSpec (G.w v) s₁ (univ.erase v) (pe v))
include hpe

/-- On the honest oracle the learned values are the input weights. -/
theorem kval_eq (u v : V) : kval pe u v = if v ∈ (pe u).out then G.w u v else 0 := by
  unfold kval
  by_cases h : v ∈ (pe u).out
  · have huv : u ≠ v := by
      have := (hpe u).out_sub h
      rw [Finset.mem_erase] at this; exact this.1.symm
    rw [ite_eq_left ⟨h, huv⟩, ite_eq_left h, (hpe u).val_eq v, ite_eq_left h,
      max_eq_right (G.nonneg u v)]
  · rw [ite_eq_right (fun h' => h h'.1), ite_eq_right h]

/-- `K ≤ G` entrywise. -/
theorem K_le (u v : V) : (Kgraph pe).w u v ≤ G.w u v := by
  show max (kval pe u v) (kval pe v u) ≤ G.w u v
  rw [kval_eq hpe, kval_eq hpe]
  apply max_le
  · split_ifs <;> simp [G.nonneg]
  · split_ifs <;> simp [G.nonneg, G.symm v u]

/-- Every entry removed in the row of `v` lies in `K` with its full weight. -/
theorem K_ge {v u : V} (hu : u ∈ (pe v).out) : G.w v u ≤ (Kgraph pe).w v u := by
  show G.w v u ≤ max (kval pe v u) (kval pe u v)
  rw [kval_eq hpe v u, ite_eq_left hu]; exact le_max_left _ _

/-- The residual degree is at most the residual mass: `d^R_v ≤ μ_v` for `R = G − K`. -/
theorem degree_subtract_le (v : V) : (G.subtract (Kgraph pe)).degree v ≤ ∑ u, omega G pe v u := by
  unfold WeightedGraph.degree
  apply Finset.sum_le_sum
  intro u _
  show max 0 (G.w v u - (Kgraph pe).w v u) ≤ resRow G v (pe v).out u
  unfold resRow
  have hK0 : 0 ≤ (Kgraph pe).w v u := (Kgraph pe).nonneg v u
  split_ifs with h
  · rw [Finset.mem_insert] at h
    rcases h with rfl | h
    · simp [G.diag, (Kgraph pe).diag]
    · have := K_ge hpe h
      exact max_le le_rfl (by linarith)
  · exact max_le (G.nonneg v u) (by linarith)

end Peeling

/-! ## Small facts -/

omit [Fintype V] in
/-- The uniform measure is nonnegative. -/
theorem unif_nonneg (F : Finset V) (u : V) : 0 ≤ unif F u := by
  unfold unif; split_ifs <;> positivity

omit [Fintype V] in
/-- The uniform measure on `F` has entries at most `1/|F|`. -/
theorem unif_le (F : Finset V) (u : V) : unif F u ≤ 1 / F.card := by
  unfold unif; split_ifs
  · exact le_rfl
  · positivity

omit [Fintype V] in
/-- The uniform measure on a nonempty `F ⊆ U` is a probability vector on `U`. -/
theorem sum_unif {F U : Finset V} (hF : F.Nonempty) (hFU : F ⊆ U) : ∑ u ∈ U, unif F u = 1 := by
  unfold unif
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hFU,
    Finset.sum_const, nsmul_eq_mul]
  have : (F.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hF).ne'
  field_simp

omit [Fintype V] in
/-- A set with positive uniform mass meets `F`. -/
theorem exists_mem_of_unif {F Z : Finset V} (h : 0 < ∑ u ∈ Z, unif F u) : (Z ∩ F).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have : ∑ u ∈ Z, unif F u = 0 := Finset.sum_eq_zero fun u hu => by
    have : u ∉ F := fun hF => by
      have : u ∈ Z ∩ F := Finset.mem_inter.mpr ⟨hu, hF⟩
      rw [hne] at this; simp at this
    simp [unif, this]
  linarith

/-- A point mass is a probability vector. -/
theorem sum_point (a : V) : ∑ b, point a b = 1 := by
  simp [point]

omit [Fintype V] in
/-- A point mass has denominator `r`. -/
theorem point_dyadic {r : ℕ} (hr : 0 < r) (a b : V) : ∃ k : ℕ, point a b = k / r := by
  unfold point
  split_ifs
  · exact ⟨r, by field_simp⟩
  · exact ⟨0, by simp⟩

omit [Fintype V] [DecidableEq V] in
/-- A positive mass with entries capped at `m / s` has at least `s` entries. -/
theorem card_ge_of_cap {U : Finset V} {x : V → ℝ} {m : ℝ} {s : ℕ} (hs : 0 < s) (hm : 0 < m)
    (hmass : m = ∑ u ∈ U, x u) (hcap : ∀ u ∈ U, x u ≤ m / s) : s ≤ U.card := by
  have h1 : m ≤ U.card * (m / s) := by
    rw [hmass]
    calc ∑ u ∈ U, x u ≤ ∑ _u ∈ U, (∑ u ∈ U, x u) / s := Finset.sum_le_sum fun u hu => by
          rw [← hmass]; exact hcap u hu
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have h2 : (s : ℝ) ≤ U.card := by
    rw [mul_div_assoc', le_div_iff₀ hsR] at h1
    nlinarith
  exact_mod_cast h2

/-- The rows assigned to `U` are the active rows with parent `U`. -/
theorem rowsOf_mem {st : V → Status V} {U : Finset V} {w : V} :
    w ∈ rowsOf st U ↔ ∃ m, st w = .active U m := by
  simp only [rowsOf, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    cases hw : st w with
    | idle => simp [hw, Status.parent] at h
    | active U' m => simp only [hw, Status.parent, Option.some.injEq] at h; exact ⟨m, by rw [h]⟩
    | done ty p => simp [hw, Status.parent] at h
  · rintro ⟨m, hm⟩; simp [hm, Status.parent]

/-- The parent sets are those of the active rows. -/
theorem mem_parentsOf {st : V → Status V} {U : Finset V} :
    U ∈ parentsOf st ↔ ∃ v m, st v = .active U m := by
  simp only [parentsOf, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, hv⟩
    cases hs : st v with
    | idle => simp [hs, Status.parent] at hv
    | active U' m =>
        simp only [hs, Status.parent, Option.mem_toFinset, Option.mem_def,
          Option.some.injEq] at hv
        exact ⟨v, m, by rw [hs, hv]⟩
    | done ty p => simp [hs, Status.parent] at hv
  · rintro ⟨v, m, hv⟩; exact ⟨v, by simp [hv, Status.parent]⟩

/-! ## The initial invariant -/

section Init

variable {G P pe}
variable {Ccov : ℕ} (hyp : Hyp P Ccov) (hpe : ∀ v, PeelSpec (G.w v) (P.s 1) (univ.erase v) (pe v))
include hyp hpe

/-- The invariant at the start of round one: every row with `μ_v > 0` is active with parent `V` and
mass `μ_v`, and (Lemma 8) every non-exceptional row meets the entry cap `μ_v / s₁`. -/
theorem good_init (H : ℕ → RoundOut V) : Good G P pe 1 H (initStatus pe) where
  act v U m hv := by
    unfold initStatus at hv
    split_ifs at hv with hpos
    simp only [Status.active.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    refine ⟨hyp.one_le_h, mu_eq (hpe v), hpos, by simp [prodS], by simp [prodS], fun _ => rfl, ?_⟩
    intro hexc u _
    have hlt : (pe v).out.card < P.s 1 :=
      lt_of_le_of_ne (hpe v).out_card fun h => hexc ⟨rfl, h⟩
    by_cases hu : u ∈ insert v (pe v).out
    · have : omega G pe v u = 0 := by simp [omega, resRow, hu]
      rw [this]; exact div_nonneg (mu_nonneg (hpe v)) (Nat.cast_nonneg _)
    · have hu' : u ∈ univ.erase v \ (pe v).out := by
        simp only [Finset.mem_insert, not_or] at hu
        simp [hu.1, hu.2]
      have := (hpe v).rest_small hlt u hu'
      simp only [omega, resRow, ite_eq_right hu]
      exact this
  idle v hv := by
    unfold initStatus at hv
    split_ifs at hv with hpos
    exact hpos
  done v ty p hv := by
    unfold initStatus at hv
    split_ifs at hv
  parents := by
    simp only [Nat.sub_self, pow_zero]
    apply Finset.card_le_one.mpr
    intro U hU U' hU'
    obtain ⟨v, m, hv⟩ := mem_parentsOf.mp hU
    obtain ⟨v', m', hv'⟩ := mem_parentsOf.mp hU'
    unfold initStatus at hv hv'
    split_ifs at hv hv'
    simp only [Status.active.injEq] at hv hv'
    rw [← hv.1, ← hv'.1]

end Init


/-! ## Arithmetic of the bounds -/

/-- `T ≥ m / (2 s_{j+1})` and `m ≥ μ / (2^j P_j)` give `T ≥ μ / (2^{j+1} P_{j+1})` (`eq:pools`). -/
theorem T_bound {j : ℕ} {μ m T : ℝ} {s : ℕ → ℕ} (hP : 0 < prodS s j) (hs : 0 < s (j + 1))
    (h1 : μ / (2 ^ j * prodS s j) ≤ m) (h2 : m / (2 * s (j + 1)) ≤ T) :
    μ / (2 ^ (j + 1) * prodS s (j + 1)) ≤ T := by
  have hP' : (0 : ℝ) < prodS s j := by exact_mod_cast hP
  have hs' : (0 : ℝ) < s (j + 1) := by exact_mod_cast hs
  rw [prodS_succ, pow_succ]
  push_cast
  calc μ / (2 ^ j * 2 * (prodS s j * s (j + 1))) = (μ / (2 ^ j * prodS s j)) / (2 * s (j + 1)) := by
        field_simp
    _ ≤ m / (2 * s (j + 1)) := div_le_div_of_nonneg_right h1 (by positivity)
    _ ≤ T := h2

/-- `|Z| ≤ 5|U| / s_{j+1}` and `|U| ≤ 5^j n / P_j` give `|Z| ≤ 5^{j+1} n / P_{j+1}` (`eq:pools`). -/
theorem Z_bound {j : ℕ} {z u n : ℝ} {s : ℕ → ℕ} (hP : 0 < prodS s j) (hs : 0 < s (j + 1))
    (h1 : u ≤ 5 ^ j * n / prodS s j) (h2 : z ≤ 5 * u / s (j + 1)) :
    z ≤ 5 ^ (j + 1) * n / prodS s (j + 1) := by
  have hs' : (0 : ℝ) < s (j + 1) := by exact_mod_cast hs
  rw [prodS_succ, pow_succ]
  push_cast
  calc z ≤ 5 * u / s (j + 1) := h2
    _ ≤ 5 * (5 ^ j * n / prodS s j) / s (j + 1) :=
        div_le_div_of_nonneg_right (by linarith) hs'.le
    _ = 5 ^ j * 5 * n / (prodS s j * s (j + 1)) := by field_simp

/-! ## One round -/

section Round

variable {G P pe}

/-- The normalized restriction used by the greedy choice in round `i`: the uniform measure on
the removed entries for the round-one exception, `ω_v / m` otherwise. -/
def yrow (i : ℕ) (st : V → Status V) (v u : V) : ℝ :=
  if IsExc P pe i v then unif (pe v).out u else omega G pe v u / (st v).mass

/-- The table of a non-exceptional active row: its residual subset sums on the list of its
parent. -/
theorem tab_active {i : ℕ} {st : V → Status V} {v : V} {U : Finset V} {m : ℝ}
    (hst : st v = .active U m) (hexc : ¬ IsExc P pe i v) :
    tabOf G.cut P pe i st v =
      fun Z => if Z ∈ P.lists (P.s i) U then ∑ u ∈ Z, omega G pe v u else 0 := by
  simp only [tabOf, tableFor, hst, hexc, ↓reduceIte]
  rw [eval_onRow, (table_spec _ _).1]
  rfl

/-- The tables cost three cut queries per set of the list of the parent. -/
theorem tableFor_cost {i : ℕ} {st : V → Status V} {v : V} :
    (tableFor P pe i st v).cost G.cut ≤
      3 * ((st v).parent.elim 0 fun U => (P.lists (P.s i) U).length) := by
  unfold tableFor
  cases hs : st v with
  | idle => simp
  | done ty p => simp
  | active U m =>
      simp only [Status.parent, Option.elim]
      split_ifs
      · simp
      · calc _ ≤ 3 * (table (P.lists (P.s i) U)).cost (sums (resRow G v (pe v).out)) :=
              cost_onRow_le _ _ _ _
          _ = _ := by rw [(table_spec _ _).2]

/-- The qualification test is the test of Lemma 9 on the normalized restriction `yrow`. -/
theorem qual_eq {i : ℕ} {st : V → Status V} {v : V} {U : Finset V} {m : ℝ}
    (hst : st v = .active U m) {Z : Finset V} (hZ : Z ∈ P.lists (P.s i) U) :
    qual P pe i st (tabOf G.cut P pe i st) v Z =
      decide (1 / (2 * P.s i : ℝ) ≤ ∑ u ∈ Z, yrow (G := G) (P := P) (pe := pe) i st v u) := by
  unfold qual yrow
  rw [hst]
  by_cases hexc : IsExc P pe i v
  · simp [hexc]
  · simp only [hexc, ↓reduceIte, Status.mass]
    rw [tab_active hst hexc]
    simp only [hZ, ↓reduceIte, Finset.sum_div]

/-- An idle row stays idle, without queries. -/
theorem step_idle {i : ℕ} {st : V → Status V} {tab : V → Finset V → ℝ} {v : V}
    (hst : st v = .idle) :
    (stepFor P pe i st tab v).eval G.cut = .idle ∧ (stepFor P pe i st tab v).cost G.cut = 0 := by
  simp [stepFor, hst]

/-- An attached row stays attached, without queries. -/
theorem step_done {i : ℕ} {st : V → Status V} {tab : V → Finset V → ℝ} {v : V} {ty : ℕ}
    {p : V → ℝ} (hst : st v = .done ty p) :
    (stepFor P pe i st tab v).eval G.cut = .done ty p ∧
      (stepFor P pe i st tab v).cost G.cut = 0 := by
  simp [stepFor, hst]

/-- An active row without a chosen set (impossible on the honest oracle) becomes idle. -/
theorem step_none {i : ℕ} {st : V → Status V} {tab : V → Finset V → ℝ} {v : V} {U : Finset V}
    {m : ℝ} (hst : st v = .active U m) (hZ : assign P pe i st tab v = none) :
    (stepFor P pe i st tab v).eval G.cut = .idle ∧ (stepFor P pe i st tab v).cost G.cut = 0 := by
  simp [stepFor, hst, hZ]

/-- The round-one exception attaches to a removed neighbour in its chosen set, without queries. -/
theorem step_exc {i : ℕ} {st : V → Status V} {tab : V → Finset V → ℝ} {v : V} {U : Finset V}
    {m : ℝ} {Z : Finset V} (hst : st v = .active U m) (hZ : assign P pe i st tab v = some Z)
    (hexc : IsExc P pe i v) :
    (stepFor P pe i st tab v).eval G.cut = .done 1 (point ((Z ∩ (pe v).out).toList.headD v)) ∧
      (stepFor P pe i st tab v).cost G.cut = 0 := by
  simp [stepFor, hst, hZ, hexc]

/-- The depth test at depth `i < h`. -/
theorem step_heavy {i : ℕ} {st : V → Status V} {tab : V → Finset V → ℝ} {v : V} {U : Finset V}
    {m : ℝ} {Z : Finset V} (hst : st v = .active U m) (hZ : assign P pe i st tab v = some Z)
    (hexc : ¬ IsExc P pe i v) (hih : i < P.h) :
    (stepFor P pe i st tab v).eval G.cut =
        (match (heavy (tab v Z / P.s (i + 1)) Z.toList (tab v Z)).eval (sums (omega G pe v)) with
          | some a => .done i (point a)
          | none => .active Z (tab v Z)) ∧
      (stepFor P pe i st tab v).cost G.cut ≤
        3 * (heavy (tab v Z / P.s (i + 1)) Z.toList (tab v Z)).cost (sums (omega G pe v)) := by
  simp only [stepFor, hst, hZ, hexc, hih, ↓reduceIte, eval_map, cost_map]
  exact ⟨by rw [eval_onRow]; rfl, cost_onRow_le _ _ _ _⟩

/-- The last round at depth `h`. -/
theorem step_last {i : ℕ} {st : V → Status V} {tab : V → Finset V → ℝ} {v : V} {U : Finset V}
    {m : ℝ} {Z : Finset V} (hst : st v = .active U m) (hZ : assign P pe i st tab v = some Z)
    (hexc : ¬ IsExc P pe i v) (hih : ¬ i < P.h) :
    (stepFor P pe i st tab v).eval G.cut =
        .done i ((select P.r Z (tab v Z)).eval (sums (omega G pe v))) ∧
      (stepFor P pe i st tab v).cost G.cut ≤
        3 * (select P.r Z (tab v Z)).cost (sums (omega G pe v)) := by
  simp only [stepFor, hst, hZ, hexc, hih, ↓reduceIte, eval_map, cost_map]
  exact ⟨by rw [eval_onRow]; rfl, cost_onRow_le _ _ _ _⟩

variable {Ccov : ℕ} (hyp : Hyp P Ccov) (hpe : ∀ v, PeelSpec (G.w v) (P.s 1) (univ.erase v) (pe v))
include hyp hpe

omit [DecidableEq V] hpe in
/-- `P_i > 0` for `i ≤ h`. -/
theorem prodS_pos_of_le {i : ℕ} (hi : i ≤ P.h) : 0 < prodS P.s i :=
  prodS_pos fun k hk hki => by have := hyp.two_le_s k hk (by omega); omega

omit hpe in
/-- The parent mass of an active row is positive. -/
theorem mass_pos {i : ℕ} (hi1 : 1 ≤ i) {v : V} {U : Finset V} {m : ℝ}
    (hA : ActInv G P pe i v U m) : 0 < m := by
  have hP : (0 : ℝ) < prodS P.s (i - 1) := by
    exact_mod_cast prodS_pos_of_le hyp (by have := hA.le_h; omega)
  exact lt_of_lt_of_le (div_pos hA.mu_pos (by positivity)) hA.mass_ge

/-- Lemma 9 inside the parent set `U` of an active row: the list is short, and the row is
assigned a chosen subset of `U` of size at most `5|U|/s_i` carrying `1/(2s_i)` of its mass. -/
theorem assign_spec {i : ℕ} (hi1 : 1 ≤ i) {H : ℕ → RoundOut V} {st : V → Status V}
    (hgood : Good G P pe i H st) {v : V} {U : Finset V} {m : ℝ} (hst : st v = .active U m) :
    (P.lists (P.s i) U).length ≤ Ccov * P.s i * logLen (Fintype.card V) ∧
    ∃ Z, assign P pe i st (tabOf G.cut P pe i st) v = some Z ∧ Z ∈ P.lists (P.s i) U ∧
      Z ⊆ U ∧ (Z.card : ℝ) ≤ 5 * U.card / P.s i ∧
      (¬ IsExc P pe i v → m / (2 * P.s i) ≤ ∑ u ∈ Z, omega G pe v u) ∧
      (IsExc P pe i v → 1 / (2 * P.s i : ℝ) ≤ ∑ u ∈ Z, unif (pe v).out u) := by
  have hA := hgood.act v U m hst
  have hs2 : 2 ≤ P.s i := hyp.two_le_s i hi1 hA.le_h
  have hsR : (0 : ℝ) < P.s i := by exact_mod_cast (by omega : 0 < P.s i)
  have hrow : ∀ w ∈ rowsOf st U, ∃ mw, st w = .active U mw := fun w hw => rowsOf_mem.mp hw
  -- the facts about the exception
  have hexcU : ∀ w mw, st w = .active U mw → IsExc P pe i w →
      U = univ ∧ (pe w).out.card = P.s i ∧ (pe w).out.Nonempty := by
    intro w mw hw hexc
    obtain ⟨hi, hcard⟩ := hexc
    refine ⟨(hgood.act w U mw hw).first hi, by rw [hcard, hi], ?_⟩
    apply Finset.card_pos.mp
    rw [hcard]; have := hyp.two_le_s 1 le_rfl hyp.one_le_h; omega
  have hsU : P.s i ≤ U.card := by
    by_cases hexc : IsExc P pe i v
    · obtain ⟨hU, hcard, _⟩ := hexcU v m hst hexc
      rw [← hcard, hU]
      exact (Finset.card_le_card (hpe v).out_sub).trans (Finset.card_erase_le)
    · exact card_ge_of_cap (by omega) (mass_pos hyp hi1 hA) hA.mass (hA.cap hexc)
  have hy0 : ∀ w ∈ rowsOf st U, ∀ u ∈ U, 0 ≤ yrow (G := G) (P := P) (pe := pe) i st w u := by
    intro w hw u _
    obtain ⟨mw, hmw⟩ := hrow w hw
    have := mass_pos hyp hi1 (hgood.act w U mw hmw)
    unfold yrow; split_ifs
    · exact unif_nonneg _ _
    · rw [hmw]; exact div_nonneg (omega_nonneg w u) this.le
  have hy1 : ∀ w ∈ rowsOf st U, ∑ u ∈ U, yrow (G := G) (P := P) (pe := pe) i st w u = 1 := by
    intro w hw
    obtain ⟨mw, hmw⟩ := hrow w hw
    have hAw := hgood.act w U mw hmw
    unfold yrow
    by_cases hexc : IsExc P pe i w
    · obtain ⟨hU, _, hne⟩ := hexcU w mw hmw hexc
      simp only [hexc, ↓reduceIte]
      exact sum_unif hne (by rw [hU]; exact Finset.subset_univ _)
    · simp only [hexc, ↓reduceIte, hmw, Status.mass]
      rw [← Finset.sum_div, ← hAw.mass, div_self (mass_pos hyp hi1 hAw).ne']
  have hycap : ∀ w ∈ rowsOf st U, ∀ u ∈ U,
      yrow (G := G) (P := P) (pe := pe) i st w u ≤ 1 / P.s i := by
    intro w hw u hu
    obtain ⟨mw, hmw⟩ := hrow w hw
    have hAw := hgood.act w U mw hmw
    unfold yrow
    by_cases hexc : IsExc P pe i w
    · obtain ⟨_, hcard, _⟩ := hexcU w mw hmw hexc
      simp only [hexc, ↓reduceIte]
      rw [← hcard]; exact unif_le _ _
    · simp only [hexc, ↓reduceIte, hmw, Status.mass]
      have hmw0 := mass_pos hyp hi1 hAw
      rw [div_le_iff₀ hmw0]
      have := hAw.cap hexc u hu
      calc omega G pe w u ≤ mw / P.s i := this
        _ = 1 / P.s i * mw := by ring
  have hq : ∀ w ∈ rowsOf st U, ∀ Z ∈ P.lists (P.s i) U,
      qual P pe i st (tabOf G.cut P pe i st) w Z =
        decide (1 / (2 * P.s i : ℝ) ≤ ∑ u ∈ Z, yrow (G := G) (P := P) (pe := pe) i st w u) := by
    intro w hw Z hZ
    obtain ⟨mw, hmw⟩ := hrow w hw
    exact qual_eq hmw hZ
  obtain ⟨hall, hprop, _, hlen⟩ := cover_spec hyp.prov hs2 hsU (Finset.card_le_univ U)
    (rowsOf st U) (Finset.card_le_univ _) _ hy0 hy1 hycap _ hq
  have hvR : v ∈ rowsOf st U := rowsOf_mem.mpr ⟨m, hst⟩
  obtain ⟨Z, hZ⟩ := hall v hvR
  obtain ⟨_, hZl, hZU, hZcard, hZq⟩ := hprop v Z hZ
  have hassign : assign P pe i st (tabOf G.cut P pe i st) v = some Z := by
    simp only [assign, hst]; exact hZ
  refine ⟨hlen, Z, hassign, hZl, hZU, hZcard, ?_, ?_⟩
  · intro hexc
    have hm0 := mass_pos hyp hi1 hA
    simp only [yrow, hexc, ↓reduceIte, hst, Status.mass, ← Finset.sum_div] at hZq
    rw [le_div_iff₀ hm0] at hZq
    rw [div_le_iff₀ (by positivity)]
    calc m = 1 / (2 * P.s i) * m * (2 * P.s i) := by field_simp
      _ ≤ (∑ u ∈ Z, omega G pe v u) * (2 * P.s i) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith
  · intro hexc
    simpa only [yrow, hexc, ↓reduceIte] using hZq

omit hyp hpe in
/-- The chosen subsets inside one parent set are at most `L`. -/
theorem assign_chosen (i : ℕ) (st : V → Status V) (U : Finset V) :
    ∃ S : Finset (Finset V), S.card ≤ logLen (Fintype.card V) ∧
      ∀ v Z, (st v).parent = some U → assign P pe i st (tabOf G.cut P pe i st) v = some Z →
        Z ∈ S := by
  obtain ⟨S, hS, hSZ⟩ := greedy_card (P.lists (P.s i) U) (qual P pe i st (tabOf G.cut P pe i st))
    (logLen (Fintype.card V)) (rowsOf st U)
  refine ⟨S, hS, fun v Z hv hZ => hSZ v Z ?_⟩
  cases hs : st v with
  | idle => simp [hs, Status.parent] at hv
  | done ty p => simp [hs, Status.parent] at hv
  | active U' m =>
      simp only [hs, Status.parent, Option.some.injEq] at hv
      subst hv
      simpa only [assign, hs] using hZ


/-- A type-1 exception attaches to a removed neighbour `a`: `μ_v < s₁ w(v, a) ≤ ℓ₁ w(v, a)`. -/
theorem attInv_exc {v a : V} (ha : a ∈ (pe v).out) : AttInv G P pe v 1 (point a) := by
  obtain ⟨j, hj⟩ := hyp.r_pow
  have hr : 0 < P.r := by rw [hj]; exact Nat.two_pow_pos j
  have hs1 : 2 ≤ P.s 1 := hyp.two_le_s 1 le_rfl hyp.one_le_h
  have hs1R : (0 : ℝ) < P.s 1 := by exact_mod_cast (by omega : 0 < P.s 1)
  have hbig := (hpe v).out_big a ha
  have hμ : (pe v).rem ≤ P.s 1 * G.w v a := by
    rw [div_lt_iff₀ hs1R] at hbig; linarith
  have hell : (P.s 1 : ℝ) ≤ ell P.h P.s P.r (Fintype.card V) 1 := by
    have hP1 : (prodS P.s 1 : ℝ) = P.s 1 := by simp [prodS]
    unfold ell
    split_ifs with h1
    · have hs2 : 2 ≤ P.s 2 := hyp.two_le_s 2 (by norm_num) (by omega)
      have hs2R : (2 : ℝ) ≤ P.s 2 := by exact_mod_cast hs2
      rw [hP1]; nlinarith
    · have hh : P.h = 1 := by have := hyp.one_le_h; omega
      rw [hh, hP1]
      have := le_max_left (P.s 1 : ℝ) (5 ^ 1 * Fintype.card V / P.r)
      nlinarith
  refine ⟨le_rfl, hyp.one_le_h, fun b => by unfold point; split_ifs <;> norm_num, sum_point a,
    ?_, fun _ => ⟨a, fun b => rfl⟩, point_dyadic hr a⟩
  intro b
  unfold point
  split_ifs with hb
  · subst hb
    rw [mul_one]
    exact hμ.trans (mul_le_mul_of_nonneg_right hell (G.nonneg v b))
  · rw [mul_zero]; exact mul_nonneg (ell_nonneg _ _ _ _ _) (G.nonneg v b)

omit hpe in
/-- A row that found a heavy entry at depth `i < h` attaches to it:
`μ_v ≤ 2^i P_i T_v^i < 2^i P_i s_{i+1} ω_v(a) ≤ ℓ_i w(v, a)`. -/
theorem attInv_heavy {i : ℕ} (hi1 : 1 ≤ i) (hih : i < P.h) {v a : V} {T : ℝ}
    (hT : (pe v).rem / (2 ^ i * prodS P.s i) ≤ T) (ha : T / P.s (i + 1) < omega G pe v a) :
    AttInv G P pe v i (point a) := by
  obtain ⟨j, hj⟩ := hyp.r_pow
  have hr : 0 < P.r := by rw [hj]; exact Nat.two_pow_pos j
  have hP : (0 : ℝ) < prodS P.s i := by exact_mod_cast prodS_pos_of_le hyp hih.le
  have hs : (0 : ℝ) < P.s (i + 1) := by
    have := hyp.two_le_s (i + 1) (by omega) (by omega)
    exact_mod_cast (by omega : 0 < P.s (i + 1))
  have hμ : (pe v).rem ≤ 2 ^ i * prodS P.s i * T := by
    rw [div_le_iff₀ (by positivity)] at hT; linarith
  have hT' : T ≤ P.s (i + 1) * G.w v a := by
    rw [div_lt_iff₀ hs] at ha
    have := omega_le (G := G) (pe := pe) v a
    nlinarith
  refine ⟨hi1, hih.le, fun b => by unfold point; split_ifs <;> norm_num, sum_point a,
    ?_, fun _ => ⟨a, fun b => rfl⟩, point_dyadic hr a⟩
  intro b
  unfold point
  split_ifs with hb
  · subst hb
    rw [mul_one]
    unfold ell
    rw [ite_eq_left hih]
    calc (pe v).rem ≤ 2 ^ i * prodS P.s i * T := hμ
      _ ≤ 2 ^ i * prodS P.s i * (P.s (i + 1) * G.w v b) :=
          mul_le_mul_of_nonneg_left hT' (by positivity)
      _ = _ := by ring
  · rw [mul_zero]; exact mul_nonneg (ell_nonneg _ _ _ _ _) (G.nonneg v b)

omit hpe in
/-- A row of the last round attaches with the rounded distribution `p`:
`μ_v p(a) ≤ 2^h P_h T p(a) ≤ 4 · 2^h P_h max{1, |Z|/r} ω_v(a) ≤ ℓ_h w(v, a)`. -/
theorem attInv_last {v : V} {Z : Finset V} {T : ℝ} (hTeq : T = ∑ u ∈ Z, omega G pe v u)
    (hT : (pe v).rem / (2 ^ P.h * prodS P.s P.h) ≤ T) (hμ0 : 0 < (pe v).rem)
    (hZ : (Z.card : ℝ) ≤ 5 ^ P.h * Fintype.card V / prodS P.s P.h) :
    AttInv G P pe v P.h ((select P.r Z T).eval (sums (omega G pe v))) := by
  obtain ⟨j, hj⟩ := hyp.r_pow
  have hr : 0 < P.r := by rw [hj]; exact Nat.two_pow_pos j
  have hrR : (0 : ℝ) < P.r := by exact_mod_cast hr
  have hP : (0 : ℝ) < prodS P.s P.h := by exact_mod_cast prodS_pos_of_le hyp le_rfl
  have hTpos : 0 < T := lt_of_lt_of_le (div_pos hμ0 (by positivity)) hT
  obtain ⟨h0, hsupp, hsum, hdy, hload, _⟩ :=
    select_spec (omega G pe v) (omega_nonneg v) hj hTeq hTpos
  set p := (select P.r Z T).eval (sums (omega G pe v))
  have hμ : (pe v).rem ≤ 2 ^ P.h * prodS P.s P.h * T := by
    rw [div_le_iff₀ (by positivity)] at hT; linarith
  have hmax : (prodS P.s P.h : ℝ) * max 1 (Z.card / P.r : ℝ) ≤
      max (prodS P.s P.h : ℝ) (5 ^ P.h * Fintype.card V / P.r) := by
    rcases le_total 1 (Z.card / P.r : ℝ) with h1 | h1
    · rw [max_eq_right h1]
      apply le_max_of_le_right
      rw [mul_div_assoc']
      apply div_le_div_of_nonneg_right _ hrR.le
      rw [le_div_iff₀ hP] at hZ; linarith
    · rw [max_eq_left h1, mul_one]; exact le_max_left _ _
  refine ⟨hyp.one_le_h, le_rfl, h0, ?_, ?_, fun h => absurd h (lt_irrefl _), hdy⟩
  · rw [← Finset.sum_subset (Finset.subset_univ Z) (fun a _ ha => by
      by_contra hne; exact ha (hsupp a hne))]
    exact hsum
  · intro a
    unfold ell
    rw [ite_eq_right (lt_irrefl _)]
    have hω := omega_le (G := G) (pe := pe) v a
    have hω0 := omega_nonneg (G := G) (pe := pe) v a
    calc (pe v).rem * p a ≤ (2 ^ P.h * prodS P.s P.h * T) * p a :=
          mul_le_mul_of_nonneg_right hμ (h0 a)
      _ = 2 ^ P.h * prodS P.s P.h * (T * p a) := by ring
      _ ≤ 2 ^ P.h * prodS P.s P.h * (4 * max 1 (Z.card / P.r : ℝ) * omega G pe v a) :=
          mul_le_mul_of_nonneg_left (hload a) (by positivity)
      _ = 4 * 2 ^ P.h * (prodS P.s P.h * max 1 (Z.card / P.r : ℝ)) * omega G pe v a := by ring
      _ ≤ 4 * 2 ^ P.h * max (prodS P.s P.h : ℝ) (5 ^ P.h * Fintype.card V / P.r) *
            omega G pe v a := by
          apply mul_le_mul_of_nonneg_right _ hω0
          exact mul_le_mul_of_nonneg_left hmax (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hω (by positivity)

omit hyp hpe in
/-- A row that found no heavy entry at depth `i < h` stays active with parent `Z_v^i`. -/
theorem actInv_next {i : ℕ} (hi1 : 1 ≤ i) (hih : i < P.h) {v : V} {Z : Finset V} {T : ℝ}
    (hTeq : T = ∑ u ∈ Z, omega G pe v u) (hT : (pe v).rem / (2 ^ i * prodS P.s i) ≤ T)
    (hμ0 : 0 < (pe v).rem) (hZ : (Z.card : ℝ) ≤ 5 ^ i * Fintype.card V / prodS P.s i)
    (hcap : ∀ u ∈ Z, omega G pe v u ≤ T / P.s (i + 1)) : ActInv G P pe (i + 1) v Z T where
  le_h := hih
  mass := hTeq
  mu_pos := hμ0
  mass_ge := by simpa using hT
  card_le := by simpa using hZ
  first h := absurd h (by omega)
  cap _ := hcap

end Round


/-! ## The round lemma -/

section RoundLemma

variable {G P pe}
variable {Ccov : ℕ} (hyp : Hyp P Ccov) (hpe : ∀ v, PeelSpec (G.w v) (P.s 1) (univ.erase v) (pe v))
include hyp hpe

omit hyp hpe in
/-- Rows that are not active get no chosen set. -/
theorem assign_eq_none {i : ℕ} {st : V → Status V} {tab : V → Finset V → ℝ} {v : V}
    (h : (st v).parent = none) : assign P pe i st tab v = none := by
  unfold assign
  cases hs : st v with
  | idle => rfl
  | done ty p => rfl
  | active U m => simp [hs, Status.parent] at h

omit hyp hpe in
/-- At most `L^i` subsets are chosen in round `i`: at most `L` inside each of the at most
`L^{i−1}` parent sets. -/
theorem chosen_card {i : ℕ} (hi1 : 1 ≤ i) {H : ℕ → RoundOut V} {st : V → Status V}
    (hgood : Good G P pe i H st) :
    (univ.biUnion fun v => (assign P pe i st (tabOf G.cut P pe i st) v).toFinset).card ≤
      logLen (Fintype.card V) ^ i := by
  set L := logLen (Fintype.card V)
  choose S hS hSZ using fun U => assign_chosen (G := G) (P := P) (pe := pe) i st U
  have hsub : (univ.biUnion fun v => (assign P pe i st (tabOf G.cut P pe i st) v).toFinset) ⊆
      (parentsOf st).biUnion S := by
    intro Z hZ
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Option.mem_toFinset,
      Option.mem_def] at hZ
    obtain ⟨v, hv⟩ := hZ
    cases hs : st v with
    | idle => rw [assign_eq_none (by simp [hs, Status.parent])] at hv; cases hv
    | done ty p => rw [assign_eq_none (by simp [hs, Status.parent])] at hv; cases hv
    | active U m =>
        exact Finset.mem_biUnion.mpr ⟨U, mem_parentsOf.mpr ⟨v, m, hs⟩,
          hSZ U v Z (by simp [hs, Status.parent]) hv⟩
  calc _ ≤ ((parentsOf st).biUnion S).card := Finset.card_le_card hsub
    _ ≤ ∑ U ∈ parentsOf st, (S U).card := Finset.card_biUnion_le
    _ ≤ ∑ _U ∈ parentsOf st, L := Finset.sum_le_sum fun U _ => hS U
    _ = (parentsOf st).card * L := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ L ^ (i - 1) * L := Nat.mul_le_mul_right _ hgood.parents
    _ = L ^ i := by rw [← pow_succ]; congr 1; omega

omit hpe in
/-- The facts of round `i` for a non-exceptional active row `v`: its table value on its chosen
subset `Z` is `T = ω_v(Z)`, with `T ≥ μ_v / (2^i P_i)` and `|Z| ≤ 5^i n / P_i`. -/
theorem active_facts {i : ℕ} (hi1 : 1 ≤ i) {H : ℕ → RoundOut V} {st : V → Status V}
    (hgood : Good G P pe i H st) {v : V} {U : Finset V} {m : ℝ} (hst : st v = .active U m)
    {Z : Finset V} (hZl : Z ∈ P.lists (P.s i) U) (hZcard : (Z.card : ℝ) ≤ 5 * U.card / P.s i) :
    (Z.card : ℝ) ≤ 5 ^ i * Fintype.card V / prodS P.s i ∧
      (¬ IsExc P pe i v → m / (2 * P.s i) ≤ ∑ u ∈ Z, omega G pe v u →
        tabOf G.cut P pe i st v Z = ∑ u ∈ Z, omega G pe v u ∧
        (pe v).rem / (2 ^ i * prodS P.s i) ≤ tabOf G.cut P pe i st v Z) := by
  have hA := hgood.act v U m hst
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hP : 0 < prodS P.s j := prodS_pos_of_le hyp (by have := hA.le_h; omega)
  have hs : 0 < P.s (j + 1) := by have := hyp.two_le_s (j + 1) hi1 hA.le_h; omega
  have hcard := hA.card_le
  have hmass := hA.mass_ge
  simp only [Nat.add_sub_cancel] at hcard hmass
  refine ⟨Z_bound hP hs hcard hZcard, fun hexc hq => ?_⟩
  have htab : tabOf G.cut P pe (j + 1) st v Z = ∑ u ∈ Z, omega G pe v u := by
    rw [tab_active hst hexc]; simp [hZl]
  exact ⟨htab, htab ▸ T_bound hP hs hmass hq⟩

/-- **The round lemma**: round `i` keeps the invariant. -/
theorem round_good {i : ℕ} (hi1 : 1 ≤ i) {H : ℕ → RoundOut V} {st : V → Status V}
    (hgood : Good G P pe i H st) :
    Good G P pe (i + 1) (Function.update H i ((roundProg P pe i st).eval G.cut))
      ((roundProg P pe i st).eval G.cut).next := by
  rw [roundProg_eval]
  set tab := tabOf G.cut P pe i st with htab
  set ro : RoundOut V := ⟨tab, assign P pe i st tab, fun v => (stepFor P pe i st tab v).eval G.cut⟩
  have key : ∀ v,
      (∀ U m, (stepFor P pe i st tab v).eval G.cut = .active U m →
        ActInv G P pe (i + 1) v U m ∧ assign P pe i st tab v = some U) ∧
      ((stepFor P pe i st tab v).eval G.cut = .idle → ¬ 0 < (pe v).rem) ∧
      (∀ ty p, (stepFor P pe i st tab v).eval G.cut = .done ty p → ty < i + 1 ∧
        AttInv G P pe v ty p ∧
        ∃ Z, ((Function.update H i ro) ty).Z v = some Z ∧ ∀ a, p a ≠ 0 → a ∈ Z) := by
    intro v
    cases hs : st v with
    | idle =>
        rw [(step_idle hs).1]
        exact ⟨fun U m h => (by cases h), fun _ => hgood.idle v hs, fun ty p h => (by cases h)⟩
    | done ty p =>
        rw [(step_done hs).1]
        obtain ⟨hty, hatt, Z, hZ, hsupp⟩ := hgood.done v ty p hs
        refine ⟨fun U m h => (by cases h), fun h => (by cases h), fun ty' p' h => ?_⟩
        simp only [Status.done.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨by omega, hatt, Z, ?_, hsupp⟩
        rw [Function.update_of_ne (by omega)]; exact hZ
    | active U m =>
        have hA := hgood.act v U m hs
        obtain ⟨_, Z, hZ, hZl, hZU, hZcard, hqn, hqe⟩ := assign_spec hyp hpe hi1 hgood hs
        have hH'i : ((Function.update H i ro) i).Z v = some Z := by
          simp only [Function.update_self, ro]; exact hZ
        obtain ⟨hZb, hfacts⟩ := active_facts hyp hi1 hgood hs hZl hZcard
        by_cases hexc : IsExc P pe i v
        · rw [(step_exc hs hZ hexc).1]
          have hpos : 0 < ∑ u ∈ Z, unif (pe v).out u :=
            lt_of_lt_of_le (by have := hyp.two_le_s i hi1 hA.le_h; positivity) (hqe hexc)
          have hne := exists_mem_of_unif hpos
          have ha : (Z ∩ (pe v).out).toList.headD v ∈ Z ∩ (pe v).out := by
            obtain ⟨b, hb⟩ := hne
            cases hl : (Z ∩ (pe v).out).toList with
            | nil => rw [Finset.toList_eq_nil] at hl; rw [hl] at hb; simp at hb
            | cons c l =>
                rw [List.headD_cons]
                exact Finset.mem_toList.mp (by rw [hl]; exact List.mem_cons_self)
          refine ⟨fun U m h => (by cases h), fun h => (by cases h), fun ty p h => ?_⟩
          simp only [Status.done.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hi : i = 1 := hexc.1
          refine ⟨by omega, attInv_exc hyp hpe (Finset.mem_inter.mp ha).2, Z, ?_, ?_⟩
          · rw [← hi]; exact hH'i
          · intro b hb
            unfold point at hb
            split_ifs at hb with hba
            · rw [hba]; exact (Finset.mem_inter.mp ha).1
            · exact absurd rfl hb
        · obtain ⟨hTeq, hTge⟩ := hfacts hexc (hqn hexc)
          rw [← htab] at hTeq hTge
          have hμ0 := hA.mu_pos
          by_cases hlt : i < P.h
          · rw [(step_heavy hs hZ hexc hlt).1]
            have hs1 : 0 < P.s (i + 1) := by
              have := hyp.two_le_s (i + 1) (by omega) hlt; omega
            have hT0 : 0 ≤ tab v Z := by
              rw [hTeq]
              exact Finset.sum_nonneg fun u _ => omega_nonneg (G := G) (pe := pe) v u
            obtain ⟨hsome, hnone, _⟩ := heavy_spec (omega G pe v) (omega_nonneg v)
              (thr := tab v Z / P.s (i + 1)) (by positivity) (Finset.nodup_toList Z)
              (m := tab v Z) (by rw [Finset.toList_toFinset]; exact hTeq)
            cases hres : (heavy (tab v Z / P.s (i + 1)) Z.toList (tab v Z)).eval
                (sums (omega G pe v)) with
            | none =>
                have hcap := hnone hres
                refine ⟨fun U' m' h => ?_, fun h => (by cases h), fun ty p h => (by cases h)⟩
                simp only [Status.active.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                exact ⟨actInv_next hi1 hlt hTeq hTge hμ0 hZb
                  (fun u hu => hcap u (Finset.mem_toList.mpr hu)), hZ⟩
            | some a =>
                obtain ⟨haZ, hbig⟩ := hsome a hres
                refine ⟨fun U m h => (by cases h), fun h => (by cases h), fun ty p h => ?_⟩
                simp only [Status.done.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                refine ⟨by omega, attInv_heavy hyp hi1 hlt hTge hbig, Z, hH'i, fun b hb => ?_⟩
                unfold point at hb
                split_ifs at hb with hba
                · rw [hba]; exact Finset.mem_toList.mp haZ
                · exact absurd rfl hb
          · have hih : i = P.h := le_antisymm hA.le_h (not_lt.mp hlt)
            rw [(step_last hs hZ hexc hlt).1]
            refine ⟨fun U m h => (by cases h), fun h => (by cases h), fun ty p h => ?_⟩
            simp only [Status.done.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hTpos : 0 < tab v Z := lt_of_lt_of_le (div_pos hμ0 (by
              have := prodS_pos_of_le hyp hA.le_h
              positivity)) hTge
            obtain ⟨j, hj⟩ := hyp.r_pow
            obtain ⟨_, hsupp, _⟩ := select_spec (omega G pe v) (omega_nonneg v) hj hTeq hTpos
            refine ⟨by omega, ?_, Z, hH'i, hsupp⟩
            subst hih
            exact attInv_last hyp hTeq hTge hμ0 hZb
  refine ⟨fun v U m h => (key v).1 U m h |>.1, fun v h => (key v).2.1 h,
    fun v ty p h => (key v).2.2 ty p h, ?_⟩
  -- the parent sets of the next round are chosen subsets
  have hsub : parentsOf ro.next ⊆
      univ.biUnion fun v => (assign P pe i st tab v).toFinset := by
    intro U hU
    obtain ⟨v, m, hv⟩ := mem_parentsOf.mp hU
    have := ((key v).1 U m hv).2
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Option.mem_toFinset,
      Option.mem_def]
    exact ⟨v, this⟩
  calc (parentsOf ro.next).card ≤ _ := Finset.card_le_card hsub
    _ ≤ logLen (Fintype.card V) ^ i := chosen_card hi1 hgood
    _ = logLen (Fintype.card V) ^ (i + 1 - 1) := by rw [Nat.add_sub_cancel]


/-- `eq:pools`, first bound: `|C_i| ≤ n (5L)^i / P_i`. -/
theorem round_pool {i : ℕ} (hi1 : 1 ≤ i) {H : ℕ → RoundOut V} {st : V → Status V}
    (hgood : Good G P pe i H st) :
    ((poolOf ((roundProg P pe i st).eval G.cut).Z).card : ℝ) ≤
      Fintype.card V * (5 * logLen (Fintype.card V)) ^ i / prodS P.s i := by
  rw [roundProg_eval]
  set A := univ.biUnion fun v => (assign P pe i st (tabOf G.cut P pe i st) v).toFinset with hAdef
  have hA : A.card ≤ logLen (Fintype.card V) ^ i := chosen_card hi1 hgood
  have hmemA : ∀ Z, Z ∈ A ↔ ∃ v, assign P pe i st (tabOf G.cut P pe i st) v = some Z := by
    intro Z; simp [hAdef, Option.mem_def]
  have hZb : ∀ Z ∈ A, (Z.card : ℝ) ≤ 5 ^ i * Fintype.card V / prodS P.s i := by
    intro Z hZ
    obtain ⟨v, hv⟩ := (hmemA Z).mp hZ
    cases hs : st v with
    | idle => rw [assign_eq_none (by simp [hs, Status.parent])] at hv; cases hv
    | done ty p => rw [assign_eq_none (by simp [hs, Status.parent])] at hv; cases hv
    | active U m =>
        obtain ⟨_, Z', hZ', hZl, _, hZcard, _⟩ := assign_spec hyp hpe hi1 hgood hs
        rw [hZ'] at hv
        cases hv
        exact (active_facts hyp hi1 hgood hs hZl hZcard).1
  have hsub : poolOf (assign P pe i st (tabOf G.cut P pe i st)) ⊆ A.biUnion id := by
    intro u hu
    simp only [poolOf, Finset.mem_biUnion, Finset.mem_univ, true_and] at hu
    obtain ⟨v, hv⟩ := hu
    cases hZ : assign P pe i st (tabOf G.cut P pe i st) v with
    | none => rw [hZ] at hv; simp at hv
    | some Z =>
        rw [hZ] at hv
        exact Finset.mem_biUnion.mpr ⟨Z, (hmemA Z).mpr ⟨v, hZ⟩, hv⟩
  have hcard : ((A.biUnion id).card : ℝ) ≤ ∑ Z ∈ A, (Z.card : ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  calc ((poolOf (assign P pe i st (tabOf G.cut P pe i st))).card : ℝ)
      ≤ (A.biUnion id).card := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ Z ∈ A, (Z.card : ℝ) := hcard
    _ ≤ ∑ _Z ∈ A, (5 ^ i * Fintype.card V / prodS P.s i : ℝ) := Finset.sum_le_sum hZb
    _ = A.card * (5 ^ i * Fintype.card V / prodS P.s i) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (logLen (Fintype.card V) ^ i : ℕ) * (5 ^ i * Fintype.card V / prodS P.s i) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (by positivity)
    _ = Fintype.card V * (5 * logLen (Fintype.card V)) ^ i / prodS P.s i := by
        push_cast; rw [mul_pow]; ring

/-- `eq:pools`, second and third bounds, for a row active in round `i`: its chosen subset
`Z_v^i ⊆ U` has `|Z_v^i| ≤ 5^i n / P_i`, and unless it is a type-1 exception,
`T_v^i = ω_v(Z_v^i) ≥ μ_v / (2^i P_i)`. -/
theorem round_row {i : ℕ} (hi1 : 1 ≤ i) {H : ℕ → RoundOut V} {st : V → Status V}
    (hgood : Good G P pe i H st) {v : V} {U : Finset V} {m : ℝ} (hst : st v = .active U m) :
    ∃ Z, ((roundProg P pe i st).eval G.cut).Z v = some Z ∧ Z ⊆ U ∧
      (Z.card : ℝ) ≤ 5 ^ i * Fintype.card V / prodS P.s i ∧
      (¬ IsExc P pe i v → ((roundProg P pe i st).eval G.cut).tab v Z = ∑ u ∈ Z, omega G pe v u ∧
        (pe v).rem / (2 ^ i * prodS P.s i) ≤ ((roundProg P pe i st).eval G.cut).tab v Z) := by
  rw [roundProg_eval]
  obtain ⟨_, Z, hZ, hZl, hZU, hZcard, hqn, _⟩ := assign_spec hyp hpe hi1 hgood hst
  obtain ⟨hZb, hfacts⟩ := active_facts hyp hi1 hgood hst hZl hZcard
  exact ⟨Z, hZ, hZU, hZb, fun hexc => hfacts hexc (hqn hexc)⟩

omit [DecidableEq V] hyp hpe in
/-- `⌈log₂ k⌉ ≤ L` for `k ≤ n`. -/
theorem clog_le_logLen {k : ℕ} (hk : k ≤ Fintype.card V) :
    Nat.clog 2 k ≤ logLen (Fintype.card V) :=
  Nat.clog_mono_right 2 (by omega)

/-- The cost of round `i`: at most `3 Ccov s_i L` cut queries per row for the tables and
`3 s_{i+1} L` (depth test) or `3 (L + r)` (last round) for the rest. -/
theorem round_cost {i : ℕ} (hi1 : 1 ≤ i) {H : ℕ → RoundOut V} {st : V → Status V}
    (hgood : Good G P pe i H st) :
    (roundProg P pe i st).cost G.cut ≤
      Fintype.card V * (3 * (Ccov * P.s i * logLen (Fintype.card V)) +
      3 * (if i < P.h then P.s (i + 1) * logLen (Fintype.card V)
        else logLen (Fintype.card V) + P.r)) := by
  set L := logLen (Fintype.card V)
  rw [roundProg_cost, mul_add]
  have htab : ∀ v, (tableFor P pe i st v).cost G.cut ≤ 3 * (Ccov * P.s i * L) := by
    intro v
    refine (tableFor_cost (G := G)).trans ?_
    cases hs : st v with
    | idle => simp [Status.parent]
    | done ty p => simp [Status.parent]
    | active U m =>
        simp only [Status.parent, Option.elim]
        exact Nat.mul_le_mul_left 3 (assign_spec hyp hpe hi1 hgood hs).1
  have hstep : ∀ v, (stepFor P pe i st (tabOf G.cut P pe i st) v).cost G.cut ≤
      3 * (if i < P.h then P.s (i + 1) * L else L + P.r) := by
    intro v
    cases hs : st v with
    | idle => rw [(step_idle hs).2]; exact Nat.zero_le _
    | done ty p => rw [(step_done hs).2]; exact Nat.zero_le _
    | active U m =>
        have hA := hgood.act v U m hs
        obtain ⟨_, Z, hZ, hZl, hZU, hZcard, hqn, _⟩ := assign_spec hyp hpe hi1 hgood hs
        have hZn : Z.card ≤ Fintype.card V := Finset.card_le_univ Z
        by_cases hexc : IsExc P pe i v
        · rw [(step_exc hs hZ hexc).2]; exact Nat.zero_le _
        obtain ⟨hTeq, hTge⟩ := (active_facts hyp hi1 hgood hs hZl hZcard).2 hexc (hqn hexc)
        have hTpos : 0 < tabOf G.cut P pe i st v Z := lt_of_lt_of_le (div_pos hA.mu_pos (by
          have := prodS_pos_of_le hyp hA.le_h
          positivity)) hTge
        by_cases hlt : i < P.h
        · rw [ite_eq_left hlt]
          refine (step_heavy hs hZ hexc hlt).2.trans (Nat.mul_le_mul_left 3 ?_)
          have hs1 : 0 < P.s (i + 1) := by
            have := hyp.two_le_s (i + 1) (by omega) hlt; omega
          have hs1R : (0 : ℝ) < P.s (i + 1) := by exact_mod_cast hs1
          obtain ⟨_, _, hc⟩ := heavy_spec (omega G pe v) (omega_nonneg v)
            (thr := tabOf G.cut P pe i st v Z / P.s (i + 1)) (by positivity)
            (Finset.nodup_toList Z) (m := tabOf G.cut P pe i st v Z)
            (by rw [Finset.toList_toFinset]; exact hTeq)
          rw [Finset.length_toList] at hc
          set c := (heavy (tabOf G.cut P pe i st v Z / P.s (i + 1)) Z.toList
              (tabOf G.cut P pe i st v Z)).cost (sums (omega G pe v))
          set T := tabOf G.cut P pe i st v Z
          have hc' : (c : ℝ) ≤ P.s (i + 1) * Nat.clog 2 Z.card := by
            have h2 : T * c ≤ T * (P.s (i + 1) * Nat.clog 2 Z.card) := by
              have := mul_le_mul_of_nonneg_left hc hs1R.le
              calc T * c = P.s (i + 1) * (T / P.s (i + 1) * c) := by field_simp
                _ ≤ P.s (i + 1) * (T * Nat.clog 2 Z.card) := this
                _ = T * (P.s (i + 1) * Nat.clog 2 Z.card) := by ring
            exact le_of_mul_le_mul_left h2 hTpos
          have hcl : Nat.clog 2 Z.card ≤ L := clog_le_logLen hZn
          have : c ≤ P.s (i + 1) * Nat.clog 2 Z.card := by exact_mod_cast hc'
          exact this.trans (Nat.mul_le_mul_left _ hcl)
        · rw [ite_eq_right hlt]
          refine (step_last hs hZ hexc hlt).2.trans (Nat.mul_le_mul_left 3 ?_)
          obtain ⟨j, hj⟩ := hyp.r_pow
          obtain ⟨_, _, _, _, _, hc⟩ := select_spec (omega G pe v) (omega_nonneg v) hj hTeq hTpos
          have hcl : Nat.clog 2 Z.card ≤ L := clog_le_logLen hZn
          omega
  have h1 := Finset.sum_le_card_nsmul univ (fun v => (tableFor P pe i st v).cost G.cut) _
    (fun v _ => htab v)
  have h2 := Finset.sum_le_card_nsmul univ
    (fun v => (stepFor P pe i st (tabOf G.cut P pe i st) v).cost G.cut) _ (fun v _ => hstep v)
  simp only [smul_eq_mul, Finset.card_univ] at h1 h2
  exact Nat.add_le_add h1 h2

end RoundLemma


/-! ## All rounds -/

/-- The cost bound of round `i` (`round_cost`). -/
def roundBound (P : Params V) (Ccov : ℕ) (i : ℕ) : ℕ :=
  Fintype.card V * (3 * (Ccov * P.s i * logLen (Fintype.card V)) +
    3 * (if i < P.h then P.s (i + 1) * logLen (Fintype.card V)
      else logLen (Fintype.card V) + P.r))

section AllRounds

variable {G P pe}
variable {Ccov : ℕ} (hyp : Hyp P Ccov) (hpe : ∀ v, PeelSpec (G.w v) (P.s 1) (univ.erase v) (pe v))
include hyp hpe

/-- The invariant after each of the first `h` rounds, and their cost. -/
theorem rounds_good : ∀ k, k ≤ P.h →
    Good G P pe (k + 1) ((rounds P pe k).eval G.cut)
        (before pe ((rounds P pe k).eval G.cut) (k + 1)) ∧
      (rounds P pe k).cost G.cut ≤ ∑ j ∈ Finset.range k, roundBound P Ccov (j + 1)
  | 0, _ => by
      refine ⟨?_, by simp [rounds]⟩
      have : before pe ((rounds P pe 0).eval G.cut) (0 + 1) = initStatus pe := by simp [before]
      rw [this]; exact good_init hyp hpe _
  | k + 1, hk => by
      obtain ⟨hgood, hcost⟩ := rounds_good k (by omega)
      have heval := rounds_eval_succ G.cut P pe k
      have hbefore : before pe ((rounds P pe (k + 1)).eval G.cut) (k + 1 + 1) =
          ((roundProg P pe (k + 1) (before pe ((rounds P pe k).eval G.cut) (k + 1))).eval
            G.cut).next := by
        rw [heval]; simp [before]
      refine ⟨?_, ?_⟩
      · rw [hbefore, heval]
        exact round_good hyp hpe (by omega) hgood
      · rw [rounds_cost_succ, Finset.sum_range_succ]
        exact Nat.add_le_add hcost (round_cost hyp hpe (by omega) hgood)

omit hyp hpe in
/-- Round `j` of the final record, and the statuses before it. -/
theorem final_round {j : ℕ} (hj1 : 1 ≤ j) (hjh : j ≤ P.h) :
    (rounds P pe P.h).eval G.cut j =
        (roundProg P pe j (before pe ((rounds P pe (j - 1)).eval G.cut) j)).eval G.cut ∧
      before pe ((rounds P pe P.h).eval G.cut) j =
        before pe ((rounds P pe (j - 1)).eval G.cut) j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hm : P.h = k + 1 + (P.h - (k + 1)) := by omega
  have hm' : P.h = k + (P.h - k) := by omega
  refine ⟨?_, ?_⟩
  · rw [hm, ← rounds_eval_stable' G.cut P pe (k + 1) _ (k + 1) le_rfl, rounds_eval_succ,
      Function.update_self]
  · apply before_stable
    simp only [Nat.add_sub_cancel]
    rw [hm', ← rounds_eval_stable' G.cut P pe k _ k le_rfl]

end AllRounds

/-! ## Lemma 10 -/

/-- The bounds `eq:pools` of Lemma 10 and the facts about the construction used later: the
peeling guarantee of every row, `μ_v = ω_v(V)`, `d^R_v ≤ μ_v`, every vertex with positive
residual mass gets a type, `|C_i| ≤ n (5L)^i / P_i`, and for every row active in round `i`
(status `active U m`, parent `U`), `Z_v^i ⊆ U`, `|Z_v^i| ≤ 5^i n / P_i`, and unless it is a
type-1 exception, `T_v^i = ω_v(Z_v^i) ≥ μ_v / (2^i P_i)`. -/
structure Bounds (G : WeightedGraph V) (P : Params V) (o : Out V) : Prop where
  h_eq : o.h = P.h
  r_eq : o.r = P.r
  peel : ∀ v, PeelSpec (G.w v) (P.s 1) (univ.erase v) (o.pe v)
  mu_eq : ∀ v, o.μ v = ∑ u, resRow G v (o.pe v).out u
  deg_le : ∀ v, (G.subtract o.K).degree v ≤ o.μ v
  typed : ∀ v, 0 < o.μ v → 1 ≤ o.type v
  start : ∀ v, o.status 1 v = if 0 < o.μ v then .active univ (o.μ v) else .idle
  pool_card : ∀ i, 1 ≤ i → i ≤ P.h →
    ((o.pool i).card : ℝ) ≤ Fintype.card V * (5 * logLen (Fintype.card V)) ^ i / prodS P.s i
  row : ∀ i, 1 ≤ i → i ≤ P.h → ∀ v U m, o.status i v = .active U m →
    ∃ Z, o.Z i v = some Z ∧ Z ⊆ U ∧ (Z.card : ℝ) ≤ 5 ^ i * Fintype.card V / prodS P.s i ∧
      (¬ IsExc P o.pe i v → o.T i v = ∑ u ∈ Z, resRow G v (o.pe v).out u ∧
        o.μ v / (2 ^ i * prodS P.s i) ≤ o.T i v)

/-- The output of the construction. -/
theorem attach_eval (P : Params V) (o : Finset V → ℝ) :
    (attach P).eval o = ⟨(peelAll (P.s 1)).eval o,
      (rounds P ((peelAll (P.s 1)).eval o) P.h).eval o, P.h, P.r⟩ := by
  simp [attach]

/-- The cost of the construction: peeling and the `h` rounds. -/
theorem attach_cost (P : Params V) (o : Finset V → ℝ) :
    (attach P).cost o = (peelAll (P.s 1)).cost o +
      (rounds P ((peelAll (P.s 1)).eval o) P.h).cost o := by
  simp [attach]

/-- The arithmetic of the cost bound of Lemma 10. -/
theorem cost_arith (n L Ccov h r : ℕ) (s : ℕ → ℕ) (hL : n = 0 ∨ 1 ≤ L) (hh : 1 ≤ h) (c₁ : ℕ)
    (hc₁ : c₁ ≤ L) :
    n * (3 * (1 + 2 * s 1 * c₁)) + ∑ j ∈ Finset.range h, n * (3 * (Ccov * s (j + 1) * L) +
        3 * (if j + 1 < h then s (j + 1 + 1) * L else L + r)) ≤
      (3 * Ccov + 9) * n * (L * ∑ i ∈ Finset.Icc 1 h, s i + r + L) := by
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  set S := ∑ i ∈ Finset.Icc 1 (h' + 1), s i
  have hS : S = ∑ j ∈ Finset.range (h' + 1), s (j + 1) := by
    simp only [S]
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (f := s) (c := 1)]
    rfl
  have hS' : S = s 1 + ∑ j ∈ Finset.range h', s (j + 2) := by
    rw [hS, Finset.sum_range_succ', add_comm]
  have hif : ∑ j ∈ Finset.range (h' + 1), (if j + 1 < h' + 1 then s (j + 1 + 1) * L else L + r) =
      (∑ j ∈ Finset.range h', s (j + 2)) * L + (L + r) := by
    rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl _), Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by
      rw [ite_eq_left (by simp at hj; omega)]
  have hsum1 : ∑ j ∈ Finset.range (h' + 1), Ccov * s (j + 1) * L = Ccov * S * L := by
    rw [hS, Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hif, hsum1]
  set T := ∑ j ∈ Finset.range h', s (j + 2)
  have hT : s 1 + T = S := hS'.symm
  rcases hL with hn | hL
  · subst hn; simp
  · have h1 : n * (3 * (1 + 2 * s 1 * c₁)) ≤ n * (3 * L + 6 * S * L) := by
      apply Nat.mul_le_mul_left
      have : s 1 * c₁ ≤ S * L := Nat.mul_le_mul (by omega) hc₁
      nlinarith
    have h2 : n * (3 * (Ccov * S * L) + 3 * (T * L + (L + r))) ≤
        n * (3 * Ccov * S * L + 3 * S * L + 3 * L + 3 * r) := by
      apply Nat.mul_le_mul_left
      have : T * L ≤ S * L := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    calc n * (3 * (1 + 2 * s 1 * c₁)) + n * (3 * (Ccov * S * L) + 3 * (T * L + (L + r)))
        ≤ n * (3 * L + 6 * S * L) + n * (3 * Ccov * S * L + 3 * S * L + 3 * L + 3 * r) :=
          Nat.add_le_add h1 h2
      _ = n * ((3 * Ccov + 9) * (L * S) + 6 * L + 3 * r) := by ring
      _ ≤ n * ((3 * Ccov + 9) * (L * S) + (3 * Ccov + 9) * L + (3 * Ccov + 9) * r) := by
          apply Nat.mul_le_mul_left; nlinarith
      _ = (3 * Ccov + 9) * n * (L * S + r + L) := by ring


namespace Out

omit [DecidableEq V] in
/-- The type of an attached vertex. -/
theorem type_of_done {o : Out V} {v : V} {ty : ℕ} {q : V → ℝ} (h : o.final v = .done ty q) :
    o.type v = ty := by simp [Out.type, h]

omit [DecidableEq V] in
/-- The distribution of an attached vertex. -/
theorem p_of_done {o : Out V} {v : V} {ty : ℕ} {q : V → ℝ} (h : o.final v = .done ty q) :
    o.p v = q := by simp [Out.p, h]

omit [DecidableEq V] in
/-- A vertex without attachment has type `0`. -/
theorem type_of_idle {o : Out V} {v : V} (h : o.final v = .idle) : o.type v = 0 := by
  simp [Out.type, h]

omit [DecidableEq V] in
/-- A vertex without attachment has the zero distribution. -/
theorem p_of_idle {o : Out V} {v : V} (h : o.final v = .idle) : o.p v = fun _ => 0 := by
  simp [Out.p, h]

end Out

/-- **Lemma 10** (`lem:attach`). For parameters `h ≥ 1`, `s_1, …, s_h ≥ 2`, `r` a power of two
and public covering lists (`Hyp`), on the honest oracle `G.cut` the attachment construction
returns routing data valid for `G` with the loads `ℓ_i` of `eq:load` (`ell`: `d^R_v p_v(a) ≤
ℓ_{type v} w_G(v, a)`, point masses below type `h`, denominators `r`, representatives in the
pools), satisfies the bounds `eq:pools` (`Bounds`), and uses at most
`(3 Ccov + 9) · n · (L Σ_{i ≤ h} s_i + r + L)` cut queries, `n = |V|`, `L = ⌈log₂(2n)⌉`. -/
theorem attach_spec {Ccov : ℕ} (hyp : Hyp P Ccov) :
    ((attach P).eval G.cut).toRouteData.Valid G (ell P.h P.s P.r (Fintype.card V)) ∧
      Bounds G P ((attach P).eval G.cut) ∧
      (attach P).cost G.cut ≤ (3 * Ccov + 9) * Fintype.card V *
        (logLen (Fintype.card V) * ∑ i ∈ Finset.Icc 1 P.h, P.s i + P.r +
          logLen (Fintype.card V)) := by
  set pe := (peelAll (P.s 1)).eval G.cut with hpe_def
  have hs1 : 1 ≤ P.s 1 := by have := hyp.two_le_s 1 le_rfl hyp.one_le_h; omega
  have hpe : ∀ v, PeelSpec (G.w v) (P.s 1) (univ.erase v) (pe v) := fun v => by
    rw [hpe_def, peelAll_eval]; exact (peelRow_spec hs1 v).1
  set H := (rounds P pe P.h).eval G.cut with hH
  set o := (attach P).eval G.cut with ho
  have heval : o = ⟨pe, H, P.h, P.r⟩ := by rw [ho, attach_eval]
  obtain ⟨hgood, hcost⟩ := rounds_good hyp hpe P.h le_rfl
  have hfinal : o.final = before pe H (P.h + 1) := by rw [heval]; rfl
  have hfin : ∀ v, (o.final v = .idle ∧ ¬ 0 < (pe v).rem) ∨
      ∃ ty q, o.final v = .done ty q ∧ ty < P.h + 1 ∧ AttInv G P pe v ty q ∧
        ∃ Z, (H ty).Z v = some Z ∧ ∀ a, q a ≠ 0 → a ∈ Z := by
    intro v
    rw [hfinal]
    cases hf : before pe H (P.h + 1) v with
    | idle => exact Or.inl ⟨rfl, hgood.idle v hf⟩
    | active U m => exact absurd (hgood.act v U m hf).le_h (by omega)
    | done ty q => exact Or.inr ⟨ty, q, rfl, hgood.done v ty q hf⟩
  have hK : o.K = Kgraph pe := by rw [heval]; rfl
  have hdeg : ∀ v, (G.subtract o.K).degree v ≤ (pe v).rem := fun v => by
    rw [hK, mu_eq (hpe v)]; exact degree_subtract_le hpe v
  have hdeg0 : ∀ v, 0 ≤ (G.subtract o.K).degree v := fun v =>
    Finset.sum_nonneg fun u _ => (G.subtract o.K).nonneg v u
  have hpool : ∀ i, o.pool i = poolOf (H i).Z := fun i => by rw [heval]; rfl
  have hstatus : ∀ i, o.status i = before pe H i := fun i => by rw [heval]; rfl
  have hμ : ∀ v, o.μ v = (pe v).rem := fun v => by rw [heval]; rfl
  refine ⟨?_, ?_, ?_⟩
  · -- validity of the routing data
    obtain ⟨j, hj⟩ := hyp.r_pow
    refine ⟨fun u v => by show o.K.w u v ≤ G.w u v; rw [hK]; exact K_le hpe u v,
      by rw [heval]; exact hyp.one_le_h,
      by rw [heval]; show 0 < P.r; rw [hj]; exact Nat.two_pow_pos j, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v
      show o.type v ≤ o.h
      rw [heval] at hfin ⊢
      rcases hfin v with ⟨hf, _⟩ | ⟨ty, q, hf, _, hatt, _⟩
      · rw [Out.type_of_idle hf]; exact Nat.zero_le _
      · rw [Out.type_of_done hf]; exact hatt.ty_le
    · intro v hpos
      show 1 ≤ o.type v
      rcases hfin v with ⟨_, hneg⟩ | ⟨ty, q, hf, _, hatt, _⟩
      · exact absurd (lt_of_lt_of_le hpos (hdeg v)) hneg
      · rw [Out.type_of_done hf]; exact hatt.ty_pos
    · intro v a
      show 0 ≤ o.p v a
      rcases hfin v with ⟨hf, _⟩ | ⟨ty, q, hf, _, hatt, _⟩
      · rw [Out.p_of_idle hf]
      · rw [Out.p_of_done hf]; exact hatt.nonneg a
    · intro v hty
      show ∑ a, o.p v a = 1
      change 1 ≤ o.type v at hty
      rcases hfin v with ⟨hf, _⟩ | ⟨ty, q, hf, _, hatt, _⟩
      · rw [Out.type_of_idle hf] at hty; omega
      · rw [Out.p_of_done hf]; exact hatt.sum_one
    · intro v a hty hpa
      show a ∈ o.pool (o.type v)
      change 1 ≤ o.type v at hty
      change 0 < o.p v a at hpa
      rcases hfin v with ⟨hf, _⟩ | ⟨ty, q, hf, _, _, Z, hZ, hsupp⟩
      · rw [Out.type_of_idle hf] at hty; omega
      · rw [Out.type_of_done hf, hpool]
        rw [Out.p_of_done hf] at hpa
        simp only [poolOf, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨v, by rw [hZ]; exact hsupp a hpa.ne'⟩
    · intro v a hty
      show (G.subtract o.K).degree v * o.p v a ≤ ell P.h P.s P.r (Fintype.card V) (o.type v) *
        G.w v a
      change 1 ≤ o.type v at hty
      rcases hfin v with ⟨hf, _⟩ | ⟨ty, q, hf, _, hatt, _⟩
      · rw [Out.type_of_idle hf] at hty; omega
      · rw [Out.type_of_done hf, Out.p_of_done hf]
        exact (mul_le_mul_of_nonneg_right (hdeg v) (hatt.nonneg a)).trans (hatt.load a)
    · intro v hty hlt
      change 1 ≤ o.type v at hty
      change o.type v < o.h at hlt
      rcases hfin v with ⟨hf, _⟩ | ⟨ty, q, hf, _, hatt, _⟩
      · rw [Out.type_of_idle hf] at hty; omega
      · rw [Out.type_of_done hf] at hlt
        obtain ⟨a, ha⟩ := hatt.point (by rw [heval] at hlt; exact hlt)
        refine ⟨a, fun b => ?_⟩
        show o.p v b = _
        rw [Out.p_of_done hf, ha b]
        by_cases hb : b = a <;> simp [hb]
    · intro v a hty
      show ∃ k : ℕ, o.p v a = k / o.r
      change 1 ≤ o.type v at hty
      rcases hfin v with ⟨hf, _⟩ | ⟨ty, q, hf, _, hatt, _⟩
      · rw [Out.type_of_idle hf] at hty; omega
      · rw [Out.p_of_done hf, heval]; exact hatt.dyadic a
  · -- the bounds
    refine ⟨by rw [heval], by rw [heval], fun v => by rw [heval]; exact hpe v,
      fun v => by rw [hμ, heval]; exact mu_eq (hpe v), fun v => by rw [hμ]; exact hdeg v,
      ?_, ?_, ?_, ?_⟩
    · intro v hpos
      rw [hμ] at hpos
      rcases hfin v with ⟨_, hneg⟩ | ⟨ty, q, hf, _, hatt, _⟩
      · exact absurd hpos hneg
      · rw [Out.type_of_done hf]; exact hatt.ty_pos
    · intro v
      rw [hstatus, hμ]
      simp [before, initStatus]
    · intro i hi1 hih
      obtain ⟨hHi, hbef⟩ := final_round (G := G) (P := P) (pe := pe) hi1 hih
      obtain ⟨hgi, _⟩ := rounds_good hyp hpe (i - 1) (by omega)
      have hgi' : Good G P pe i ((rounds P pe (i - 1)).eval G.cut)
          (before pe ((rounds P pe (i - 1)).eval G.cut) i) := by
        have e : i - 1 + 1 = i := by omega
        rw [e] at hgi; exact hgi
      rw [hpool, hH, hHi]
      exact round_pool hyp hpe hi1 hgi'
    · intro i hi1 hih v U m hst
      obtain ⟨hHi, hbef⟩ := final_round (G := G) (P := P) (pe := pe) hi1 hih
      obtain ⟨hgi, _⟩ := rounds_good hyp hpe (i - 1) (by omega)
      have hgi' : Good G P pe i ((rounds P pe (i - 1)).eval G.cut)
          (before pe ((rounds P pe (i - 1)).eval G.cut) i) := by
        have e : i - 1 + 1 = i := by omega
        rw [e] at hgi; exact hgi
      rw [hstatus, hH, hbef] at hst
      obtain ⟨Z, hZ, hZU, hZc, hT⟩ := round_row hyp hpe hi1 hgi' hst
      have hOZ : o.Z i v = some Z := by
        show (o.H i).Z v = some Z
        rw [heval]; show (H i).Z v = some Z; rw [hH, hHi]; exact hZ
      have hOT : o.T i v = ((roundProg P pe i (before pe ((rounds P pe (i - 1)).eval G.cut) i)).eval
          G.cut).tab v Z := by
        show (((o.H i).Z v).elim 0 fun Z => (o.H i).tab v Z) = _
        rw [heval]; show (((H i).Z v).elim 0 fun Z => (H i).tab v Z) = _
        rw [hH, hHi, hZ]; rfl
      refine ⟨Z, hOZ, hZU, hZc, fun hexc => ?_⟩
      rw [hOT, hμ]
      have hpe' : o.pe = pe := by rw [heval]
      rw [hpe'] at hexc ⊢
      exact hT hexc
  · -- the cost
    rw [attach_cost]
    set n := Fintype.card V
    set L := logLen n
    have hpeel : (peelAll (P.s 1)).cost G.cut ≤ n * (3 * (1 + 2 * P.s 1 * Nat.clog 2 (n - 1))) := by
      rw [peelAll_cost]
      have := Finset.sum_le_card_nsmul univ (fun v => (peelRow (P.s 1) v).cost G.cut) _
        (fun v _ => (peelRow_spec (G := G) hs1 v).2)
      simpa only [smul_eq_mul, Finset.card_univ] using this
    have hL : n = 0 ∨ 1 ≤ L := by
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · exact Or.inl h0
      · exact Or.inr (Nat.clog_pos (by norm_num) (by omega))
    have hc₁ : Nat.clog 2 (n - 1) ≤ L := Nat.clog_mono_right 2 (by omega)
    calc (peelAll (P.s 1)).cost G.cut + (rounds P pe P.h).cost G.cut
        ≤ n * (3 * (1 + 2 * P.s 1 * Nat.clog 2 (n - 1))) +
            ∑ j ∈ Finset.range P.h, roundBound P Ccov (j + 1) := Nat.add_le_add hpeel hcost
      _ ≤ _ := cost_arith n L Ccov P.h P.r P.s hL hyp.one_le_h _ hc₁

end

end CutQueryComplexity.DeterministicSparsifier.Attach
