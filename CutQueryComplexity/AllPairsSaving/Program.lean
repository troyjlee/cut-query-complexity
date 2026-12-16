import CutQueryComplexity.AllPairsSaving.Groups
import CutQueryComplexity.AllPairsSaving.SinglePairEndpoint
import CutQueryComplexity.UnitSTMinCut.Guard
import CutQueryComplexity.TwoRespecting.ProgInterface

/-! # The deterministic all-pairs program ([LS] Theorem 1)

Milestone M5 of `docs/RANDOMIZED_GOMORY_HU_PLAN.md`, steps 1–6. Write `n = |V|`, `L = log 2n`,
`ε = 1/(L² + 4)` (`pairEps`), and let `H` be an explicit graph with
`(1 − ε) c_G ≤ c_H ≤ (1 + ε) c_G`.

Parameters: `k = max(2, ⌈n / L^{2/5}⌉)` (`apK`), `z = max(1, ⌊k/4⌋)` (`apZ`), the threshold
`w = 6(k + 3)` (`apW`), the pass parameters `θ = 18(k + 3) = 3w` (`apTheta`) and
`t = 1 + ⌊√θ⌋` (`apT`), the decoder parameters `M = 218·3n·t` (`apM`) and
`β = 14((3n)^{3/2} + M log 6n)` (`apBeta`).

`allPairsComp H`:

1. `H' = H/(1 − ε)` has `c_G ≤ c_{H'} ≤ 3 c_G` (`scaledSparsifier_quality`), and its padding has
   quality three on the padded graph (`padded_quality`);
2. the star stage on the triangle-padded graph (`starStage`, each padded query answered by one
   query, `padSubst`) gives `K = star G_pad q` with `q` respecting every friendly shore of value at
   most `w`; the upper table `up = upperTable K` is offline;
3. `groupStats` on the leaves `leafMap id H' z (3n)` gives degrees and outside degrees; the groups
   of high vertices are `groupsOf`; if there are more than `groupCap n z` of them the program
   stops (on a simple graph there never are, `card_groupsOf_le`);
4. `groupSolve` with the single-pair program `pairTree H` (M4) answers every pair of high vertices
   exactly (`groupSolve_correct`, `groupInv_groupsOf`); a pair with a low vertex is exact in `up`
   (`upperTable_exact_of_le`);
5. `tableTree` assembles the Gomory–Hu tree offline from the exact table (`tableTree_spec`).

`allPairsComp_correct`: on every simple graph with at least two vertices the output is a
Gomory–Hu tree. `allPairsComp_cost`: on every oracle at most `allCap V = 15n +
decBudget(Padded V, β) + 4n + (groupCap n z − 1)(pairBudget V + 1)` queries.

`checkedComp H` guards every raw reply (`UnitSTMinCut.Guard.guard`): a reply to `X` that is not
an integer in `[0, |X|·|Xᶜ|]` stops the run with the public default `none`
(`checkedComp_eval_of_reject`); on a simple graph the guard changes nothing
(`checkedComp_eval_honest`). `allPairsTree H` is the guarded program, read as a `Prog`
(`Search.Comp.toProg`) and compiled once with `Prog.toDTree` at `allCap V`
(`allPairsTree_eval`, `allPairsTree_correct`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CutQueryComplexity.AllPairsSaving

open WeightedGraph Finset AllPairsAudit AllPairs UnitGlobalMinCut GHReduction Search
open scoped Classical
noncomputable section

/-! ## Parameters -/

/-- `k = max(2, ⌈n / L^{2/5}⌉)`. -/
def apK (n : ℕ) : ℕ := max 2 ⌈(n : ℝ) / pairLog n ^ (2 / 5 : ℝ)⌉₊

/-- `z = max(1, ⌊k / 4⌋)`, the leaf size of the groups. -/
def apZ (n : ℕ) : ℕ := max 1 (apK n / 4)

/-- The friendliness threshold `w = 6(k + 3)`. -/
def apW (n : ℕ) : ℝ := 6 * ((apK n : ℝ) + 3)

/-- `θ = 18(k + 3) = 3w`. -/
def apTheta (n : ℕ) : ℕ := 18 * (apK n + 3)

/-- `t = 1 + ⌊√θ⌋`. -/
def apT (n : ℕ) : ℕ := 1 + Nat.sqrt (apTheta n)

/-- The small-family size `M = 218 N t`, `N = 3n`. -/
def apM (V : Type) [Fintype V] : ℕ := 218 * Fintype.card (Padded V) * apT (Fintype.card V)

/-- The decoder's log-size bound. -/
def apBeta (V : Type) [Fintype V] : ℝ :=
  14 * ((Fintype.card (Padded V) : ℝ) ^ (3 / 2 : ℝ) +
    apM V * Real.log (2 * Fintype.card (Padded V)))

theorem two_le_apK (n : ℕ) : 2 ≤ apK n := le_max_left _ _

theorem two_mul_apZ_le (n : ℕ) : 2 * apZ n ≤ apK n := by
  have := two_le_apK n
  unfold apZ
  rcases le_total 1 (apK n / 4) with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

theorem one_le_apT (n : ℕ) : 1 ≤ apT n := by unfold apT; omega

theorem apTheta_le_sq (n : ℕ) : (apTheta n : ℝ) ≤ (apT n : ℝ) * apT n := by
  have h := Nat.lt_succ_sqrt (apTheta n)
  have h' : apTheta n ≤ apT n * apT n := by unfold apT; nlinarith
  exact_mod_cast h'

theorem three_apW (n : ℕ) : 3 * apW n = (apTheta n : ℝ) := by
  simp only [apW, apTheta]; push_cast; ring

theorem apW_ge (n : ℕ) : 6 * ((apK n : ℝ) + 2) ≤ apW n := by
  unfold apW; linarith

/-! ## The scaled sparsifier -/

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `H' = H / (1 − ε)`. -/
def scaledSparsifier (H : WeightedGraph V) : WeightedGraph V :=
  H.scale (1 / (1 - pairEps (Fintype.card V)))
    (by have := pairEps_le (Fintype.card V); exact div_nonneg zero_le_one (by linarith))

/-- `c_G ≤ c_{H'} ≤ 3 c_G`. -/
theorem scaledSparsifier_quality {G H : WeightedGraph V}
    (hH : ∀ S : Finset V, (1 - pairEps (Fintype.card V)) * G.cut S ≤ H.cut S ∧
      H.cut S ≤ (1 + pairEps (Fintype.card V)) * G.cut S) :
    Quality G id (scaledSparsifier H) 3 := by
  intro T
  have h := hH T
  have hε := pairEps_le (Fintype.card V)
  have hε0 := pairEps_pos (Fintype.card V)
  have hpos : 0 < 1 - pairEps (Fintype.card V) := by linarith
  have hc := G.cut_nonneg T
  rw [pull_id_shore]
  simp only [scaledSparsifier, cut_scale]
  rw [one_div, ← div_eq_inv_mul]
  constructor
  · rw [le_div_iff₀ hpos]; linarith
  · rw [div_le_iff₀ hpos]; nlinarith

/-- Padding keeps quality three. -/
theorem padded_quality {G H : WeightedGraph V} (hq : Quality G id H 3) :
    Quality (paddedGraph G) id (paddedGraph H) 3 := by
  intro A
  have h := hq (originalShore A)
  rw [pull_id_shore] at h ⊢
  rw [padded_cut_eq, padded_cut_eq]
  have ht := triangleGraph.cut_nonneg A
  constructor <;> linarith [h.1, h.2]

/-! ## Answering padded queries -/

/-- One original query answers a padded query. -/
def padComp (A : Finset (Padded V)) : Comp (Finset V) ℝ ℝ :=
  Comp.query (originalShore A) fun a => Comp.pure (a + triangleGraph.cut A)

/-- A padded computation run on original queries. -/
def padSubst {β : Type} (c : Comp (Finset (Padded V)) ℝ β) : Comp (Finset V) ℝ β :=
  Comp.subst padComp c

theorem padSubst_eval {β : Type} (G : WeightedGraph V) (c : Comp (Finset (Padded V)) ℝ β) :
    (padSubst c).eval G.cut = c.eval (paddedGraph G).cut :=
  Comp.eval_subst _ _ _ (fun A => by simp [padComp, padded_cut_eq]) c

theorem padSubst_cost {β : Type} (c : Comp (Finset (Padded V)) ℝ β) (o : Finset V → ℝ) :
    (padSubst c).cost o ≤ c.cost (fun A => o (originalShore A) + triangleGraph.cut A) := by
  have h := Comp.cost_subst_le padComp o (fun A => o (originalShore A) + triangleGraph.cut A)
    (fun A => rfl) (k := 1) (fun A => by simp [padComp]) c
  unfold padSubst
  simpa using h

/-! ## The program -/

/-- The final table: the group answers on pairs of high vertices, the upper table elsewhere. -/
def finalTable (st : V → ℕ × ℕ) (w : ℝ) (up ans : Answers V) : Answers V := fun x y =>
  if w < (st x).1 + 2 ∧ w < (st y).1 + 2 then ans x y else up x y

/-- The leaves of the group partition. -/
abbrev apLeaves (H : WeightedGraph V) : V → V :=
  gLeaves (scaledSparsifier H) (apZ (Fintype.card V)) (3 * Fintype.card V)

/-- The star stage on the padded graph. -/
abbrev apStar (H : WeightedGraph V) : Comp (Finset V) ℝ (Option (WeightedGraph (Padded V ⊕ Padded V))) :=
  padSubst (starStage (paddedGraph (scaledSparsifier H)) (apT (Fintype.card V))
    (apTheta (Fintype.card V)) (apM V) (apBeta V))

/-- The groups from the statistics. -/
abbrev apGroups (H : WeightedGraph V) (st : V → ℕ × ℕ) : Finset (Finset V) :=
  groupsOf (apLeaves H) st (apW (Fintype.card V)) (apZ (Fintype.card V))

/-- The second half, from an explicit star. -/
def apRest (H : WeightedGraph V) (K : WeightedGraph (Padded V ⊕ Padded V)) :
    Comp (Finset V) ℝ (Option (CutTree V)) :=
  (groupStats (apLeaves H)).bind fun st =>
    if (apGroups H st).card ≤ groupCap (Fintype.card V) (apZ (Fintype.card V)) then
      (groupSolve (fun a b => ofTree (pairTree H a b)) (upperTable K) ((apGroups H st).card + 1)
          (apGroups H st)).map fun oans =>
        oans.bind fun ans => tableTree (finalTable st (apW (Fintype.card V)) (upperTable K) ans)
    else Comp.pure none

/-- **The deterministic all-pairs program** built from an explicit graph `H`. -/
def allPairsComp (H : WeightedGraph V) : Comp (Finset V) ℝ (Option (CutTree V)) :=
  (apStar H).bind fun oK => match oK with
    | none => Comp.pure none
    | some K => apRest H K

/-- The public cap. Irreducible; its value is `allCap_eq`. -/
@[irreducible] def allCap (V : Type) [Fintype V] : ℕ :=
  5 * Fintype.card (Padded V) + decBudget (Padded V) (apBeta V) + 4 * Fintype.card V +
    (groupCap (Fintype.card V) (apZ (Fintype.card V)) - 1) * (pairBudget V + 1)

theorem allCap_eq (V : Type) [Fintype V] :
    allCap V = 5 * Fintype.card (Padded V) + decBudget (Padded V) (apBeta V) +
      4 * Fintype.card V +
      (groupCap (Fintype.card V) (apZ (Fintype.card V)) - 1) * (pairBudget V + 1) := by
  unfold allCap; rfl

theorem apRest_cost (H : WeightedGraph V) (K : WeightedGraph (Padded V ⊕ Padded V))
    (o : Finset V → ℝ) :
    (apRest H K).cost o ≤ 4 * Fintype.card V +
      (groupCap (Fintype.card V) (apZ (Fintype.card V)) - 1) * (pairBudget V + 1) := by
  unfold apRest
  rw [Comp.cost_bind, groupStats_cost]
  split_ifs with hcap
  · rw [Comp.cost_map]
    have h := groupSolve_cost (fun a b => ofTree (pairTree H a b))
      (fun a b o => ofTree_cost o (pairTree H a b)) (upperTable K) o
      ((apGroups H ((groupStats (apLeaves H)).eval o)).card + 1)
      (apGroups H ((groupStats (apLeaves H)).eval o))
    have h2 := Nat.mul_le_mul_right (pairBudget V + 1) (Nat.sub_le_sub_right hcap 1)
    omega
  · simp

/-- **The cost**: at most `allCap V` queries on every oracle. -/
theorem allPairsComp_cost (H : WeightedGraph V) (o : Finset V → ℝ) :
    (allPairsComp H).cost o ≤ allCap V := by
  rw [allCap_eq]
  unfold allPairsComp
  rw [Comp.cost_bind]
  have h1 : (apStar H).cost o ≤ 5 * Fintype.card (Padded V) + decBudget (Padded V) (apBeta V) :=
    (padSubst_cost _ o).trans (starStage_cost _ _ _ _ _ _)
  rcases (apStar H).eval o with _ | K
  · simp only [Comp.cost_pure]; omega
  · have h2 := apRest_cost H K o
    simp only
    omega

/-- **The guarded program**: every raw reply is checked before it is used
(`UnitSTMinCut.Guard.guard`): a reply to `X` that is not an integer in `[0, |X|·|Xᶜ|]` stops the
run with the public default `none`. On a simple graph nothing changes (`checkedComp_eval_honest`). -/
def checkedComp (H : WeightedGraph V) : Comp (Finset V) ℝ (Option (CutTree V)) :=
  UnitSTMinCut.Guard.guard none (allPairsComp H)

theorem checkedComp_cost (H : WeightedGraph V) (o : Finset V → ℝ) :
    (checkedComp H).cost o ≤ allCap V :=
  (UnitSTMinCut.Guard.guard_cost_le none o _).trans (allPairsComp_cost H o)

theorem checkedComp_eval_honest (H : WeightedGraph V) {G : WeightedGraph V} (hG : Unweighted G) :
    (checkedComp H).eval G.cut = (allPairsComp H).eval G.cut :=
  UnitSTMinCut.Guard.guard_eval_honest none hG _

/-- A malformed raw reply in the actual run gives the public default `none`. -/
theorem checkedComp_eval_of_reject (H : WeightedGraph V) (o : Finset V → ℝ)
    (h : ∃ X a, (X, a) ∈ UnitSTMinCut.Guard.transcript o (allPairsComp H) ∧
      UnitSTMinCut.Guard.rawOk X a = false) :
    (checkedComp H).eval o = none :=
  UnitSTMinCut.Guard.guard_eval_of_reject none o _ h

/-- **The deterministic all-pairs tree**: the guarded program as a `Prog` (with the group calls'
adaptive recursion and its public fuel), compiled once with `Prog.toDTree` at the public cap. -/
def allPairsTree (H : WeightedGraph V) : DTree (Finset V) ℝ (Option (CutTree V)) (allCap V) :=
  (Prog.toDTree (checkedComp H).toProg (allCap V)).map Option.join

theorem allPairsTree_eval (H : WeightedGraph V) (o : Finset V → ℝ) :
    (allPairsTree H).eval o = (checkedComp H).eval o := by
  rw [allPairsTree, DTree.eval_map,
    Prog.toDTree_eval o _ _ (by rw [Comp.cost_toProg]; exact checkedComp_cost H o),
    Comp.eval_toProg]
  rfl

/-! ## Correctness -/

/-- **Correctness**: on every simple graph with at least two vertices, given `H` with
`(1 − ε) c_G ≤ c_H ≤ (1 + ε) c_G`, the output is a Gomory–Hu tree. -/
theorem allPairsComp_correct (hn : 2 ≤ Fintype.card V) (H : WeightedGraph V)
    {G : WeightedGraph V} (hG : Unweighted G)
    (hH : ∀ S : Finset V, (1 - pairEps (Fintype.card V)) * G.cut S ≤ H.cut S ∧
      H.cut S ≤ (1 + pairEps (Fintype.card V)) * G.cut S) :
    ∃ T, (allPairsComp H).eval G.cut = some T ∧ IsGomoryHuTree G T := by
  set n := Fintype.card V with hn_def
  have hq' := scaledSparsifier_quality hH
  have hqp := padded_quality hq'
  have hN : 2 ≤ Fintype.card (Padded V) := by rw [padded_card]; omega
  -- the star stage
  obtain ⟨q, hp, hstar⟩ := starStage_spec (padded_unweighted hG) hN (by norm_num : (0 : ℝ) ≤ 3)
    (one_le_apT n) hqp (w := apW n) (by rw [three_apW]) (Nat.cast_nonneg _)
    (apTheta_le_sq n) le_rfl le_rfl
  have hstar' : (apStar H).eval G.cut = some (star (paddedGraph G) q) := by
    rw [padSubst_eval]; exact hstar
  set K := star (paddedGraph G) q with hK
  set up := upperTable K with hup
  set ℓ := apLeaves H with hℓ
  set st := (groupStats ℓ).eval G.cut with hst
  set groups := apGroups H st with hgroups
  have hstat := groupStats_eval hG ℓ
  -- the group count and the invariant
  have hcount : groups.card ≤ groupCap n (apZ n) :=
    card_groupsOf_le hG hq' le_rfl (by positivity) (apW n)
  have hinv : GroupInv G up groups :=
    groupInv_groupsOf hG hq' le_rfl hp (apW_ge n) (two_mul_apZ_le n)
  -- the group calls
  have hsolve : ∀ a b, a ≠ b → ∃ S, (ofTree (pairTree H a b)).eval G.cut = some S ∧
      IsSTMinCut G a b S := by
    intro a b hab
    obtain ⟨S, hS, hmin⟩ := pairTree_correct hn H hab hG hH
    exact ⟨S, by rw [ofTree_eval]; exact hS, hmin⟩
  obtain ⟨ans, hans, hex⟩ := groupSolve_correct (fun a b => ofTree (pairTree H a b)) hsolve
    (upperTable_ok G q) (groups.card + 1) groups (Nat.lt_succ_self _) hinv
  rw [terminals_groupsOf] at hex
  -- the final table is good
  have hgood : allPairsGood G (finalTable st (apW n) up ans) := by
    intro x y hxy
    unfold finalTable
    split_ifs with hh
    · have hx : x ∈ highSet st (apW n) := by simp [highSet, hh.1]
      have hy : y ∈ highSet st (apW n) := by simp [highSet, hh.2]
      exact hex x hx y hy hxy
    · obtain ⟨S₀, hS₀⟩ := exists_st_minimum G hxy
      have hlow : G.cut S₀ ≤ apW n := by
        rw [not_and_or] at hh
        rcases hh with h | h
        · have h1 := (hstat x).1
          have h2 := st_cut_le_degree G hS₀
          push Not at h
          linarith
        · have h1 := (hstat y).1
          have h2 := st_cut_le_degree G (st_compl G hS₀)
          rw [G.cut_compl] at h2
          push Not at h
          linarith
      exact upperTable_exact_of_le hG hp hxy hS₀ hlow
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨T, hT, hGH⟩ := tableTree_spec G _ hgood
  refine ⟨T, ?_, hGH⟩
  unfold allPairsComp
  rw [Comp.eval_bind, hstar']
  simp only
  unfold apRest
  rw [Comp.eval_bind, ← hst, ite_eq_left hcount, Comp.eval_map, hans]
  simpa using hT

/-- **Correctness of the compiled tree** on every simple graph with at least two vertices. -/
theorem allPairsTree_correct (hn : 2 ≤ Fintype.card V) (H : WeightedGraph V)
    {G : WeightedGraph V} (hG : Unweighted G)
    (hH : ∀ S : Finset V, (1 - pairEps (Fintype.card V)) * G.cut S ≤ H.cut S ∧
      H.cut S ≤ (1 + pairEps (Fintype.card V)) * G.cut S) :
    ∃ T, (allPairsTree H).eval G.cut = some T ∧ IsGomoryHuTree G T := by
  rw [allPairsTree_eval, checkedComp_eval_honest H hG]
  exact allPairsComp_correct hn H hG hH

end

end CutQueryComplexity.AllPairsSaving
