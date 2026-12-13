import CutQueryComplexity.CanonicalST.Main
import CutQueryComplexity.UnitSTMinCut.Core
import CutQueryComplexity.UnitSTMinCut.Budget
import CutQueryComplexity.TwoRespecting.ProgInterface
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Theorem 2(c) without the all-pairs algorithm (det-sparsifier.tex, Remark 35)

`deterministic_st_three_halves_direct` has the statement of Theorem 2(c); its program finds the
target value itself, by testing midpoint targets with one phase each (Remark 35,
`rem:direct`). This module does not import the all-pairs development (`UnitAllPairsMinCut`),
so the program cannot use Theorem 2(b).
-/

/-! ## The program of Remark 35

`Direct.directProgram s t` is one public program (`Search.Comp`) for every vertex type `V`:

1. **Candidate shores.** The preprocessing of Section 8 at `D = ⌈√n L⌉`
   (`Core.prepProgram (Core.stDegree n)`; `Core.prep_stDegree`: `CoreSpec`, at most
   `24590 n^{3/2} L` queries on every answer function).
2. **Finding the value** (`rem:direct`). The search keeps the learned graph `J` and an upper
   bound `u` (`SearchState`), initially `J = K ∪ J₀` and `u = n − 1`, and `b = λ_J`
   (`lowerValue`, an integer computed offline from the explicit `J`). While the width
   `W = u − b` is positive it runs **one** phase (Lemma 34, `WeightedPhase.phase`) with
   `k = ⌈W/2⌉` (`deficitOf`) and target `f = b + k` (`targetOf`) (`test`). If the phase reports
   `refuted` (positive weight and a failure of the long-edge search, which proves `λ_G < f` by
   the variation argument, `WeightedPhase.phase_correct`) it sets `u = f − 1`; if it reports
   `success` (zero weight, `λ_J ≥ f − ⌊k/2⌋`) it keeps `u`. In both cases the learned edges are
   kept and `b` is recomputed (`update`). The width becomes at most `3W/4`
   (`test_correct`: `4 W' ≤ 3 W`), so the public fuel `n` suffices (`search_correct`).
3. **Output.** When `b = u` we have `λ_J = λ_G = u` (`final_spec`). The maximum flow of the
   explicit `J` (`Augmentation.maximumFlow`) is feasible in `G` with value `λ_G`; starting from
   `{s}`, residual reachability (`CanonicalST.Reachability.program`: closure under the known
   reverse arcs of the flow, bisection for an edge of `G` minus the flow edges leaving the set)
   gives the set of vertices reachable from `s` in the residual network, a minimum shore, and
   one more query gives its value (`finishComp`, `finishComp_correct`), with at most `13 n L`
   queries (`finishComp_cost_le`, `finishBudget_le_nL`). The reply is accepted only if it equals
   the learned value `u`; otherwise the output is the public default `defaultOutput`.

**Malformed replies.** Every raw reply must be possible for a simple graph: an integer in
`[0, |X| |Xᶜ|]` for the queried set `X` (`Guard.rawOk`). The preprocessing checks the three raw
replies of each rectangle (`Core.rectQ`, public default `0`), the phases check the three raw
replies of each rectangle of the long-edge search (`WeightedPhase.validRect`, outcome `invalid`),
and the output step and the whole program run under the raw-reply guard `Guard.guard` (`finishComp`,
`directProgram`): the first impossible reply anywhere, including inside the reused reachability
search, gives `defaultOutput`. On simple graphs the guard changes neither the output nor the
number of queries (`Guard.guard_eval_honest`, `Guard.guard_cost_honest`), and on every oracle it
asks at most as many queries (`Guard.guard_cost_le`).

**Cost.** On every answer function the search costs at most the phase budgets of the widths it
tests (`widthTrace`, `search_cost_le_trace`). On honest runs these widths contract by `3/4`
(`Contracting`, `widthTrace_spec`), so `Σ √W ≤ 8 √W₀` and, summing backwards from the last
test, `Σ 1/√W ≤ 8` (`sum_sqrt_le_contracting`, `sum_inv_sqrt_le_contracting`). Each phase,
whether it returns `success` or `refuted`, costs at most
`2^19 ((n²L²/D + nL²)/√k + nL√k)` (`phaseBudget_le_general`, valid also when `D > n`), with
`1/√k ≤ 2/√W` and `√k ≤ √W` for `k = ⌈W/2⌉` (`deficitOf_sqrt_bounds`). With
`n²L²/D ≤ n^{3/2}L`, `nL² ≤ 2 n^{3/2}L` (`logFactor_le_two_sqrt`: `L ≤ 2√n`) and `W₀ ≤ n`, the
search costs at most `2^19 · 56 · n^{3/2} L` (`search_cost_three_halves`), and the whole program
at most `2^25 n^{3/2} L` (`directProgram_cost_le`). The theorem converts the program to a
`Prog` (`Search.Comp.toProg`, same output and cost on every oracle) and compiles it once with
`Prog.toDTree` at the public budget `⌊2^25 n^{3/2} L⌋₊`.
-/

set_option autoImplicit false

namespace CutQueryComplexity.UnitSTMinCut

namespace Direct

open Finset WeightedGraph CanonicalST
open scoped Classical
noncomputable section

/-! ### Numerical facts -/

theorem sq_le_two_pow (m : ℕ) (hm : 4 ≤ m) : m ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
      rw [pow_succ 2 m]
      nlinarith

/-- `L² ≤ 4n` for `L = ⌈log₂ 2n⌉` and `n ≥ 1`. -/
theorem logFactor_sq_le {n : ℕ} (hn : 1 ≤ n) : logFactor n ^ 2 ≤ 4 * n := by
  have hlt : 2 ^ (logFactor n).pred < 2 * n :=
    Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
  have hL1 : 1 ≤ logFactor n := Nat.clog_pos (by norm_num) (by omega)
  obtain ⟨m, hm⟩ : ∃ m, logFactor n = m + 1 := ⟨logFactor n - 1, by omega⟩
  rw [hm, Nat.pred_succ] at hlt
  rw [hm]
  rcases (show m ≤ 1 ∨ m = 2 ∨ 3 ≤ m by omega) with h | h | h
  · have h2 : m + 1 ≤ 2 := by omega
    have : (m + 1) ^ 2 ≤ 4 := by nlinarith
    omega
  · subst h
    norm_num at hlt ⊢
    omega
  · have hsq := sq_le_two_pow (m + 1) (by omega)
    rw [pow_succ (2 : ℕ) m] at hsq
    omega

/-- `L ≤ 2√n`. -/
theorem logFactor_le_two_sqrt {n : ℕ} (hn : 1 ≤ n) : (logFactor n : ℝ) ≤ 2 * Real.sqrt n := by
  have h : ((logFactor n : ℝ)) ^ 2 ≤ 4 * n := by exact_mod_cast logFactor_sq_le hn
  have hs := Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have h0 := Real.sqrt_nonneg (n : ℝ)
  nlinarith [sq_nonneg ((logFactor n : ℝ) - 2 * Real.sqrt n)]

/-- `n L² ≤ 2 n^{3/2} L`. -/
theorem mul_logFactor_sq_le {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * (logFactor n : ℝ) ^ 2 ≤ 2 * ((n : ℝ) ^ (3 / 2 : ℝ) * logFactor n) := by
  have h := logFactor_le_two_sqrt hn
  rw [Budget.rpow_three_halves]
  have hx : 0 ≤ (n : ℝ) * logFactor n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h hx]

/-! ### The phase budget for every `D ≥ 1` -/

/-- `phaseBits + 1 ≤ 66 ((n/D)L + L + k)` for every `D ≥ 1` (the bounded case `D > n`
included). -/
theorem phaseBits_add_one_le_general {n D k : ℕ} (hn : 2 ≤ n) (hD : 1 ≤ D) :
    (WeightedPhase.phaseBits n D k : ℝ) + 1 ≤
      66 * ((n : ℝ) / D * logFactor n + logFactor n + k) := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hell : (1 : ℝ) ≤ logFactor n := by
    exact_mod_cast (show 1 ≤ logFactor n by have := logFactor_two_le hn; omega)
  have hc := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 64 * (n : ℝ) / D by positivity)).le
  have he : 64 * (n : ℝ) / D = 64 * ((n : ℝ) / D) := by ring
  have hceil : (⌈64 * (n : ℝ) / D⌉₊ : ℝ) ≤ 64 * ((n : ℝ) / D) + 1 := by linarith
  have h1 : (⌈64 * (n : ℝ) / D⌉₊ : ℝ) * logFactor n ≤
      (64 * ((n : ℝ) / D) + 1) * logFactor n :=
    mul_le_mul_of_nonneg_right hceil (by positivity)
  have hnd : 0 ≤ (n : ℝ) / D * logFactor n := by positivity
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold WeightedPhase.phaseBits
  push_cast
  nlinarith

/-- **The cost of one phase for every `D ≥ 1`** (Lemma 34, `lem:phase`):
`phaseBudget V D k ≤ 2^19 ((n²L²/D + nL²)/√k + nL√k)` for `2 ≤ n` and `1 ≤ k ≤ n`. -/
theorem phaseBudget_le_general (V : Type) [Fintype V] {D k : ℕ} (hn : 2 ≤ Fintype.card V)
    (hD : 1 ≤ D) (hk : 1 ≤ k) (hkn : k ≤ Fintype.card V) :
    (WeightedPhase.phaseBudget V D k : ℝ) ≤ 2 ^ 19 *
      (((Fintype.card V : ℝ) ^ 2 * (logFactor (Fintype.card V) : ℝ) ^ 2 / D +
          (Fintype.card V : ℝ) * (logFactor (Fintype.card V) : ℝ) ^ 2) * (1 / Real.sqrt k) +
        (Fintype.card V : ℝ) * logFactor (Fintype.card V) * Real.sqrt k) := by
  set n := Fintype.card V with hndef
  set L := logFactor n with hLdef
  have hn1 : 1 ≤ n := by omega
  have hs : (0 : ℝ) < Real.sqrt (k : ℝ) := lt_of_lt_of_le (by norm_num) (sqrt_nat_one_le hk)
  have hsn : Real.sqrt (k : ℝ) ≤ n := sqrt_nat_le hn1 hkn
  have hratio : (1 : ℝ) ≤ n / Real.sqrt (k : ℝ) := (le_div_iff₀ hs).mpr (by simpa using hsn)
  have hd := Augmentation.phaseDelta_pos hn1 hk
  have hf : (WeightedPhase.fuel V D k : ℝ) ≤ (4 / (Augmentation.phaseDelta n k : ℝ) + 1) *
      ((WeightedPhase.phaseBits n D k : ℝ) + 1) := by
    exact_mod_cast Phase.contractionFuel_le hd (WeightedPhase.phaseBits n D k)
  have hi : 4 / (Augmentation.phaseDelta n k : ℝ) + 1 ≤ 33 * (n : ℝ) / Real.sqrt (k : ℝ) := by
    have h := Augmentation.phaseDelta_four_div_le hn1 hk
    simp only [div_eq_mul_inv] at h hratio ⊢
    nlinarith
  have hb := phaseBits_add_one_le_general (k := k) hn hD
  have hfuel : (WeightedPhase.fuel V D k : ℝ) ≤ (33 * (n : ℝ) / Real.sqrt k) *
      (66 * ((n : ℝ) / D * L + L + k)) :=
    hf.trans (mul_le_mul hi hb (by positivity) (by positivity))
  have hstep : (Phase.stepBudget V k : ℝ) ≤ 228 * L := by
    exact_mod_cast phaseStepBudget_le V hn hk
  have hx : 0 ≤ ((n : ℝ) / Real.sqrt k) * ((n : ℝ) / D * L + L + k) * L := by positivity
  have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = k := Real.mul_self_sqrt (Nat.cast_nonneg k)
  have hkdiv : (k : ℝ) / Real.sqrt (k : ℝ) = Real.sqrt (k : ℝ) := by
    rw [div_eq_iff hs.ne', hsq]
  rw [WeightedPhase.phaseBudget, Nat.cast_mul]
  calc (WeightedPhase.fuel V D k : ℝ) * Phase.stepBudget V k
      ≤ ((33 * (n : ℝ) / Real.sqrt k) * (66 * ((n : ℝ) / D * L + L + k))) * (228 * L) :=
        mul_le_mul hfuel hstep (by positivity) (by positivity)
    _ = 496584 * (((n : ℝ) / Real.sqrt k) * ((n : ℝ) / D * L + L + k) * L) := by ring
    _ ≤ 2 ^ 19 * (((n : ℝ) / Real.sqrt k) * ((n : ℝ) / D * L + L + k) * L) :=
        mul_le_mul_of_nonneg_right (by norm_num) hx
    _ = 2 ^ 19 * (((n : ℝ) ^ 2 * (L : ℝ) ^ 2 / D + (n : ℝ) * (L : ℝ) ^ 2) * (1 / Real.sqrt k) +
          (n : ℝ) * L * ((k : ℝ) / Real.sqrt k)) := by ring
    _ = _ := by rw [hkdiv]

/-! ### Sums over widths that contract by `3/4` -/

/-- Widths that contract by `3/4` from one test to the next: `4 W_{i+1} ≤ 3 W_i`. -/
def Contracting (ws : List ℕ) : Prop := ws.IsChain (fun a b => 4 * b ≤ 3 * a)

theorem sqrt_le_of_contract {a b : ℕ} (h : 4 * b ≤ 3 * a) :
    Real.sqrt (b : ℝ) ≤ 7 / 8 * Real.sqrt (a : ℝ) := by
  rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (Nat.cast_nonneg a)]
  have hR : (4 : ℝ) * b ≤ 3 * a := by exact_mod_cast h
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  nlinarith

/-- `Σ √W ≤ 8 √W₀` over widths contracting by `3/4`. -/
theorem sum_sqrt_le_contracting : ∀ (ws : List ℕ), Contracting ws →
    (ws.map fun w : ℕ => Real.sqrt (w : ℝ)).sum ≤ 8 * Real.sqrt (ws.headD 0)
  | [], _ => by simp
  | w :: ws, h => by
      have htail : Contracting ws := (List.isChain_cons.mp h).2
      have ih := sum_sqrt_le_contracting ws htail
      have hhead : Real.sqrt (ws.headD 0 : ℝ) ≤ 7 / 8 * Real.sqrt (w : ℝ) := by
        cases ws with
        | nil =>
            simp only [List.headD_nil, Nat.cast_zero, Real.sqrt_zero]
            positivity
        | cons b l =>
            exact sqrt_le_of_contract (List.isChain_cons_cons.mp h).1
      simp only [List.map_cons, List.sum_cons, List.headD_cons]
      linarith

/-- Summing backwards from the last test: `Σ 1/√W ≤ 8 − 7/√W₀` over positive widths
contracting by `3/4`. -/
theorem sum_inv_sqrt_le_contracting : ∀ (w : ℕ) (ws : List ℕ), Contracting (w :: ws) →
    (∀ x ∈ w :: ws, 1 ≤ x) →
    ((w :: ws).map fun x : ℕ => 1 / Real.sqrt (x : ℝ)).sum ≤ 8 - 7 / Real.sqrt (w : ℝ)
  | w, [], _, hpos => by
      have hw : 1 ≤ w := hpos w (List.mem_singleton_self w)
      have hs := sqrt_nat_one_le hw
      have hsp : (0 : ℝ) < Real.sqrt (w : ℝ) := by linarith
      have h8 : 8 / Real.sqrt (w : ℝ) ≤ 8 := (div_le_iff₀ hsp).mpr (by nlinarith)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      have : 1 / Real.sqrt (w : ℝ) + 7 / Real.sqrt (w : ℝ) = 8 / Real.sqrt (w : ℝ) := by ring
      linarith
  | w, b :: l, h, hpos => by
      have hwb : 4 * b ≤ 3 * w := (List.isChain_cons_cons.mp h).1
      have htail : Contracting (b :: l) := (List.isChain_cons.mp h).2
      have ih := sum_inv_sqrt_le_contracting b l htail
        (fun x hx => hpos x (List.mem_cons_of_mem w hx))
      have hb : 1 ≤ b := hpos b (List.mem_cons_of_mem w (List.mem_cons_self ..))
      have hw : 1 ≤ w := hpos w (List.mem_cons_self ..)
      have hsb : (0 : ℝ) < Real.sqrt (b : ℝ) := lt_of_lt_of_le (by norm_num) (sqrt_nat_one_le hb)
      have hsw : (0 : ℝ) < Real.sqrt (w : ℝ) := lt_of_lt_of_le (by norm_num) (sqrt_nat_one_le hw)
      have hc := sqrt_le_of_contract hwb
      have hdiv : 8 / Real.sqrt (w : ℝ) ≤ 7 / Real.sqrt (b : ℝ) := by
        rw [div_le_div_iff₀ hsw hsb]
        linarith
      rw [List.map_cons, List.sum_cons]
      have : 1 / Real.sqrt (w : ℝ) + 7 / Real.sqrt (w : ℝ) = 8 / Real.sqrt (w : ℝ) := by ring
      linarith

/-- `Σ 1/√W ≤ 8` over positive widths contracting by `3/4`. -/
theorem sum_inv_sqrt_le_eight (ws : List ℕ) (h : Contracting ws)
    (hpos : ∀ x ∈ ws, 1 ≤ x) : (ws.map fun x : ℕ => 1 / Real.sqrt (x : ℝ)).sum ≤ 8 := by
  cases ws with
  | nil => simp
  | cons w ws =>
      have h1 := sum_inv_sqrt_le_contracting w ws h hpos
      have : 0 ≤ 7 / Real.sqrt (w : ℝ) := by positivity
      linarith

/-! ### The search of Remark 35 -/

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Remark 35's search state: the learned graph `J` and the upper bound `u` on `λ_G`. -/
structure SearchState (V : Type) where
  state : Phase.State V
  upper : ℕ

/-- `b = λ_J`, computed offline from the explicit learned graph (an integer on honest runs,
`lowerValue_cast`). -/
def lowerValue (A : CoreData V) (s t : V) (P : Phase.State V) : ℕ :=
  ⌊Augmentation.terminalValue (P.graph A) s t⌋₊

/-- The width `W = u − b`. -/
def width (A : CoreData V) (s t : V) (I : SearchState V) : ℕ :=
  I.upper - lowerValue A s t I.state

/-- The deficit parameter `k = ⌈W/2⌉`. -/
def deficitOf (W : ℕ) : ℕ := (W + 1) / 2

/-- The tested target `f = b + k`. -/
def targetOf (A : CoreData V) (s t : V) (I : SearchState V) : ℕ :=
  lowerValue A s t I.state + deficitOf (width A s t I)

/-- Remark 35's update: on `refuted` set `u = f − 1`, on `success` keep `u`; the learned edges
are kept in both cases. Other outcomes are malformed. -/
def update (A : CoreData V) (s t : V) (I : SearchState V) (r : Phase.Result V) :
    Option (SearchState V) :=
  match r.outcome with
  | .success => some ⟨r.state, I.upper⟩
  | .refuted => some ⟨r.state, targetOf A s t I - 1⟩
  | _ => none

/-- One test of Remark 35: **one** phase (Lemma 34) with target `f = b + ⌈W/2⌉`. -/
def test (A : CoreData V) (s t : V) (D : ℕ) (I : SearchState V) :
    Search.Comp (Finset V) ℝ (Option (SearchState V)) :=
  (WeightedPhase.phase A s t D (targetOf A s t I) (deficitOf (width A s t I)) I.state).map
    (update A s t I)

/-- The search of Remark 35 with public fuel: test while the width is positive. -/
def search (A : CoreData V) (s t : V) (D : ℕ) :
    ℕ → SearchState V → Search.Comp (Finset V) ℝ (Option (SearchState V))
  | 0, I => .pure (if width A s t I = 0 then some I else none)
  | r + 1, I =>
      if width A s t I = 0 then .pure (some I)
      else
        (test A s t D I).bind fun o =>
          match o with
          | none => .pure none
          | some I' => search A s t D r I'

/-- The honest invariant: `J ⊇ J₀` explicit inside `G` (`Phase.Invariant`), grown from the
initial state, and `λ_G ≤ u ≤ n − 1`. -/
structure SearchSpec (G : WeightedGraph V) (A : CoreData V) (s t : V) (P₀ : Phase.State V)
    (I : SearchState V) : Prop where
  invariant : Phase.Invariant G A I.state
  grows : (P₀.graph A).IsSubgraph (I.state.graph A)
  upper_ge : Augmentation.terminalValue G s t ≤ I.upper
  upper_le : I.upper ≤ Fintype.card V - 1

/-- On a unit learned graph, `b = λ_J` exactly. -/
theorem lowerValue_cast {A : CoreData V} {s t : V} {P : Phase.State V}
    (hunit : AllPairsAudit.Unweighted (P.graph A)) :
    (lowerValue A s t P : ℝ) = Augmentation.terminalValue (P.graph A) s t := by
  obtain ⟨z, hz⟩ := Augmentation.terminalValue_integer hunit s t
  have h0 := Augmentation.terminalValue_nonneg (P.graph A) s t
  have hz0 : 0 ≤ z := by
    rw [hz] at h0
    exact_mod_cast h0
  have hcast : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
    have hz' : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz0
    calc ((z.toNat : ℕ) : ℝ) = (((z.toNat : ℕ) : ℤ) : ℝ) := (Int.cast_natCast _).symm
      _ = (z : ℝ) := by rw [hz']
  unfold lowerValue
  rw [hz, ← hcast, Nat.floor_natCast]

/-- An integer `λ_G < f` gives `λ_G ≤ f − 1`. -/
theorem le_pred_of_lt {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G) {s t : V}
    {f : ℕ} (hf : 1 ≤ f) (h : Augmentation.terminalValue G s t < f) :
    Augmentation.terminalValue G s t ≤ ((f - 1 : ℕ) : ℝ) := by
  obtain ⟨z, hz⟩ := Augmentation.terminalValue_integer hG s t
  rw [hz] at h ⊢
  have hzf : z < (f : ℤ) := by exact_mod_cast h
  have hz' : z ≤ ((f - 1 : ℕ) : ℤ) := by push_cast [Nat.cast_sub hf]; omega
  exact_mod_cast hz'

/-- **One test** on an honest oracle (`rem:direct`): the outcome of the phase is `success` or
`refuted`, the invariant is kept, and the width contracts by `3/4`. -/
theorem test_correct {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G)
    {D : ℕ} {A : CoreData V} (hA : CoreSpec G D A) (hD : 2 ≤ D) {s t : V} (hst : s ≠ t)
    {P₀ : Phase.State V} {I : SearchState V} (hI : SearchSpec G A s t P₀ I)
    (hW : width A s t I ≠ 0) :
    ∃ I', (test A s t D I).eval G.cut = some I' ∧ SearchSpec G A s t P₀ I' ∧
      4 * width A s t I' ≤ 3 * width A s t I := by
  set b := lowerValue A s t I.state with hbdef
  set W := width A s t I with hWdef
  set k := deficitOf W with hkdef
  set f := targetOf A s t I with hfdef
  have hWeq : W = I.upper - b := rfl
  have hfeq : f = b + k := rfl
  have hkeq : k = (W + 1) / 2 := rfl
  have hbR : (b : ℝ) = Augmentation.terminalValue (I.state.graph A) s t :=
    lowerValue_cast hI.invariant.unit
  have hk1 : 1 ≤ k := by omega
  have hkf : k ≤ f := by omega
  have hfn : f ≤ Fintype.card V - 1 := by have := hI.upper_le; omega
  have hlower : Phase.Lower A I.state s t f k := by
    unfold Phase.Lower
    rw [← hbR, hfeq, Nat.cast_add]
    linarith
  have hspec := WeightedPhase.phase_correct hG hA hD hI.invariant hst hk1 hkf hfn hlower
  have heval : (test A s t D I).eval G.cut =
      update A s t I ((WeightedPhase.phase A s t D f k I.state).eval G.cut) := by
    rw [test, Search.Comp.eval_map]
  rw [heval]
  generalize (WeightedPhase.phase A s t D f k I.state).eval G.cut = r at hspec ⊢
  have hgrow : Augmentation.terminalValue (I.state.graph A) s t ≤
      Augmentation.terminalValue (r.state.graph A) s t :=
    Augmentation.terminalValue_mono hst hspec.grows
  have hb' : b ≤ lowerValue A s t r.state := by
    have hR : (b : ℝ) ≤ Augmentation.terminalValue (r.state.graph A) s t := by
      rw [hbR]
      exact hgrow
    exact Nat.le_floor hR
  cases ho : r.outcome with
  | success =>
      have hl : ((f - k / 2 : ℕ) : ℝ) ≤ Augmentation.terminalValue (r.state.graph A) s t := by
        simpa only [ho] using hspec.result
      have hfl : f - k / 2 ≤ lowerValue A s t r.state := Nat.le_floor hl
      refine ⟨⟨r.state, I.upper⟩, by simp [update, ho], ⟨hspec.invariant,
        fun u v => (hI.grows u v).trans (hspec.grows u v), hI.upper_ge, hI.upper_le⟩, ?_⟩
      change 4 * (I.upper - lowerValue A s t r.state) ≤ 3 * W
      omega
  | refuted =>
      have hlt : Augmentation.terminalValue G s t < f := by simpa only [ho] using hspec.result
      have hf1 : 1 ≤ f := by omega
      refine ⟨⟨r.state, f - 1⟩, by simp [update, ho, hfdef], ⟨hspec.invariant,
        fun u v => (hI.grows u v).trans (hspec.grows u v), le_pred_of_lt hG hf1 hlt,
        by change f - 1 ≤ Fintype.card V - 1; omega⟩, ?_⟩
      change 4 * (f - 1 - lowerValue A s t r.state) ≤ 3 * W
      omega
  | pending => exact False.elim (by simpa only [ho] using hspec.result)
  | invalid => exact False.elim (by simpa only [ho] using hspec.result)

/-- **The search** on an honest oracle: with fuel at least the width, it ends with width zero,
keeping the invariant. -/
theorem search_correct {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G)
    {D : ℕ} {A : CoreData V} (hA : CoreSpec G D A) (hD : 2 ≤ D) {s t : V} (hst : s ≠ t)
    {P₀ : Phase.State V} (r : ℕ) :
    ∀ {I : SearchState V}, SearchSpec G A s t P₀ I → width A s t I ≤ r →
      ∃ I', (search A s t D r I).eval G.cut = some I' ∧ SearchSpec G A s t P₀ I' ∧
        width A s t I' = 0 := by
  induction r with
  | zero =>
      intro I hI hW
      have hW0 : width A s t I = 0 := by omega
      exact ⟨I, by simp [search, hW0], hI, hW0⟩
  | succ r ih =>
      intro I hI hW
      by_cases hW0 : width A s t I = 0
      · exact ⟨I, by simp [search, hW0], hI, hW0⟩
      · obtain ⟨I', hI'eval, hI', hcon⟩ := test_correct hG hA hD hst hI hW0
        obtain ⟨If, hfeval, hfspec, hf0⟩ := ih hI' (by omega)
        refine ⟨If, ?_, hfspec, hf0⟩
        rw [search, ite_eq_right hW0, Search.Comp.eval_bind, hI'eval]
        exact hfeval

/-! ### Cost of the search -/

/-- The widths of the tests that `search r I` runs on the oracle `o`, in order. -/
def widthTrace (A : CoreData V) (s t : V) (D : ℕ) (o : Finset V → ℝ) :
    ℕ → SearchState V → List ℕ
  | 0, _ => []
  | r + 1, I =>
      if width A s t I = 0 then []
      else
        width A s t I ::
          match (test A s t D I).eval o with
          | none => []
          | some I' => widthTrace A s t D o r I'

theorem test_cost_le (A : CoreData V) (s t : V) (D : ℕ) (I : SearchState V)
    (o : Finset V → ℝ) :
    (test A s t D I).cost o ≤ WeightedPhase.phaseBudget V D (deficitOf (width A s t I)) := by
  rw [test, Search.Comp.cost_map]
  exact WeightedPhase.phase_cost_le _ _ _ _ _ _ _ _

/-- On every oracle, the search costs at most the phase budgets of the widths it tests. -/
theorem search_cost_le_trace (A : CoreData V) (s t : V) (D : ℕ) (o : Finset V → ℝ) (r : ℕ)
    (I : SearchState V) :
    (search A s t D r I).cost o ≤
      ((widthTrace A s t D o r I).map fun W =>
        WeightedPhase.phaseBudget V D (deficitOf W)).sum := by
  induction r generalizing I with
  | zero => simp [search]
  | succ r ih =>
      by_cases hW0 : width A s t I = 0
      · simp [search, widthTrace, hW0]
      · rw [search, ite_eq_right hW0, Search.Comp.cost_bind, widthTrace, ite_eq_right hW0,
          List.map_cons, List.sum_cons]
        have h1 := test_cost_le A s t D I o
        generalize (test A s t D I).eval o = res
        cases res with
        | none => simp only [Search.Comp.cost_pure, List.map_nil, List.sum_nil]; omega
        | some I' =>
            have h2 := ih I'
            simp only
            omega

/-- On honest runs the tested widths are positive, at most the initial width, and contract by
`3/4`. -/
theorem widthTrace_spec {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G)
    {D : ℕ} {A : CoreData V} (hA : CoreSpec G D A) (hD : 2 ≤ D) {s t : V} (hst : s ≠ t)
    {P₀ : Phase.State V} (r : ℕ) :
    ∀ {I : SearchState V}, SearchSpec G A s t P₀ I →
      Contracting (widthTrace A s t D G.cut r I) ∧
        ∀ W ∈ widthTrace A s t D G.cut r I, 1 ≤ W ∧ W ≤ width A s t I := by
  induction r with
  | zero =>
      intro I _
      exact ⟨List.isChain_nil, by simp [widthTrace]⟩
  | succ r ih =>
      intro I hI
      by_cases hW0 : width A s t I = 0
      · rw [widthTrace, ite_eq_left hW0]
        exact ⟨List.isChain_nil, by simp⟩
      · obtain ⟨I', hI'eval, hI', hcon⟩ := test_correct hG hA hD hst hI hW0
        obtain ⟨hchain, hmem⟩ := ih hI'
        rw [widthTrace, ite_eq_right hW0, hI'eval]
        refine ⟨List.IsChain.cons hchain ?_, ?_⟩
        · intro y hy
          have hy' := (hmem y (List.mem_of_mem_head? hy)).2
          omega
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨by omega, le_rfl⟩
          · have := hmem x hx
            omega

/-- For `k = ⌈W/2⌉`: `1/√k ≤ 2/√W` and `√k ≤ √W`. -/
theorem deficitOf_sqrt_bounds {W : ℕ} (hW : 1 ≤ W) :
    1 / Real.sqrt (deficitOf W : ℝ) ≤ 2 * (1 / Real.sqrt (W : ℝ)) ∧
      Real.sqrt (deficitOf W : ℝ) ≤ Real.sqrt (W : ℝ) := by
  have hk1 : 1 ≤ deficitOf W := by unfold deficitOf; omega
  have hkW : deficitOf W ≤ W := by unfold deficitOf; omega
  have hW4 : W ≤ 4 * deficitOf W := by unfold deficitOf; omega
  have hsk : (0 : ℝ) < Real.sqrt (deficitOf W : ℝ) :=
    lt_of_lt_of_le (by norm_num) (sqrt_nat_one_le hk1)
  have hsW : (0 : ℝ) < Real.sqrt (W : ℝ) := lt_of_lt_of_le (by norm_num) (sqrt_nat_one_le hW)
  refine ⟨?_, Real.sqrt_le_sqrt (by exact_mod_cast hkW)⟩
  have h2 : Real.sqrt (W : ℝ) ≤ 2 * Real.sqrt (deficitOf W : ℝ) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have : (W : ℝ) ≤ 4 * (deficitOf W : ℝ) := by exact_mod_cast hW4
    linarith
  rw [mul_one_div, div_le_div_iff₀ hsk hsW]
  linarith

/-- **The cost of the search** on honest runs, for every `D ≥ 2`:
at most `2^19 (16 (n²L²/D + nL²) + 8 nL √W₀)`. -/
theorem search_cost_le {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G)
    {D : ℕ} {A : CoreData V} (hA : CoreSpec G D A) (hD : 2 ≤ D) {s t : V} (hst : s ≠ t)
    (hn : 2 ≤ Fintype.card V) {P₀ : Phase.State V} (r : ℕ) {I : SearchState V}
    (hI : SearchSpec G A s t P₀ I) :
    ((search A s t D r I).cost G.cut : ℝ) ≤ 2 ^ 19 *
      (16 * ((Fintype.card V : ℝ) ^ 2 * (logFactor (Fintype.card V) : ℝ) ^ 2 / D +
          (Fintype.card V : ℝ) * (logFactor (Fintype.card V) : ℝ) ^ 2) +
        8 * ((Fintype.card V : ℝ) * logFactor (Fintype.card V)) *
          Real.sqrt (width A s t I : ℝ)) := by
  obtain ⟨hchain, hmem⟩ := widthTrace_spec hG hA hD hst r hI
  have hcost := search_cost_le_trace A s t D G.cut r I
  set ws := widthTrace A s t D G.cut r I with hws
  have hcostR : ((search A s t D r I).cost G.cut : ℝ) ≤
      (ws.map fun W => (WeightedPhase.phaseBudget V D (deficitOf W) : ℝ)).sum := by
    have h := (Nat.cast_le (α := ℝ)).mpr hcost
    rwa [Nat.cast_list_sum, List.map_map] at h
  set a : ℝ := (Fintype.card V : ℝ) ^ 2 * (logFactor (Fintype.card V) : ℝ) ^ 2 / D +
    (Fintype.card V : ℝ) * (logFactor (Fintype.card V) : ℝ) ^ 2 with ha
  set b : ℝ := (Fintype.card V : ℝ) * logFactor (Fintype.card V) with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hterm : ∀ W ∈ ws, (WeightedPhase.phaseBudget V D (deficitOf W) : ℝ) ≤
      2 ^ 19 * ((2 * a) * (1 / Real.sqrt (W : ℝ)) + b * Real.sqrt (W : ℝ)) := by
    intro W hW
    have hW1 := (hmem W hW).1
    have hkn : deficitOf W ≤ Fintype.card V := by
      have h1 := (hmem W hW).2
      have h2 := hI.upper_le
      unfold deficitOf
      unfold width at h1
      omega
    have hk1 : 1 ≤ deficitOf W := by unfold deficitOf; omega
    have h := phaseBudget_le_general V hn (by omega : 1 ≤ D) hk1 hkn
    obtain ⟨hinv, hsq⟩ := deficitOf_sqrt_bounds hW1
    calc (WeightedPhase.phaseBudget V D (deficitOf W) : ℝ)
        ≤ 2 ^ 19 * (a * (1 / Real.sqrt (deficitOf W : ℝ)) +
            b * Real.sqrt (deficitOf W : ℝ)) := by simpa only [ha, hb] using h
      _ ≤ 2 ^ 19 * ((2 * a) * (1 / Real.sqrt (W : ℝ)) + b * Real.sqrt (W : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith [mul_le_mul_of_nonneg_left hinv ha0, mul_le_mul_of_nonneg_left hsq hb0]
  have hsum := List.sum_le_sum hterm
  rw [List.sum_map_mul_left, List.sum_map_add, List.sum_map_mul_left,
    List.sum_map_mul_left] at hsum
  have hinv := sum_inv_sqrt_le_eight ws hchain (fun W hW => (hmem W hW).1)
  have hsq := sum_sqrt_le_contracting ws hchain
  have hhead : Real.sqrt (ws.headD 0 : ℝ) ≤ Real.sqrt (width A s t I : ℝ) := by
    apply Real.sqrt_le_sqrt
    have : ws.headD 0 ≤ width A s t I := by
      cases hc : ws with
      | nil => simp
      | cons x xs =>
          have := (hmem x (by rw [hc]; exact List.mem_cons_self ..)).2
          simpa using this
    exact_mod_cast this
  calc ((search A s t D r I).cost G.cut : ℝ)
      ≤ 2 ^ 19 * (2 * a * (ws.map fun W : ℕ => 1 / Real.sqrt (W : ℝ)).sum +
          b * (ws.map fun W : ℕ => Real.sqrt (W : ℝ)).sum) := hcostR.trans hsum
    _ ≤ 2 ^ 19 * (2 * a * 8 + b * (8 * Real.sqrt (width A s t I : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h1 := mul_le_mul_of_nonneg_left hinv (show 0 ≤ 2 * a by positivity)
        have hsq' : (ws.map fun W : ℕ => Real.sqrt (W : ℝ)).sum ≤
            8 * Real.sqrt (width A s t I : ℝ) :=
          hsq.trans (mul_le_mul_of_nonneg_left hhead (by norm_num))
        have h2 := mul_le_mul_of_nonneg_left hsq' hb0
        linarith
    _ = 2 ^ 19 * (16 * a + 8 * b * Real.sqrt (width A s t I : ℝ)) := by ring

/-! ### The whole program -/

/-- The public default output for malformed runs. -/
def defaultOutput : Output V := ⟨∅, 0, fun _ _ => 0⟩

/-- The output step of Remark 35 before the raw-reply guard: the maximum flow `g` of the explicit
`J`, residual reachability from `s` in `G` (`CanonicalST.Reachability.program`), and one query
for the value of the reached shore `S`. The final reply is accepted only if it equals the
search's learned value `u = λ_J`; otherwise the output is the public default. -/
def finishBody (A : CoreData V) (s t : V) (I : SearchState V) :
    Search.Comp (Finset V) ℝ (Output V) :=
  (WeightedPhase.ofDTree _
      (Reachability.program (Augmentation.maximumFlow (I.state.graph A) s t) s)).bind fun S =>
    (Search.Comp.ask S).map fun value =>
      if value = (I.upper : ℝ) then ⟨S, value, Augmentation.maximumFlow (I.state.graph A) s t⟩
      else defaultOutput

/-- **The output step of Remark 35**: `finishBody` under the raw-reply guard (`Guard.guard`):
an impossible raw reply in the reachability search or the final query, or a final reply different
from `u`, gives the public default `defaultOutput`. No extra query. -/
def finishComp (A : CoreData V) (s t : V) (I : SearchState V) :
    Search.Comp (Finset V) ℝ (Output V) :=
  Guard.guard defaultOutput (finishBody A s t I)

/-- The output step asks at most `finishBudget V` queries on every oracle. -/
theorem finishComp_cost_le (A : CoreData V) (s t : V) (I : SearchState V) (o : Finset V → ℝ) :
    (finishComp A s t I).cost o ≤ finishBudget V := by
  refine (Guard.guard_cost_le _ o _).trans ?_
  rw [finishBody, Search.Comp.cost_bind, Search.Comp.cost_map, Search.Comp.cost_ask,
    WeightedPhase.cost_ofDTree, finishBudget]
  have := DTree.cost_le (Reachability.program (Augmentation.maximumFlow (I.state.graph A) s t) s) o
  omega

/-- On every oracle the output step returns the public default or a value equal to the learned
natural number `u`: a malformed final reply is never copied into the output. -/
theorem finishComp_value (A : CoreData V) (s t : V) (I : SearchState V) (o : Finset V → ℝ) :
    (finishComp A s t I).eval o = defaultOutput ∨
      ((finishComp A s t I).eval o).value = (I.upper : ℝ) := by
  rcases Guard.guard_eval_cases defaultOutput o (finishBody A s t I) with h | h
  · rw [finishComp, h, finishBody, Search.Comp.eval_bind, Search.Comp.eval_map,
      Search.Comp.eval_ask]
    split_ifs with hv
    · exact Or.inr hv
    · exact Or.inl rfl
  · exact Or.inl (by rw [finishComp, h])

/-- **The output step on an honest oracle**: when `u = λ_J = λ_G`, every reply passes the
checks and the output is an original minimum shore, its value, and a feasible integral flow of
that value. -/
theorem finishComp_correct {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G)
    {A : CoreData V} {s t : V} (hst : s ≠ t) {P₀ : Phase.State V} {I : SearchState V}
    (hr : Decision.SearchSpec G A s t P₀ ⟨I.state, I.upper⟩) :
    OutputSpec G s t ((finishComp A s t I).eval G.cut) := by
  rw [finishComp, Guard.guard_eval_honest _ hG]
  set g := Augmentation.maximumFlow (I.state.graph A) s t with hgdef
  have hlearned : Augmentation.FlowSpec (I.state.graph A) s t
      (Augmentation.terminalValue (I.state.graph A) s t) g :=
    Augmentation.maximumFlow_spec _ hr.invariant.unit hst
  have hg := hlearned.mono hr.invariant.subgraph
  obtain ⟨hs, ht, hcut, hmin, -⟩ := Reachability.program_correct hG hst hg hr.learned_eq
  have hval : G.cut ((Reachability.program g s).eval G.cut) = (I.upper : ℝ) := by
    rw [hcut, hr.learned_eq]
    exact hr.value_eq.symm
  have heval : (finishBody A s t I).eval G.cut =
      ⟨(Reachability.program g s).eval G.cut,
        G.cut ((Reachability.program g s).eval G.cut), g⟩ := by
    rw [finishBody, Search.Comp.eval_bind, Search.Comp.eval_map, Search.Comp.eval_ask,
      WeightedPhase.eval_ofDTree, ← hgdef, ite_eq_left hval]
  rw [heval]
  refine ⟨hs, ht, rfl, hmin, ?_⟩
  change Augmentation.FlowSpec G s t (G.cut ((Reachability.program g s).eval G.cut)) g
  rw [hcut]
  exact hg

/-- The initial search state: `J = K ∪ J₀` and `u = n − 1`. -/
def initialState (A : CoreData V) : SearchState V :=
  ⟨Phase.State.initial A, Fintype.card V - 1⟩

/-- The program of Remark 35 before the raw-reply guard: preprocessing at `D = ⌈√n L⌉`, the
interval search with one phase per test (public fuel `n`), and the output by residual
reachability. -/
def directBody (s t : V) : Search.Comp (Finset V) ℝ (Output V) :=
  (Core.prepProgram (Core.stDegree (Fintype.card V))).bind fun A =>
    (search A s t (Core.stDegree (Fintype.card V)) (Fintype.card V) (initialState A)).bind
      fun o =>
        match o with
        | some I => finishComp A s t I
        | none => .pure defaultOutput

/-- **The program of Remark 35** (`rem:direct`): `directBody` under the raw-reply guard
(`Guard.guard`): the first impossible raw reply anywhere in the run (an integer outside
`[0, |X| |Xᶜ|]`, or a non-integer) gives the public default `defaultOutput`. -/
def directProgram (s t : V) : Search.Comp (Finset V) ℝ (Output V) :=
  Guard.guard defaultOutput (directBody s t)

/-- `finishBudget ≤ 13 n L`: the `O(nL)` queries of the output step. -/
theorem finishBudget_le_nL (V : Type) [Fintype V] (hn : 2 ≤ Fintype.card V) :
    (finishBudget V : ℝ) ≤ 13 * (Fintype.card V : ℝ) * logFactor (Fintype.card V) := by
  have hl : Nat.clog 2 (Fintype.card V) ≤ logFactor (Fintype.card V) :=
    clog_le_logFactor (Fintype.card V)
  have hL : 1 ≤ logFactor (Fintype.card V) := by
    have := logFactor_two_le hn
    omega
  have hnat : finishBudget V ≤ 13 * Fintype.card V * logFactor (Fintype.card V) := by
    unfold finishBudget Reachability.queryBudget Reachability.stepBudget searchDepth
    nlinarith
  exact_mod_cast hnat

/-- The initial state satisfies the honest invariant. -/
theorem initialState_spec {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G)
    {D : ℕ} {A : CoreData V} (hA : CoreSpec G D A) {s t : V} (hst : s ≠ t) :
    SearchSpec G A s t (Phase.State.initial A) (initialState A) := by
  refine ⟨Phase.initial_invariant hA, fun _ _ => le_rfl, ?_, le_rfl⟩
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
  exact le_pred_of_lt hG hn (terminalValue_lt_card hG hst)

/-- A final state of width zero has `u = λ_J = λ_G` (the hypothesis of `finishComp_correct`). -/
theorem final_spec {G : WeightedGraph V} {A : CoreData V} {s t : V} (hst : s ≠ t)
    {P₀ : Phase.State V} {I : SearchState V} (hI : SearchSpec G A s t P₀ I)
    (hW : width A s t I = 0) :
    Decision.SearchSpec G A s t P₀ ⟨I.state, I.upper⟩ := by
  have hb := lowerValue_cast (s := s) (t := t) hI.invariant.unit
  have hle : I.upper ≤ lowerValue A s t I.state := by unfold width at hW; omega
  have hleR : (I.upper : ℝ) ≤ Augmentation.terminalValue (I.state.graph A) s t := by
    rw [← hb]
    exact_mod_cast hle
  have hmono := Augmentation.terminalValue_mono hst hI.invariant.subgraph
  have hval : (I.upper : ℝ) = Augmentation.terminalValue G s t :=
    le_antisymm (hleR.trans hmono) hI.upper_ge
  exact ⟨hI.invariant, hI.grows, hval, le_antisymm hmono (hval ▸ hleR)⟩

/-- **Correctness of the program of Remark 35** on every simple graph: an original minimum
shore, its queried value, and a feasible integral flow of that value. -/
theorem directProgram_correct {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G)
    {s t : V} (hst : s ≠ t) (hn : 2 ≤ Fintype.card V) :
    OutputSpec G s t ((directProgram s t).eval G.cut) := by
  rw [directProgram, Guard.guard_eval_honest _ hG]
  obtain ⟨hD, -, -, hprep⟩ := Core.prep_stDegree (V := V) hn
  set D := Core.stDegree (Fintype.card V) with hDdef
  set A := (Core.prepProgram D).eval G.cut with hAdef
  have hA : CoreSpec G D A := hprep G hG
  have hI0 := initialState_spec hG hA hst
  have hW0 : width A s t (initialState A) ≤ Fintype.card V :=
    (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  obtain ⟨I, hIeval, hI, hIW⟩ := search_correct hG hA hD hst (Fintype.card V) hI0 hW0
  have hsearch := final_spec hst hI hIW
  have he : (directBody s t).eval G.cut = (finishComp A s t I).eval G.cut := by
    rw [directBody, Search.Comp.eval_bind, Search.Comp.eval_bind]
    rw [← hAdef, ← hDdef, hIeval]
  rw [he]
  exact finishComp_correct hG hst hsearch

/-- **The search at `D = ⌈√n L⌉`** costs at most `2^19 · 56 · n^{3/2} L` on honest runs. -/
theorem search_cost_three_halves {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G)
    {A : CoreData V} (hA : CoreSpec G (Core.stDegree (Fintype.card V)) A) {s t : V}
    (hst : s ≠ t) (hn : 2 ≤ Fintype.card V) {P₀ : Phase.State V} (r : ℕ) {I : SearchState V}
    (hI : SearchSpec G A s t P₀ I) :
    ((search A s t (Core.stDegree (Fintype.card V)) r I).cost G.cut : ℝ) ≤
      2 ^ 19 * 56 * ((Fintype.card V : ℝ) ^ (3 / 2 : ℝ) * logFactor (Fintype.card V)) := by
  have hD := Core.two_le_stDegree hn
  have h := search_cost_le hG hA hD hst hn r hI
  have h1 : (Fintype.card V : ℝ) ^ 2 * (logFactor (Fintype.card V) : ℝ) ^ 2 /
      Core.stDegree (Fintype.card V) ≤
        (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) * logFactor (Fintype.card V) :=
    Core.sq_div_stDegree_le (by omega)
  have h2 := mul_logFactor_sq_le (n := Fintype.card V) (by omega)
  have hWn : width A s t I ≤ Fintype.card V := by
    have := hI.upper_le
    unfold width
    omega
  have h3 : (Fintype.card V : ℝ) * logFactor (Fintype.card V) *
      Real.sqrt (width A s t I : ℝ) ≤
        (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) * logFactor (Fintype.card V) := by
    rw [Budget.rpow_three_halves]
    have hs : Real.sqrt (width A s t I : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hWn)
    have hx : 0 ≤ (Fintype.card V : ℝ) * logFactor (Fintype.card V) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hs hx]
  calc ((search A s t (Core.stDegree (Fintype.card V)) r I).cost G.cut : ℝ) ≤ _ := h
    _ ≤ 2 ^ 19 * (16 * ((Fintype.card V : ℝ) ^ (3 / 2 : ℝ) * logFactor (Fintype.card V) +
          2 * ((Fintype.card V : ℝ) ^ (3 / 2 : ℝ) * logFactor (Fintype.card V))) +
          8 * ((Fintype.card V : ℝ) ^ (3 / 2 : ℝ) * logFactor (Fintype.card V))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
    _ = _ := by ring

/-- **The cost of the program of Remark 35** on every simple graph: at most
`2^25 n^{3/2} L` queries (preprocessing `≤ 24590 n^{3/2}L`, search `≤ 2^19·56·n^{3/2}L`,
output `≤ 13 nL`). -/
theorem directProgram_cost_le {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G)
    {s t : V} (hst : s ≠ t) (hn : 2 ≤ Fintype.card V) :
    ((directProgram s t).cost G.cut : ℝ) ≤
      2 ^ 25 * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) * (Nat.clog 2 (2 * Fintype.card V) : ℝ) := by
  rw [directProgram, Guard.guard_cost_honest _ hG]
  obtain ⟨hD, -, hprepcost, hprep⟩ := Core.prep_stDegree (V := V) hn
  set D := Core.stDegree (Fintype.card V) with hDdef
  set A := (Core.prepProgram D).eval G.cut with hAdef
  have hA : CoreSpec G D A := hprep G hG
  have hI0 := initialState_spec hG hA hst
  have hW0 : width A s t (initialState A) ≤ Fintype.card V :=
    (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  obtain ⟨I, hIeval, hI, hIW⟩ := search_correct hG hA hD hst (Fintype.card V) hI0 hW0
  have hc : (directBody s t).cost G.cut =
      (Core.prepProgram D).cost G.cut +
        ((search A s t D (Fintype.card V) (initialState A)).cost G.cut +
          (finishComp A s t I).cost G.cut) := by
    rw [directBody, Search.Comp.cost_bind, Search.Comp.cost_bind]
    rw [← hAdef, ← hDdef, hIeval]
  have h1 := hprepcost G.cut
  have h2 := search_cost_three_halves hG hA hst hn (Fintype.card V) hI0
  have h3 : ((finishComp A s t I).cost G.cut : ℝ) ≤
      13 * (Fintype.card V : ℝ) * logFactor (Fintype.card V) := by
    exact (Nat.cast_le.mpr (finishComp_cost_le A s t I G.cut)).trans (finishBudget_le_nL V hn)
  have h4 : (Fintype.card V : ℝ) * logFactor (Fintype.card V) ≤
      (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) * logFactor (Fintype.card V) := by
    rw [Budget.rpow_three_halves]
    have hs := sqrt_nat_one_le (show 1 ≤ Fintype.card V by omega)
    have hx : 0 ≤ (Fintype.card V : ℝ) * logFactor (Fintype.card V) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hs hx]
  have hP : 0 ≤ (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) * logFactor (Fintype.card V) := by
    positivity
  have hprepR : ((Core.prepProgram D).cost G.cut : ℝ) ≤
      2 * 12295 * ((Fintype.card V : ℝ) ^ (3 / 2 : ℝ) * logFactor (Fintype.card V)) := by
    have h1' : ((Core.prepProgram D).cost G.cut : ℝ) ≤
        2 * (Core.prepConst : ℝ) * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) *
          (logFactor (Fintype.card V) : ℝ) := h1
    have hc' : (Core.prepConst : ℝ) = 12295 := by norm_num [Core.prepConst]
    rw [hc'] at h1'
    linarith
  rw [hc]
  push_cast
  change _ ≤ 2 ^ 25 * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) * (logFactor (Fintype.card V) : ℝ)
  nlinarith

end

end Direct

/-- **Remark 35** of det-sparsifier.tex (`rem:direct`): Theorem 2(c) by a program that finds
the target value directly. -/
theorem deterministic_st_three_halves_direct :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ s t : Fin n, s ≠ t →
      ∃ q : ℕ, (q : ℝ) ≤ C * (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.clog 2 (2 * n) : ℝ) ∧
        ∃ D : DTree (Finset (Fin n)) ℝ (Option (CanonicalST.Output (Fin n))) q,
          (∀ read, D.cost read ≤ q) ∧
          ∀ G : WeightedGraph (Fin n), AllPairsAudit.Unweighted G →
            ∃ out, D.eval G.cut = some out ∧ CanonicalST.OutputSpec G s t out := by
  refine ⟨2 ^ 25, by positivity, fun n hn s t hst => ?_⟩
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hn' : 2 ≤ Fintype.card (Fin n) := by rw [hcard]; exact hn
  refine ⟨⌊(2 : ℝ) ^ 25 * (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.clog 2 (2 * n) : ℝ)⌋₊,
    Nat.floor_le (by positivity), (Direct.directProgram s t).toProg.toDTree _,
    fun read => DTree.cost_le _ _, fun G hG => ?_⟩
  have hcost := Direct.directProgram_cost_le hG hst hn'
  rw [hcard] at hcost
  have hq : Prog.cost G.cut (Direct.directProgram s t).toProg ≤
      ⌊(2 : ℝ) ^ 25 * (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.clog 2 (2 * n) : ℝ)⌋₊ := by
    rw [Search.Comp.cost_toProg]
    exact Nat.le_floor hcost
  refine ⟨(Direct.directProgram s t).eval G.cut, ?_, Direct.directProgram_correct hG hst hn'⟩
  rw [Prog.toDTree_eval G.cut _ _ hq, Search.Comp.eval_toProg]

end CutQueryComplexity.UnitSTMinCut
