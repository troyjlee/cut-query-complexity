import CutQueryComplexity.CanonicalST.Budget
import CutQueryComplexity.StarContraction2022.Common.Basic
import CutQueryComplexity.Search.Comp
import CutQueryComplexity.UnitSTMinCut.Guard

/-! # One phase with integer shore weights (det-sparsifier.tex, Lemma 34)

This module proves Lemma 34 (`lem:phase`) of det-sparsifier.tex for the candidate shores of
Section 8 (`CanonicalST.canonicalFamily`: for each labeling of the core, the extension that
minimizes the crossing edges of the explicit outside graph `K`).

**Weights.** During a phase the target `f` and the deficit parameter `k ≥ 1` are fixed, and so is
the level `h = f − ⌊k/2⌋ − 1` (`level`). A candidate `S` gets the integer weight
`2^{h − c_J(S)}` if `c_J(S) ≤ h` and `0` otherwise (`shoreWeight`), where `c_J(S)` is the number of
learned edges crossing `S` (`crossCount`, equal to the cut of the explicit unit graph `J`,
`crossCount_eq_cut`). The potentials `φ_v` are the weighted means of `1_S(v)`, exact rationals
computed from the learned graph and the fixed family (`potential`); `φ_s = 0` and, for positive
total weight, `φ_t = 1` (`potential_eq_zero`, `potential_eq_one`).

**The four facts of the proof of Lemma 34.**
* A zero total certifies `λ_J ≥ h + 1 = f − ⌊k/2⌋` through the canonical family
  (`empty_success`), and a positive total gives a shore of value at most `h < f`
  (`weight_pos_le`).
* Jensen's inequality: `Σ_{uv ∈ E(J)} |φ_u − φ_v| ≤ E[c_J(S)] ≤ h` (`variation_le`).
* Initially the total weight is at most `2^k (2n)^{⌈64n/D⌉} ≤ 2^{phaseBits}`, with
  `phaseBits n D k = ⌈64n/D⌉·L + k`, `L = ⌈log₂ 2n⌉` (`totalWeight_le`, `weight_le_two_pow`); the
  shore count is the existing count of light candidates for every learned graph containing the
  seed graph `J₀` (`Counting.canonicalFamily_ambientPower_card_le`, the content of Lemma 31).
* Adding an unknown edge `uv` halves the weight of every shore crossing it or drops it to zero
  (`shoreWeight_addEdge_sep`), so the total falls by at least the fraction `|φ_u − φ_v| / 2`
  (`totalWeight_addEdge`, `potential_separation`), hence by `σ/4` when `|φ_u − φ_v| ≥ σ/2`
  (`totalWeight_contraction`).

**Finding the edge.** If the total is positive and `f ≤ λ_G`, sparse augmentation (Lemma 32,
`Augmentation.exists_sparse_augmentation`) and flow duality (`FlowSpec.variation_lower`) give an
unknown edge with `|φ_u − φ_v| ≥ σ = (⌊k/2⌋+1)/(2n⌈√k⌉)` (`exists_long_unknown_edge`, with
`σ = Augmentation.phaseDelta n k ≥ √k/(8n)` and `σ ≤ 1/2` since `k ≤ n − 1`). The long-edge search
(Lemma 33 on `G ∖ J`, `validLongEdge`) then returns an edge of difference at least `σ/2` with
`O(L)` queries; if it returns nothing, `λ_G < f` (`search_refutes`). It runs the tests and
bisections of `LongEdge.deletionLongEdge` (the search of `LongEdge.longEdge_correct`, each cut of
`G ∖ J` one original query minus the known cut of `J`), but every measurement is validated: each
raw reply of `G` must pass the raw-cut check `Guard.rawOk` (an integer in `[0, |Z| |Zᶜ|]` for
the queried set `Z`), and the rectangle of `G ∖ J` must be an integer in `[0, |X||Y|]`; any
failure makes the search return `none` (`validRect`, `residualDecode`, `validRect_sound`). On
honest runs it returns exactly what `LongEdge.deletionLongEdge` returns (`validLongEdge_eval`),
with no extra query.

**The program.** `phase A s t D f k P` runs at most `fuel V D k` steps
(`Phase.contractionFuel σ (phaseBits n D k)`, at most `(4/σ + 1)(phaseBits + 1)`). A step returns
`success` on zero total weight; otherwise it runs the validated long-edge search and adds the
returned edge through the public guard `Phase.learn` (core endpoints, new pair). The fuel is
public and every step costs at most `Phase.stepBudget V k` queries on every oracle
(`phase_cost_le`). Malformed answers end the run without inserting an edge: an impossible raw
reply, a fractional or out-of-range rectangle, or an edge rejected by the guard gives `invalid`,
and an answer consistent with no long edge gives `refuted` (`resolveValid`, `resolve`). On
honest runs the
outcome is `success` with `λ_{J'} ≥ f − ⌊k/2⌋`, or `refuted` with `λ_G < f` (`phase_correct`);
`refuted` is impossible when `f ≤ λ_G` (`lemma34`). By `Phase.contractionFuel_lt_one` a run never
exhausts its fuel with positive weight. The budget is
`phaseBudget V D k ≤ 2^19 (n/√k)((n/D)L + k)L` (`phaseBudget_le`, `lemma34_cost`), the bound
`O((n/√k)((n/D)L + k)L)` of Lemma 34.

**Deviations.** The paper's `k = f − λ_J` is the special case of the hypothesis `f − k ≤ λ_J`
(`Phase.Lower`) used by `phase_correct`; `lemma34` states the paper's form. The phase also reports
`refuted` instead of assuming `f ≤ λ_G`, as Remark 35 needs. The budget bound assumes
`2 ≤ D ≤ n` as the paper does ("for bounded `n` we learn the graph exactly"). The long-edge search
checks every raw reply and every rectangle (`validRect`), which the paper's honest-oracle analysis
does not need; the checks ask no extra query and change nothing on honest runs.
-/

set_option autoImplicit false

namespace CutQueryComplexity.UnitSTMinCut.WeightedPhase

open Finset WeightedGraph CanonicalST
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### Budgeted trees as programs -/

/-- A budgeted tree as an unbudgeted program with the same queries (the conversion of
`DeterministicSparsifier.Blocks.ofDTree`). -/
def ofDTree {I A O : Type} : (q : ℕ) → DTree I A O q → Search.Comp I A O
  | 0, o => .pure o
  | _ + 1, Sum.inl o => .pure o
  | q + 1, Sum.inr (i, next) => .query i fun a => ofDTree q (next a)

theorem run_ofDTree {I A O : Type} (o : I → A) :
    ∀ (q : ℕ) (T : DTree I A O q), (ofDTree q T).run o = DTree.run o T
  | 0, _ => rfl
  | _ + 1, Sum.inl _ => rfl
  | q + 1, Sum.inr (i, next) => by
      simp only [ofDTree, Search.Comp.run, DTree.run, run_ofDTree o q]

theorem eval_ofDTree {I A O : Type} (o : I → A) (q : ℕ) (T : DTree I A O q) :
    (ofDTree q T).eval o = T.eval o := by
  rw [Search.Comp.eval, run_ofDTree, DTree.eval]

theorem cost_ofDTree {I A O : Type} (o : I → A) (q : ℕ) (T : DTree I A O q) :
    (ofDTree q T).cost o = T.cost o := by
  rw [Search.Comp.cost, run_ofDTree, DTree.cost]

/-! ### Integer shore weights -/

/-- `c_J(S)`: the number of pairs leaving `S` with positive weight in the explicit graph `H`.
For a unit graph it is the cut value (`crossCount_eq_cut`). -/
def crossCount (H : WeightedGraph V) (S : Finset V) : ℕ := (Witness.knownPairs H S).card

theorem crossCount_eq_cut {H : WeightedGraph V} (hH : AllPairsAudit.Unweighted H)
    (S : Finset V) : (crossCount H S : ℝ) = H.cut S :=
  Witness.knownPairs_card_eq_cut hH S

/-- **Lemma 34**'s weight of a candidate shore: `2^{h − c_J(S)}` if `c_J(S) ≤ h`, else `0`. -/
def shoreWeight (H : WeightedGraph V) (h : ℕ) (S : Finset V) : ℕ :=
  if crossCount H S ≤ h then 2 ^ (h - crossCount H S) else 0

/-- The total weight of a family of shores. -/
def totalWeight (F : Finset (Finset V)) (H : WeightedGraph V) (h : ℕ) : ℕ :=
  ∑ S ∈ F, shoreWeight H h S

/-- The weight of the shores containing `v`. -/
def vertexWeight (F : Finset (Finset V)) (H : WeightedGraph V) (h : ℕ) (v : V) : ℕ :=
  ∑ S ∈ F, if v ∈ S then shoreWeight H h S else 0

/-- The weight of the shores separating `u` and `v`. -/
def separatedWeight (F : Finset (Finset V)) (H : WeightedGraph V) (h : ℕ) (u v : V) : ℕ :=
  ∑ S ∈ F, if Witness.Separates u v S then shoreWeight H h S else 0

/-- The potential `φ_v`: the weighted mean of `1_S(v)`, an exact rational computed from the
explicit graph and the fixed family (zero when the total weight is zero). -/
def potential (F : Finset (Finset V)) (H : WeightedGraph V) (h : ℕ) (v : V) : ℚ :=
  (vertexWeight F H h v : ℚ) / (totalWeight F H h : ℚ)

theorem shoreWeight_pos_iff (H : WeightedGraph V) (h : ℕ) (S : Finset V) :
    0 < shoreWeight H h S ↔ crossCount H S ≤ h := by
  unfold shoreWeight
  split_ifs with hc
  · exact ⟨fun _ => hc, fun _ => by positivity⟩
  · exact ⟨fun h0 => absurd h0 (lt_irrefl 0), fun h1 => absurd h1 hc⟩


theorem shoreWeight_eq_zero_iff (H : WeightedGraph V) (h : ℕ) (S : Finset V) :
    shoreWeight H h S = 0 ↔ h < crossCount H S := by
  constructor
  · intro h0
    by_contra hc
    have hp := (shoreWeight_pos_iff H h S).mpr (not_lt.mp hc)
    omega
  · intro hc
    unfold shoreWeight
    rw [ite_eq_right (by omega)]

theorem totalWeight_eq_zero_iff (F : Finset (Finset V)) (H : WeightedGraph V) (h : ℕ) :
    totalWeight F H h = 0 ↔ ∀ S ∈ F, h < crossCount H S := by
  unfold totalWeight
  rw [Finset.sum_eq_zero_iff]
  exact forall₂_congr fun S _ => shoreWeight_eq_zero_iff H h S

theorem totalWeight_pos_iff (F : Finset (Finset V)) (H : WeightedGraph V) (h : ℕ) :
    0 < totalWeight F H h ↔ ∃ S ∈ F, crossCount H S ≤ h := by
  rw [Nat.pos_iff_ne_zero, Ne, totalWeight_eq_zero_iff]
  push Not
  rfl

theorem vertexWeight_le_totalWeight (F : Finset (Finset V)) (H : WeightedGraph V) (h : ℕ)
    (v : V) : vertexWeight F H h v ≤ totalWeight F H h :=
  sum_le_sum fun S _ => by split_ifs <;> simp

theorem potential_nonneg (F : Finset (Finset V)) (H : WeightedGraph V) (h : ℕ) (v : V) :
    0 ≤ potential F H h v := by
  unfold potential
  positivity

theorem potential_le_one (F : Finset (Finset V)) (H : WeightedGraph V) (h : ℕ) (v : V) :
    potential F H h v ≤ 1 := by
  unfold potential
  by_cases hz : totalWeight F H h = 0
  · simp [hz]
  · have hp : (0 : ℚ) < totalWeight F H h := by exact_mod_cast Nat.pos_of_ne_zero hz
    rw [div_le_one hp]
    exact_mod_cast vertexWeight_le_totalWeight F H h v

/-- `φ_s = 0` when no shore of the family contains `s`. -/
theorem potential_eq_zero (F : Finset (Finset V)) (H : WeightedGraph V) (h : ℕ) {s : V}
    (hs : ∀ S ∈ F, s ∉ S) : potential F H h s = 0 := by
  have hv : vertexWeight F H h s = 0 := sum_eq_zero fun S hS => ite_eq_right (hs S hS)
  simp [potential, hv]

/-- `φ_t = 1` when every shore contains `t` and the total weight is positive. -/
theorem potential_eq_one (F : Finset (Finset V)) (H : WeightedGraph V) (h : ℕ) {t : V}
    (ht : ∀ S ∈ F, t ∈ S) (hW : 0 < totalWeight F H h) : potential F H h t = 1 := by
  have he : vertexWeight F H h t = totalWeight F H h :=
    sum_congr rfl fun S hS => ite_eq_left (ht S hS)
  have hc : (totalWeight F H h : ℚ) ≠ 0 := by exact_mod_cast hW.ne'
  simp [potential, he, hc]

theorem potential_mul_totalWeight (F : Finset (Finset V)) (H : WeightedGraph V) (h : ℕ)
    (v : V) (hW : totalWeight F H h ≠ 0) :
    potential F H h v * totalWeight F H h = vertexWeight F H h v := by
  have hc : (totalWeight F H h : ℚ) ≠ 0 := by exact_mod_cast hW
  exact div_mul_cancel₀ _ hc

/-- The weight on shores separating `u` and `v` is at least `|φ_u − φ_v|` times the total. -/
theorem potential_separation (F : Finset (Finset V)) (H : WeightedGraph V) (h : ℕ) (u v : V) :
    |potential F H h u - potential F H h v| * totalWeight F H h ≤
      separatedWeight F H h u v := by
  by_cases hW : totalWeight F H h = 0
  · simp [hW]
  · have hpos : (0 : ℚ) < totalWeight F H h := by exact_mod_cast Nat.pos_of_ne_zero hW
    calc |potential F H h u - potential F H h v| * totalWeight F H h
        = |(potential F H h u - potential F H h v) * totalWeight F H h| := by
          rw [abs_mul, abs_of_pos hpos]
      _ = |(vertexWeight F H h u : ℚ) - vertexWeight F H h v| := by
          rw [sub_mul, potential_mul_totalWeight _ _ _ _ hW, potential_mul_totalWeight _ _ _ _ hW]
      _ = |∑ S ∈ F, ((if u ∈ S then (shoreWeight H h S : ℚ) else 0) -
            (if v ∈ S then (shoreWeight H h S : ℚ) else 0))| := by
          simp only [vertexWeight, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, sum_sub_distrib]
      _ ≤ ∑ S ∈ F, |(if u ∈ S then (shoreWeight H h S : ℚ) else 0) -
            (if v ∈ S then (shoreWeight H h S : ℚ) else 0)| := abs_sum_le_sum_abs _ _
      _ = ∑ S ∈ F, (if Witness.Separates u v S then (shoreWeight H h S : ℚ) else 0) := by
          apply sum_congr rfl
          intro S _
          by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [Witness.Separates, hu, hv]
      _ = separatedWeight F H h u v := by
          simp only [separatedWeight, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]

/-- **Jensen's inequality** of Lemma 34: `Σ_{uv ∈ E(J)} |φ_u − φ_v| ≤ E[c_J(S)] ≤ h`, the
expectation over the shore distribution with the weights; every shore of positive weight has
`c_J(S) ≤ h`. -/
theorem variation_le (F : Finset (Finset V)) {H : WeightedGraph V}
    (hH : AllPairsAudit.Unweighted H) (h : ℕ) (hW : 0 < totalWeight F H h) :
    Augmentation.variation H (fun v => (potential F H h v : ℝ)) ≤ h := by
  set W : ℕ := totalWeight F H h with hWdef
  set φ : V → ℝ := fun v => (potential F H h v : ℝ) with hφ
  have hWpos : (0 : ℝ) < W := by exact_mod_cast hW
  have hj (u v : V) : |φ u - φ v| * W ≤ separatedWeight F H h u v := by
    have hcast := (Rat.cast_le (K := ℝ)).mpr (potential_separation F H h u v)
    simpa only [φ, W, Rat.cast_mul, Rat.cast_abs, Rat.cast_sub, Rat.cast_natCast] using hcast
  have hsep (u v : V) : (separatedWeight F H h u v : ℝ) =
      ∑ S ∈ F, (shoreWeight H h S : ℝ) *
        (if Witness.Separates u v S then (1 : ℝ) else 0) := by
    simp only [separatedWeight, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, mul_ite, mul_one,
      mul_zero]
  have hright : (∑ u, ∑ v, H.w u v * (separatedWeight F H h u v : ℝ)) =
      2 * ∑ S ∈ F, (shoreWeight H h S : ℝ) * H.cut S := by
    calc (∑ u, ∑ v, H.w u v * (separatedWeight F H h u v : ℝ))
        = ∑ u, ∑ v, ∑ S ∈ F, (shoreWeight H h S : ℝ) *
            (H.w u v * (if Witness.Separates u v S then (1 : ℝ) else 0)) := by
          apply sum_congr rfl; intro u _
          apply sum_congr rfl; intro v _
          rw [hsep, mul_sum]
          apply sum_congr rfl; intro S _
          ring
      _ = ∑ u, ∑ S ∈ F, ∑ v, (shoreWeight H h S : ℝ) *
            (H.w u v * (if Witness.Separates u v S then (1 : ℝ) else 0)) :=
          sum_congr rfl fun u _ => sum_comm
      _ = ∑ S ∈ F, ∑ u, ∑ v, (shoreWeight H h S : ℝ) *
            (H.w u v * (if Witness.Separates u v S then (1 : ℝ) else 0)) := sum_comm
      _ = ∑ S ∈ F, (shoreWeight H h S : ℝ) * (2 * H.cut S) := by
          apply sum_congr rfl; intro S _
          rw [← Augmentation.cut_separation_sum H S, mul_sum]
          apply sum_congr rfl; intro u _
          rw [mul_sum]
      _ = 2 * ∑ S ∈ F, (shoreWeight H h S : ℝ) * H.cut S := by
          rw [mul_sum]
          apply sum_congr rfl; intro S _
          ring
  have hcut : ∀ S ∈ F, (shoreWeight H h S : ℝ) * H.cut S ≤ (shoreWeight H h S : ℝ) * h := by
    intro S _
    by_cases hp : 0 < shoreWeight H h S
    · have hc := (shoreWeight_pos_iff H h S).mp hp
      rw [← crossCount_eq_cut hH]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (Nat.cast_nonneg _)
    · have h0 : shoreWeight H h S = 0 := by omega
      simp [h0]
  have hsum : ∑ S ∈ F, (shoreWeight H h S : ℝ) * H.cut S ≤ W * h := by
    calc ∑ S ∈ F, (shoreWeight H h S : ℝ) * H.cut S
        ≤ ∑ S ∈ F, (shoreWeight H h S : ℝ) * h := sum_le_sum hcut
      _ = W * h := by
          simp only [W, totalWeight, Nat.cast_sum, sum_mul]
  have hleft : (∑ u, ∑ v, H.w u v * |φ u - φ v|) * W ≤
      ∑ u, ∑ v, H.w u v * (separatedWeight F H h u v : ℝ) := by
    simp only [sum_mul, mul_assoc]
    exact sum_le_sum fun u _ => sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (hj u v) (H.nonneg u v)
  have htotal : (∑ u, ∑ v, H.w u v * |φ u - φ v|) * W ≤ (2 * h) * W := by
    rw [hright] at hleft
    nlinarith
  have hle : (∑ u, ∑ v, H.w u v * |φ u - φ v|) ≤ 2 * h := le_of_mul_le_mul_right htotal hWpos
  unfold Augmentation.variation
  linarith

/-- Adding an unknown edge raises `c_J(S)` by one exactly for the shores it crosses. -/
theorem crossCount_addEdge {H : WeightedGraph V} (hH : AllPairsAudit.Unweighted H)
    (e : EdgeIndex V) (he : H.w e.val.1 e.val.2 = 0) (S : Finset V) :
    crossCount (Witness.addEdge H e) S =
      crossCount H S + if Witness.Separates e.val.1 e.val.2 S then 1 else 0 := by
  have h1 := crossCount_eq_cut (Witness.addEdge_unit hH e he) S
  have h2 := crossCount_eq_cut hH S
  have h3 : (Witness.addEdge H e).cut S = H.cut S + (edgeGraph e 1 (by norm_num)).cut S := by
    rw [Witness.addEdge, cut_add]
  rw [cut_edgeGraph] at h3
  by_cases hsep : Witness.Separates e.val.1 e.val.2 S
  · rw [ite_eq_left hsep]
    have hsep' := hsep
    simp only [Witness.Separates] at hsep'
    rw [ite_eq_left hsep'] at h3
    have : (crossCount (Witness.addEdge H e) S : ℝ) = ((crossCount H S + 1 : ℕ) : ℝ) := by
      rw [h1, h3, ← h2]
      push_cast
      ring
    exact_mod_cast this
  · rw [ite_eq_right hsep]
    have hsep' := hsep
    simp only [Witness.Separates] at hsep'
    rw [ite_eq_right hsep'] at h3
    have : (crossCount (Witness.addEdge H e) S : ℝ) = ((crossCount H S + 0 : ℕ) : ℝ) := by
      rw [h1, h3, ← h2]
      push_cast
      ring
    exact_mod_cast this

/-- A shore crossing the new edge: its weight halves or drops to zero. -/
theorem shoreWeight_addEdge_sep {H : WeightedGraph V} (hH : AllPairsAudit.Unweighted H)
    (e : EdgeIndex V) (he : H.w e.val.1 e.val.2 = 0) (h : ℕ) {S : Finset V}
    (hS : Witness.Separates e.val.1 e.val.2 S) :
    2 * shoreWeight (Witness.addEdge H e) h S ≤ shoreWeight H h S := by
  have hc := crossCount_addEdge hH e he S
  rw [ite_eq_left hS] at hc
  unfold shoreWeight
  rw [hc]
  by_cases h1 : crossCount H S + 1 ≤ h
  · rw [ite_eq_left h1, ite_eq_left (by omega)]
    have hsplit : h - crossCount H S = (h - (crossCount H S + 1)) + 1 := by omega
    rw [hsplit, pow_succ]
    omega
  · rw [ite_eq_right h1]
    omega

/-- A shore not crossing the new edge keeps its weight. -/
theorem shoreWeight_addEdge_not_sep {H : WeightedGraph V} (hH : AllPairsAudit.Unweighted H)
    (e : EdgeIndex V) (he : H.w e.val.1 e.val.2 = 0) (h : ℕ) {S : Finset V}
    (hS : ¬ Witness.Separates e.val.1 e.val.2 S) :
    shoreWeight (Witness.addEdge H e) h S = shoreWeight H h S := by
  have hc := crossCount_addEdge hH e he S
  rw [ite_eq_right hS, Nat.add_zero] at hc
  unfold shoreWeight
  rw [hc]

/-- The total weight loses at least half of the weight of the separated shores. -/
theorem totalWeight_addEdge (F : Finset (Finset V)) {H : WeightedGraph V}
    (hH : AllPairsAudit.Unweighted H) (e : EdgeIndex V) (he : H.w e.val.1 e.val.2 = 0)
    (h : ℕ) :
    2 * totalWeight F (Witness.addEdge H e) h + separatedWeight F H h e.val.1 e.val.2 ≤
      2 * totalWeight F H h := by
  unfold totalWeight separatedWeight
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro S _
  by_cases hS : Witness.Separates e.val.1 e.val.2 S
  · rw [ite_eq_left hS]
    have := shoreWeight_addEdge_sep hH e he h hS
    omega
  · rw [ite_eq_right hS, shoreWeight_addEdge_not_sep hH e he h hS]
    omega

/-- **Contraction step** of Lemma 34: an unknown edge of potential difference at least `δ/2`
lowers the total weight by at least the fraction `δ/4`. -/
theorem totalWeight_contraction (F : Finset (Finset V)) {H : WeightedGraph V}
    (hH : AllPairsAudit.Unweighted H) (e : EdgeIndex V) (he : H.w e.val.1 e.val.2 = 0)
    (h : ℕ) {δ : ℚ}
    (hlen : δ / 2 ≤ |potential F H h e.val.1 - potential F H h e.val.2|) :
    (totalWeight F (Witness.addEdge H e) h : ℚ) ≤ (1 - δ / 4) * totalWeight F H h := by
  have h1 := totalWeight_addEdge F hH e he h
  have h1Q : 2 * (totalWeight F (Witness.addEdge H e) h : ℚ) +
      separatedWeight F H h e.val.1 e.val.2 ≤ 2 * totalWeight F H h := by exact_mod_cast h1
  have h2 := potential_separation F H h e.val.1 e.val.2
  have hW : (0 : ℚ) ≤ totalWeight F H h := Nat.cast_nonneg _
  have h3 : δ / 2 * totalWeight F H h ≤
      |potential F H h e.val.1 - potential F H h e.val.2| * totalWeight F H h :=
    mul_le_mul_of_nonneg_right hlen hW
  nlinarith

/-! ### The level and the initial weight -/

/-- The level `h = f − ⌊k/2⌋ − 1` of Lemma 34, fixed during a phase. -/
def level (f k : ℕ) : ℕ := f - k / 2 - 1

/-- A shore with `c_J(S) ≥ f − k` has weight at most `2^k`. -/
theorem shoreWeight_le_two_pow (H : WeightedGraph V) {f k : ℕ} (hkf : k ≤ f) {S : Finset V}
    (hlow : f - k ≤ crossCount H S) : shoreWeight H (level f k) S ≤ 2 ^ k := by
  unfold shoreWeight level
  split_ifs with hc
  · exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · exact Nat.zero_le _

/-- With `c_J(S) ≥ f − k` on the family, the total weight is at most `2^k` times the number of
shores with `c_J(S) ≤ h`. -/
theorem totalWeight_le (F : Finset (Finset V)) (H : WeightedGraph V) {f k : ℕ} (hkf : k ≤ f)
    (hlow : ∀ S ∈ F, f - k ≤ crossCount H S) :
    totalWeight F H (level f k) ≤
      (F.filter fun S => crossCount H S ≤ level f k).card * 2 ^ k := by
  unfold totalWeight
  rw [← sum_filter_add_sum_filter_not F (fun S => crossCount H S ≤ level f k)]
  have hz : ∑ S ∈ F.filter (fun S => ¬ crossCount H S ≤ level f k),
      shoreWeight H (level f k) S = 0 :=
    sum_eq_zero fun S hS => by
      unfold shoreWeight
      rw [ite_eq_right (mem_filter.mp hS).2]
  rw [hz, Nat.add_zero]
  calc ∑ S ∈ F.filter (fun S => crossCount H S ≤ level f k), shoreWeight H (level f k) S
      ≤ ∑ _S ∈ F.filter (fun S => crossCount H S ≤ level f k), 2 ^ k :=
        sum_le_sum fun S hS => shoreWeight_le_two_pow H hkf (hlow S (mem_filter.mp hS).1)
    _ = _ := by rw [sum_const, smul_eq_mul]

/-! ### The phase quantities -/

/-- The total weight of the candidate shores for the current learned graph `J = K + L`. -/
def weight (A : CoreData V) (s t : V) (f k : ℕ) (P : Phase.State V) : ℕ :=
  totalWeight (canonicalFamily A.C A.K s t) (P.graph A) (level f k)

/-- The potentials `φ` of Lemma 34 for the current learned graph. -/
def phasePotential (A : CoreData V) (s t : V) (f k : ℕ) (P : Phase.State V) (v : V) : ℚ :=
  potential (canonicalFamily A.C A.K s t) (P.graph A) (level f k) v

/-- The public bit bound `⌈64n/D⌉·L + k` on the initial total weight, `L = ⌈log₂ 2n⌉`
(`weight_le_two_pow`). -/
def phaseBits (n D k : ℕ) : ℕ := ⌈64 * (n : ℝ) / (D : ℝ)⌉₊ * logFactor n + k

/-- The public fuel of a phase: `⌈4/σ⌉ (phaseBits + 1)` steps, `σ = Phase.threshold V k`. -/
def fuel (V : Type) [Fintype V] (D k : ℕ) : ℕ :=
  Phase.contractionFuel (Phase.threshold V k) (phaseBits (Fintype.card V) D k)

/-- The public query budget of a phase: the fuel times the long-edge budget of a step. -/
def phaseBudget (V : Type) [Fintype V] (D k : ℕ) : ℕ := fuel V D k * Phase.stepBudget V k

/-! ### Validated counts for the unit-graph long-edge search -/

omit [Fintype V] [DecidableEq V] in
/-- On a unit graph every rectangle `w(X, Y)` is a natural number at most `|X||Y|`
(`Guard.unit_cross_nat`). -/
theorem unit_cross_nat {H : WeightedGraph V} (hH : AllPairsAudit.Unweighted H)
    (X Y : Finset V) : ∃ m : ℕ, H.cross X Y = m ∧ m ≤ X.card * Y.card :=
  Guard.unit_cross_nat hH X Y

omit [Fintype V] [DecidableEq V] in
/-- `G ∖ J` is a unit graph when `J ⊆ G` are unit graphs. -/
theorem subtract_unit {G K : WeightedGraph V} (hG : AllPairsAudit.Unweighted G)
    (hK : AllPairsAudit.Unweighted K) (hKG : K.IsSubgraph G) :
    AllPairsAudit.Unweighted (G.subtract K) := by
  intro u v
  change max 0 (G.w u v - K.w u v) = 0 ∨ max 0 (G.w u v - K.w u v) = 1
  have hle := hKG u v
  rcases hG u v with h | h <;> rcases hK u v with h' | h' <;> rw [h, h'] at * <;> norm_num at *

/-- The decoding of the three raw replies `a, b, c` of `G` to `X`, `Y`, `X ∪ Y`: each must pass
the raw-cut check (`Guard.rawOk`: an integer in `[0, |Z| |Zᶜ|]` for the queried set `Z`); then the
known cuts of `J` are subtracted and the rectangle of `G ∖ J` is accepted only as an integer in
`[0, |X||Y|]` (`StarContraction2022.validateCount`). `none` marks a malformed measurement. -/
def residualDecode (K : WeightedGraph V) (X Y : Finset V) (a b c : ℝ) : Option ℕ :=
  if Guard.rawOk X a && Guard.rawOk Y b && Guard.rawOk (X ∪ Y) c then
    (StarContraction2022.validateCount (X.card * Y.card)
      (((a - K.cut X) + (b - K.cut Y) - (c - K.cut (X ∪ Y))) / 2)).map Fin.val
  else none

/-- **A validated count** of `G ∖ J` between `X` and `Y`: three original cut queries, decoded by
`residualDecode` (raw replies checked, the known cuts of `J` subtracted, the rectangle validated);
`none` marks a malformed measurement. -/
def validRect (K : WeightedGraph V) (X Y : Finset V) : DTree (Finset V) ℝ (Option ℕ) 3 :=
  DTree.query X fun a => DTree.query Y fun b => DTree.query (X ∪ Y) fun c =>
    DTree.pure (residualDecode K X Y a b c)

/-- On every oracle, an accepted measurement passed all three raw-cut checks, and the residual
rectangle formed from the raw replies equals the returned count `m ≤ |X||Y|`. -/
theorem validRect_sound (K : WeightedGraph V) (X Y : Finset V) (o : Finset V → ℝ) {m : ℕ}
    (h : (validRect K X Y).eval o = some m) :
    Guard.rawOk X (o X) = true ∧ Guard.rawOk Y (o Y) = true ∧
      Guard.rawOk (X ∪ Y) (o (X ∪ Y)) = true ∧
      ((o X - K.cut X) + (o Y - K.cut Y) - (o (X ∪ Y) - K.cut (X ∪ Y))) / 2 = m ∧
      m ≤ X.card * Y.card := by
  simp only [validRect, DTree.eval_query, DTree.eval_pure] at h
  unfold residualDecode at h
  split_ifs at h with hok
  · simp only [Bool.and_eq_true] at hok
    cases hv : StarContraction2022.validateCount (X.card * Y.card)
        (((o X - K.cut X) + (o Y - K.cut Y) - (o (X ∪ Y) - K.cut (X ∪ Y))) / 2) with
    | none => rw [hv] at h; exact absurd h (by simp)
    | some c =>
        rw [hv] at h
        have hc : (c : ℕ) = m := Option.some.inj h
        obtain ⟨hceq, hcle⟩ := StarContraction2022.validateCount_spec hv
        exact ⟨hok.1.1, hok.1.2, hok.2, by rw [← hceq, hc], hc ▸ hcle⟩

/-- On an honest oracle with `J ⊆ G` unit graphs, the raw replies pass and the validated count
is the rectangle of `G ∖ J`. -/
theorem validRect_eval {G K : WeightedGraph V} (hG : AllPairsAudit.Unweighted G)
    (hK : AllPairsAudit.Unweighted K) (hKG : K.IsSubgraph G) {X Y : Finset V}
    (h : Disjoint X Y) :
    ∃ m : ℕ, (validRect K X Y).eval G.cut = some m ∧ (m : ℝ) = (G.subtract K).cross X Y := by
  obtain ⟨m, hm, hle⟩ := unit_cross_nat (subtract_unit hG hK hKG) X Y
  refine ⟨m, ?_, hm.symm⟩
  have hmass : ((G.cut X - K.cut X) + (G.cut Y - K.cut Y) - (G.cut (X ∪ Y) - K.cut (X ∪ Y))) / 2 =
      (G.subtract K).cross X Y := by
    rw [← G.cut_subtract K hKG X, ← G.cut_subtract K hKG Y, ← G.cut_subtract K hKG (X ∪ Y),
      (G.subtract K).cross_eq_three_cuts h]
  simp only [validRect, DTree.eval_query, DTree.eval_pure, residualDecode, Guard.rawOk_cut hG,
    Bool.and_self, ↓reduceIte]
  rw [hmass, hm, StarContraction2022.validateCount_of_nat _ _ hle]
  rfl

/-- The bisection of `searchPositive` on validated subset sums; `none` marks a malformed one. -/
def vSearchPositive (q : Finset V → DTree (Finset V) ℝ (Option ℕ) 3) :
    (k : ℕ) → Finset V → DTree (Finset V) ℝ (Option (Option V)) (3 * k)
  | 0, U => DTree.pure (some U.toList.head?)
  | k + 1, U =>
      ((q (Split.left (2 ^ k) U)).bind fun r =>
        match r with
        | none => DTree.pure none
        | some m =>
            if 0 < m then vSearchPositive q k (Split.left (2 ^ k) U)
            else vSearchPositive q k (U \ Split.left (2 ^ k) U)).cast (by ring)

omit [Fintype V] in
/-- On honest validated subset sums the bisection returns what `searchPositive` returns. -/
theorem vSearchPositive_eval (q : Finset V → DTree (Finset V) ℝ (Option ℕ) 3)
    (read : Finset V → ℝ) (w : V → ℝ)
    (hq : ∀ A, ∃ m : ℕ, (q A).eval read = some m ∧ (m : ℝ) = subsetSum w A) :
    ∀ (k : ℕ) (U : Finset V),
      (vSearchPositive q k U).eval read = some ((searchPositive k U).eval (subsetSum w))
  | 0, U => by
      simp only [vSearchPositive, DTree.eval_pure]
      rfl
  | k + 1, U => by
      obtain ⟨m, hm, hmw⟩ := hq (Split.left (2 ^ k) U)
      rw [vSearchPositive, DTree.eval_cast, DTree.eval_bind, hm]
      simp only [searchPositive, DTree.eval_query]
      by_cases hpos : 0 < m
      · have hR : 0 < subsetSum w (Split.left (2 ^ k) U) := by
          rw [← hmw]
          exact_mod_cast hpos
        rw [ite_eq_left hpos, ite_eq_left hR]
        exact vSearchPositive_eval q read w hq k _
      · have hR : ¬ 0 < subsetSum w (Split.left (2 ^ k) U) := by
          rw [← hmw]
          exact_mod_cast hpos
        rw [ite_eq_right hpos, ite_eq_right hR]
        exact vSearchPositive_eval q read w hq k _

/-- `findPositive` on validated subset sums; `none` marks a malformed one. -/
def vFindPositive (q : Finset V → DTree (Finset V) ℝ (Option ℕ) 3) (k : ℕ) (U : Finset V) :
    DTree (Finset V) ℝ (Option (Option V)) (3 * (k + 1)) :=
  ((q U).bind fun r =>
    match r with
    | none => DTree.pure none
    | some m => if 0 < m then vSearchPositive q k U else DTree.pure (some none)).cast (by ring)

omit [Fintype V] in
/-- On honest validated subset sums the search returns what `findPositive` returns. -/
theorem vFindPositive_eval (q : Finset V → DTree (Finset V) ℝ (Option ℕ) 3)
    (read : Finset V → ℝ) (w : V → ℝ)
    (hq : ∀ A, ∃ m : ℕ, (q A).eval read = some m ∧ (m : ℝ) = subsetSum w A)
    (k : ℕ) (U : Finset V) :
    (vFindPositive q k U).eval read = some ((findPositive k U).eval (subsetSum w)) := by
  obtain ⟨m, hm, hmw⟩ := hq U
  rw [vFindPositive, DTree.eval_cast, DTree.eval_bind, hm]
  simp only [findPositive, DTree.eval_query]
  by_cases hpos : 0 < m
  · have hR : 0 < subsetSum w U := by
      rw [← hmw]
      exact_mod_cast hpos
    rw [ite_eq_left hpos, ite_eq_left hR]
    exact vSearchPositive_eval q read w hq k U
  · have hR : ¬ 0 < subsetSum w U := by
      rw [← hmw]
      exact_mod_cast hpos
    rw [ite_eq_right hpos, ite_eq_right hR, DTree.eval_pure, DTree.eval_pure]

/-- The crossing-edge search of `findCross` (first endpoint, then neighbour) on validated counts
of `G ∖ J`; `none` marks a malformed measurement. -/
def vFindCross (K : WeightedGraph V) (k : ℕ) (S T : Finset V) :
    DTree (Finset V) ℝ (Option (Option (V × V))) (6 * (k + 1)) :=
  ((vFindPositive (fun A => validRect K (A ∩ S) T) k univ).bind fun r =>
    match r with
    | none => DTree.pure none
    | some none => DTree.pure (some none)
    | some (some u) =>
        (vFindPositive (fun A => validRect K {u} ((A ∩ T) \ {u})) k univ).map
          fun r' => r'.map fun ov => ov.map fun v => (u, v)).cast (by ring)

theorem vFindCross_eval {G K : WeightedGraph V} (hG : AllPairsAudit.Unweighted G)
    (hK : AllPairsAudit.Unweighted K) (hKG : K.IsSubgraph G) (k : ℕ) {S T : Finset V}
    (hST : Disjoint S T) :
    (vFindCross K k S T).eval G.cut = some ((findCross k S T).eval (G.subtract K).cut) := by
  set H := G.subtract K with hH
  have hq₁ : ∀ A, ∃ m : ℕ, (validRect K (A ∩ S) T).eval G.cut = some m ∧
      (m : ℝ) = subsetSum (crossMass H S T) A := by
    intro A
    obtain ⟨m, hm, hmw⟩ := validRect_eval hG hK hKG (hST.mono_left inter_subset_right)
      (X := A ∩ S) (Y := T)
    exact ⟨m, hm, hmw.trans (subsetSum_crossMass H S T A).symm⟩
  have hfirst := vFindPositive_eval _ G.cut _ hq₁ k univ
  have hfrom : (findFromCross k S T).eval H.cut =
      (findPositive k univ).eval (subsetSum (crossMass H S T)) := by
    rw [findFromCross, DTree.eval_substitute]
    exact congrArg _ (funext (crossMassQuery_eval H hST))
  rw [vFindCross, DTree.eval_cast, DTree.eval_bind, hfirst, findCross, DTree.eval_cast,
    DTree.eval_bind, hfrom]
  cases hou : (findPositive k univ).eval (subsetSum (crossMass H S T)) with
  | none => simp only [DTree.eval_pure]
  | some u =>
      have hq₂ : ∀ A, ∃ m : ℕ, (validRect K {u} ((A ∩ T) \ {u})).eval G.cut = some m ∧
          (m : ℝ) = subsetSum (restrictWeight (H.w u) T) A := by
        intro A
        have hdisj : Disjoint ({u} : Finset V) ((A ∩ T) \ {u}) := disjoint_sdiff
        obtain ⟨m, hm, hmw⟩ := validRect_eval hG hK hKG hdisj
        refine ⟨m, hm, hmw.trans ?_⟩
        have hn := neighborMassQuery_eval H u T A
        rw [neighborMassQuery, crossQuery_eval H hdisj] at hn
        exact hn
      have hsecond := vFindPositive_eval _ G.cut _ hq₂ k univ
      have hneigh : (findNeighbor k u T).eval H.cut =
          (findPositive k univ).eval (subsetSum (restrictWeight (H.w u) T)) := by
        rw [findNeighbor, DTree.eval_substitute]
        exact congrArg _ (funext (neighborMassQuery_eval H u T))
      simp only [DTree.eval_map, hsecond, hneigh, Option.map_some]

/-- The test scan of `LongEdge.scanTests` on validated counts of `G ∖ J`; `none` marks a
malformed measurement. -/
def vScan (K : WeightedGraph V) (k : ℕ) : (ts : List (Finset V × Finset V)) →
    DTree (Finset V) ℝ (Option (Option (V × V))) (3 * ts.length + 6 * (k + 1))
  | [] => DTree.pure (some none)
  | ST :: ts =>
      ((validRect K ST.1 ST.2).bind fun r =>
        match r with
        | none => DTree.pure none
        | some m =>
            if 0 < m then (vFindCross K k ST.1 ST.2).weaken (by omega)
            else vScan K k ts).cast (by simp only [List.length_cons]; ring)

theorem vScan_eval {G K : WeightedGraph V} (hG : AllPairsAudit.Unweighted G)
    (hK : AllPairsAudit.Unweighted K) (hKG : K.IsSubgraph G) (k : ℕ) :
    ∀ (ts : List (Finset V × Finset V)), (∀ ST ∈ ts, Disjoint ST.1 ST.2) →
      (vScan K k ts).eval G.cut = some ((LongEdge.scanTests k ts).eval (G.subtract K).cut)
  | [], _ => by simp [vScan, LongEdge.scanTests]
  | ST :: ts, hd => by
      have hST := hd ST (List.mem_cons_self ..)
      have htail : ∀ X ∈ ts, Disjoint X.1 X.2 := fun X hX => hd X (List.mem_cons_of_mem _ hX)
      obtain ⟨m, hm, hmw⟩ := validRect_eval hG hK hKG hST
      rw [vScan, DTree.eval_cast, DTree.eval_bind, hm, LongEdge.scanTests_eval_cons,
        crossQuery_eval _ hST]
      simp only
      by_cases hpos : 0 < m
      · have hR : 0 < (G.subtract K).cross ST.1 ST.2 := by
          rw [← hmw]
          exact_mod_cast hpos
        rw [ite_eq_left hpos, ite_eq_left hR, DTree.eval, DTree.run_weaken]
        exact vFindCross_eval hG hK hKG k hST
      · have hR : ¬ 0 < (G.subtract K).cross ST.1 ST.2 := by
          rw [← hmw]
          exact_mod_cast hpos
        rw [ite_eq_right hpos, ite_eq_right hR]
        exact vScan_eval hG hK hKG k ts htail

/-- **The validated long-edge search** (Lemma 33, `lem:long-edge`, on `G ∖ J` for unit graphs):
the tests and bisections of `LongEdge.deletionLongEdge`, with every measurement validated
(`validRect`: raw replies checked by `Guard.rawOk`, rectangle of `G ∖ J` a count in
`[0, |X||Y|]`); `none` marks a malformed measurement. It asks no extra query and has the same
public budget. -/
def validLongEdge (K : WeightedGraph V) (φ : V → ℚ) (δ : ℚ) :
    DTree (Finset V) ℝ (Option (Option (V × V))) (LongEdge.longEdgeBudget V δ) :=
  (vScan K (searchDepth V) (LongEdge.tests φ δ)).cast (by
    rw [LongEdge.tests_length]
    unfold LongEdge.longEdgeBudget searchDepth
    ring)

/-- On an honest oracle with `J ⊆ G` unit graphs, the validated search returns what
`LongEdge.deletionLongEdge` returns. -/
theorem validLongEdge_eval {G K : WeightedGraph V} (hG : AllPairsAudit.Unweighted G)
    (hK : AllPairsAudit.Unweighted K) (hKG : K.IsSubgraph G) (φ : V → ℚ) (δ : ℚ) :
    (validLongEdge K φ δ).eval G.cut = some ((LongEdge.deletionLongEdge K φ δ).eval G.cut) := by
  have he : (fun S => (deletionQuery K S).eval G.cut) = (G.subtract K).cut :=
    funext (deletionQuery_eval G K hKG)
  rw [validLongEdge, DTree.eval_cast, vScan_eval hG hK hKG _ _ (LongEdge.tests_disjoint φ δ),
    LongEdge.deletionLongEdge, DTree.eval_cast, DTree.eval_substitute, he, LongEdge.longEdge,
    DTree.eval_cast]

/-! ### The program -/

/-- The outcome of a step from the long-edge answer: no edge refutes the target, an edge passing
the public guard (`Phase.learn`: distinct core endpoints, pair not yet learned) is added, and
any other answer is malformed. -/
def resolve (A : CoreData V) (P : Phase.State V) : Option (V × V) → Phase.Result V
  | none => ⟨P, .refuted⟩
  | some (u, v) =>
      match Phase.learn A P u v with
      | none => ⟨P, .invalid⟩
      | some Q => ⟨Q, .pending⟩

/-- The outcome of a step from the validated long-edge answer: a malformed (fractional or
out-of-range) measurement is `invalid` and no edge is inserted; otherwise `resolve`. -/
def resolveValid (A : CoreData V) (P : Phase.State V) : Option (Option (V × V)) → Phase.Result V
  | none => ⟨P, .invalid⟩
  | some answer => resolve A P answer

/-- One step: `success` on zero total weight, otherwise the validated long-edge search on
`G ∖ J` (`validLongEdge`: the tests and bisections of `LongEdge.deletionLongEdge`, each cut of
`G ∖ J` one original query minus the explicit cut of `J`, every rectangle accepted only as an
integer count in `[0, |X||Y|]`) with threshold `σ` and the exact rational potentials. -/
def step (A : CoreData V) (s t : V) (f k : ℕ) (P : Phase.State V) :
    Search.Comp (Finset V) ℝ (Phase.Result V) :=
  if weight A s t f k P = 0 then .pure ⟨P, .success⟩
  else
    (ofDTree _ (validLongEdge (P.graph A) (phasePotential A s t f k P)
      (Phase.threshold V k))).map (resolveValid A P)

/-- At most `slots` steps; the run stops at the first outcome other than `pending`. -/
def run (A : CoreData V) (s t : V) (f k : ℕ) :
    ℕ → Phase.State V → Search.Comp (Finset V) ℝ (Phase.Result V)
  | 0, P => .pure ⟨P, if weight A s t f k P = 0 then .success else .pending⟩
  | slots + 1, P =>
      (step A s t f k P).bind fun r =>
        match r.outcome with
        | .pending => run A s t f k slots r.state
        | _ => .pure r

/-- **Lemma 34** (`lem:phase`): one phase with target `f`, deficit parameter `k`, degree
threshold `D`, from the learned state `P`, with the public fuel `fuel V D k`. -/
def phase (A : CoreData V) (s t : V) (D f k : ℕ) (P : Phase.State V) :
    Search.Comp (Finset V) ℝ (Phase.Result V) :=
  run A s t f k (fuel V D k) P

/-! ### Cost on every oracle -/

theorem step_cost_le (A : CoreData V) (s t : V) (f k : ℕ) (P : Phase.State V)
    (o : Finset V → ℝ) : (step A s t f k P).cost o ≤ Phase.stepBudget V k := by
  unfold step
  split_ifs
  · simp
  · rw [Search.Comp.cost_map, cost_ofDTree]
    exact DTree.cost_le _ _

theorem run_cost_le (A : CoreData V) (s t : V) (f k : ℕ) (slots : ℕ) (P : Phase.State V)
    (o : Finset V → ℝ) : (run A s t f k slots P).cost o ≤ slots * Phase.stepBudget V k := by
  induction slots generalizing P with
  | zero => simp [run]
  | succ slots ih =>
      have h1 := step_cost_le A s t f k P o
      rw [run, Search.Comp.cost_bind]
      generalize (step A s t f k P).eval o = r
      rw [Nat.succ_mul]
      cases ho : r.outcome with
      | pending =>
          have := ih r.state
          simp only
          omega
      | success => simp only [Search.Comp.cost_pure]; omega
      | refuted => simp only [Search.Comp.cost_pure]; omega
      | invalid => simp only [Search.Comp.cost_pure]; omega

/-- The phase never exceeds its public budget, on every oracle. -/
theorem phase_cost_le (A : CoreData V) (s t : V) (D f k : ℕ) (P : Phase.State V)
    (o : Finset V → ℝ) : (phase A s t D f k P).cost o ≤ phaseBudget V D k :=
  run_cost_le A s t f k (fuel V D k) P o

/-! ### Correctness on honest runs -/

/-- Every candidate has `c_J(S) ≥ f − k` when `λ_J ≥ f − k`. -/
theorem crossCount_lower {G : WeightedGraph V} {A : CoreData V} {P : Phase.State V}
    (hP : Phase.Invariant G A P) {s t : V} (hst : s ≠ t) {f k : ℕ} (hkf : k ≤ f)
    (hlower : Phase.Lower A P s t f k) {S : Finset V}
    (hS : S ∈ canonicalFamily A.C A.K s t) : f - k ≤ crossCount (P.graph A) S := by
  obtain ⟨ht, hs⟩ := canonicalFamily_terminal A.C A.K hst hS
  have hc := Phase.lower_cut hst hkf hlower ht hs
  rw [← crossCount_eq_cut hP.unit] at hc
  exact_mod_cast hc

/-- **Initial weight** of Lemma 34: at most `2^k (2n)^{⌈64n/D⌉}`, by `c_J(S) ≥ f − k` and the
count of candidates with `c_J(S) ≤ h` (`Counting.canonicalFamily_ambientPower_card_le`: light
candidates for every learned graph containing the seed graph `J₀`, the content of Lemma 31). -/
theorem weight_le {G : WeightedGraph V} {D : ℕ} {A : CoreData V} (hA : CoreSpec G D A)
    {P : Phase.State V} (hP : Phase.Invariant G A P) {s t : V} (hst : s ≠ t) {f k : ℕ}
    (hD : 2 ≤ D) (hkf : k ≤ f) (hfn : f ≤ Fintype.card V - 1)
    (hlower : Phase.Lower A P s t f k) :
    weight A s t f k P ≤
      2 ^ k * (2 * Fintype.card V) ^ ⌈64 * (Fintype.card V : ℝ) / (D : ℝ)⌉₊ := by
  have hle := totalWeight_le (canonicalFamily A.C A.K s t) (P.graph A) hkf
    (fun S hS => crossCount_lower hP hst hkf hlower hS)
  have hfilter : (canonicalFamily A.C A.K s t).filter
      (fun S => crossCount (P.graph A) S ≤ level f k) =
      (canonicalFamily A.C A.K s t).filter
        (fun S => (A.K.add P.L).cut S ≤ (level f k : ℝ)) := by
    apply filter_congr
    intro S _
    change crossCount (P.graph A) S ≤ level f k ↔ (P.graph A).cut S ≤ (level f k : ℝ)
    rw [← crossCount_eq_cut hP.unit]
    exact Nat.cast_le.symm
  have hcount := Counting.canonicalFamily_ambientPower_card_le A.C A.K A.J hst A.J_unit
    hA.J_supported hD (show level f k ≤ Fintype.card V by unfold level; omega)
    hA.min_degree P.L hP.supported hP.seed_le
  rw [hfilter] at hle
  calc weight A s t f k P ≤ _ := hle
    _ ≤ (2 * Fintype.card V) ^ ⌈64 * (Fintype.card V : ℝ) / (D : ℝ)⌉₊ * 2 ^ k :=
        Nat.mul_le_mul_right _ hcount
    _ = _ := Nat.mul_comm _ _

/-- The initial weight in bits: at most `2^{phaseBits}`, `phaseBits = ⌈64n/D⌉·L + k`. -/
theorem weight_le_two_pow {G : WeightedGraph V} {D : ℕ} {A : CoreData V} (hA : CoreSpec G D A)
    {P : Phase.State V} (hP : Phase.Invariant G A P) {s t : V} (hst : s ≠ t) {f k : ℕ}
    (hD : 2 ≤ D) (hkf : k ≤ f) (hfn : f ≤ Fintype.card V - 1)
    (hlower : Phase.Lower A P s t f k) :
    weight A s t f k P ≤ 2 ^ phaseBits (Fintype.card V) D k := by
  calc weight A s t f k P
      ≤ 2 ^ k * (2 * Fintype.card V) ^ ⌈64 * (Fintype.card V : ℝ) / (D : ℝ)⌉₊ :=
        weight_le hA hP hst hD hkf hfn hlower
    _ ≤ 2 ^ k * (2 ^ logFactor (Fintype.card V)) ^ ⌈64 * (Fintype.card V : ℝ) / (D : ℝ)⌉₊ :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
    _ = 2 ^ phaseBits (Fintype.card V) D k := by
        rw [← pow_mul, ← pow_add, phaseBits, Nat.add_comm k,
          Nat.mul_comm (logFactor (Fintype.card V))]

/-- A zero total certifies `λ_J ≥ h + 1 = f − ⌊k/2⌋`, through the canonical family. -/
theorem empty_success {G : WeightedGraph V} {A : CoreData V} {P : Phase.State V}
    (hP : Phase.Invariant G A P) {s t : V} (hst : s ≠ t) {f k : ℕ} (hk : 1 ≤ k) (hkf : k ≤ f)
    (he : weight A s t f k P = 0) :
    ((f - k / 2 : ℕ) : ℝ) ≤ Augmentation.terminalValue (P.graph A) s t := by
  have hall := (totalWeight_eq_zero_iff _ _ _).mp he
  have hshore := Augmentation.terminalShore_spec (P.graph A) hst
  have htT : t ∈ (Augmentation.terminalShore (P.graph A) s t)ᶜ := mem_compl.mpr hshore.2.1
  have hsT : s ∉ (Augmentation.terminalShore (P.graph A) s t)ᶜ := by simpa using hshore.1
  have hx := admissibleTrace_of_shore A.C htT hsT
  have hlt := hall _ (canonicalExtension_mem_family A.C A.K hx)
  have hle := canonicalExtension_cut_le A.C A.K P.L hst hP.supported htT hsT
  have hc : ((level f k + 1 : ℕ) : ℝ) ≤ (P.graph A).cut
      (canonicalExtension A.C A.K s t ((Augmentation.terminalShore (P.graph A) s t)ᶜ ∩ A.C)) := by
    rw [← crossCount_eq_cut hP.unit]
    exact_mod_cast hlt
  have heq : level f k + 1 = f - k / 2 := by unfold level; omega
  rw [heq] at hc
  calc ((f - k / 2 : ℕ) : ℝ) ≤ _ := hc
    _ ≤ (P.graph A).cut (Augmentation.terminalShore (P.graph A) s t)ᶜ := hle
    _ = Augmentation.terminalValue (P.graph A) s t := by
        rw [cut_compl]
        rfl

/-- A positive total gives a candidate of value at most `h`, so `λ_J ≤ h`. -/
theorem weight_pos_le {G : WeightedGraph V} {A : CoreData V} {P : Phase.State V}
    (hP : Phase.Invariant G A P) {s t : V} (hst : s ≠ t) {f k : ℕ}
    (hpos : 0 < weight A s t f k P) :
    Augmentation.terminalValue (P.graph A) s t ≤ level f k := by
  obtain ⟨S, hS, hc⟩ := (totalWeight_pos_iff _ _ _).mp hpos
  obtain ⟨ht, hs⟩ := canonicalFamily_terminal A.C A.K hst hS
  have h := Augmentation.terminalValue_le_cut (P.graph A) hst (mem_compl.mpr hs)
    (show t ∉ Sᶜ by simpa using ht)
  rw [cut_compl, ← crossCount_eq_cut hP.unit] at h
  exact h.trans (by exact_mod_cast hc)

/-- **The advancing edge** of Lemma 34. If the total weight is positive and `f ≤ λ_G`, some
unknown edge of `G` has potential difference at least `σ = (⌊k/2⌋+1)/(2n⌈√k⌉)`: Lemma 32's
added edges and `J` support `f` units of flow, of total potential variation at least `f`
(`FlowSpec.variation_lower`), while `J` carries at most `h` (`variation_le`), so the at most
`√2 n√k` added edges carry at least `f − h = ⌊k/2⌋ + 1`. -/
theorem exists_long_unknown_edge {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G)
    {A : CoreData V} {P : Phase.State V} (hP : Phase.Invariant G A P) {s t : V} (hst : s ≠ t)
    {f k : ℕ} (hk : 1 ≤ k) (hkf : k ≤ f) (hlower : Phase.Lower A P s t f k)
    (hfeas : (f : ℝ) ≤ Augmentation.terminalValue G s t) (hpos : 0 < weight A s t f k P) :
    ∃ u v, G.w u v = 1 ∧ (P.graph A).w u v = 0 ∧
      Phase.threshold V k ≤ |phasePotential A s t f k P u - phasePotential A s t f k P v| := by
  let F := canonicalFamily A.C A.K s t
  let φ : V → ℝ := fun v => (phasePotential A s t f k P v : ℝ)
  have hmin := weight_pos_le hP hst hpos
  have hhf : level f k < f := by unfold level; omega
  have hupper : Augmentation.terminalValue (P.graph A) s t < f :=
    hmin.trans_lt (by exact_mod_cast hhf)
  obtain ⟨Q, hQunit, hQG, hQunknown, _, hQmass, Fl, hFl⟩ :=
    Augmentation.exists_sparse_augmentation hP.unit hG hP.subgraph hst hlower hupper hfeas
  have hφs : φ s = 0 := by
    have h0 := potential_eq_zero F (P.graph A) (level f k)
      (fun S hS => (canonicalFamily_terminal A.C A.K hst hS).2)
    simp only [φ, phasePotential]
    rw [h0, Rat.cast_zero]
  have hφt : φ t = 1 := by
    have h1 := potential_eq_one F (P.graph A) (level f k)
      (fun S hS => (canonicalFamily_terminal A.C A.K hst hS).1) hpos
    simp only [φ, phasePotential]
    rw [h1, Rat.cast_one]
  have hknown : Augmentation.variation (P.graph A) φ ≤ level f k :=
    variation_le F hP.unit (level f k) hpos
  have htotal : (f : ℝ) ≤ Augmentation.variation ((P.graph A).add Q) φ :=
    hFl.variation_lower φ hφs hφt
  rw [Augmentation.variation_add] at htotal
  have hfb : level f k + (k / 2 + 1) = f := by unfold level; omega
  have hfbR : (level f k : ℝ) + ((k / 2 + 1 : ℕ) : ℝ) = f := by exact_mod_cast hfb
  have hnew : ((k / 2 + 1 : ℕ) : ℝ) ≤ Augmentation.variation Q φ := by linarith
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
  have hroot := Augmentation.ceil_sqrt_pos hk
  let M : ℝ := 2 * (Fintype.card V : ℝ) * (⌈Real.sqrt (k : ℝ)⌉₊ : ℝ)
  have hM : 0 < M := by positivity
  have hMbound : Q.edgeMass ≤ M := by
    have htwo : Real.sqrt 2 ≤ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    calc Q.edgeMass ≤ Real.sqrt 2 * Fintype.card V * Real.sqrt k := hQmass
      _ ≤ 2 * Fintype.card V * Real.sqrt k :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right htwo (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
      _ ≤ M := mul_le_mul_of_nonneg_left (Nat.le_ceil (Real.sqrt (k : ℝ))) (by positivity)
  obtain ⟨u, v, huv, hlong⟩ := Augmentation.long_edge_of_variation Q φ
    (by positivity : (0 : ℝ) < ((k / 2 + 1 : ℕ) : ℝ)) hM hnew hMbound
  have hQone : Q.w u v = 1 := by
    rcases hQunit u v with hz | ho
    · rw [hz] at huv
      exact absurd huv (lt_irrefl 0)
    · exact ho
  have hGone : G.w u v = 1 := by
    have hle := hQG u v
    rw [hQone] at hle
    rcases hG u v with hz | ho
    · rw [hz] at hle
      linarith
    · exact ho
  refine ⟨u, v, hGone, hQunknown u v huv, ?_⟩
  have hlongR : (Phase.threshold V k : ℝ) ≤ |φ u - φ v| := by
    change (Augmentation.phaseDelta (Fintype.card V) k : ℝ) ≤ _
    rw [Augmentation.phaseDelta_cast]
    exact hlong
  apply (Rat.cast_le (K := ℝ)).mp
  simpa only [φ, Rat.cast_abs, Rat.cast_sub] using hlongR

/-- **Refutation.** With positive weight, if the long-edge search returns nothing then
`λ_G < f` (no feasibility promise is used). -/
theorem search_refutes {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G)
    {A : CoreData V} {P : Phase.State V} (hP : Phase.Invariant G A P) {s t : V} (hst : s ≠ t)
    {f k : ℕ} (hk : 1 ≤ k) (hkf : k ≤ f) (hlower : Phase.Lower A P s t f k)
    (hpos : 0 < weight A s t f k P)
    (he : (LongEdge.deletionLongEdge (P.graph A) (phasePotential A s t f k P)
      (Phase.threshold V k)).eval G.cut = none) :
    Augmentation.terminalValue G s t < f := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
  have hδ : 0 < Phase.threshold V k := Augmentation.phaseDelta_pos hn hk
  have hφ (v : V) : 0 ≤ phasePotential A s t f k P v ∧ phasePotential A s t f k P v ≤ 1 :=
    ⟨potential_nonneg _ _ _ _, potential_le_one _ _ _ _⟩
  have hsearch := LongEdge.deletionLongEdge_correct G (P.graph A) hP.subgraph
    (phasePotential A s t f k P) hδ hφ
  rw [he] at hsearch
  by_contra hnot
  obtain ⟨u, v, hactual, hzero, hlong⟩ :=
    exists_long_unknown_edge hG hP hst hk hkf hlower (not_lt.mp hnot) hpos
  have hposw : 0 < (G.subtract (P.graph A)).w u v := by
    change 0 < max 0 (G.w u v - (P.graph A).w u v)
    rw [hactual, hzero]
    norm_num
  exact (not_lt_of_ge hlong) (hsearch u v hposw)

/-- Adding the returned edge lowers the total weight by the fraction `σ/4`. -/
theorem learn_contracts {A : CoreData V} {P Q : Phase.State V} {s t : V} {f k : ℕ}
    (hunit : AllPairsAudit.Unweighted (P.graph A)) {u v : V}
    (hlearn : Phase.learn A P u v = some Q) {δ : ℚ}
    (hlen : δ / 2 ≤ |phasePotential A s t f k P u - phasePotential A s t f k P v|) :
    (weight A s t f k Q : ℚ) ≤ (1 - δ / 4) * weight A s t f k P := by
  obtain ⟨e, he, hg, hQ⟩ := Phase.learn_success hlearn
  have hz : (P.graph A).w e.val.1 e.val.2 = 0 := by simpa only [he] using hg.2.2.2
  have hl : δ / 2 ≤
      |phasePotential A s t f k P e.val.1 - phasePotential A s t f k P e.val.2| := by
    simpa only [he] using hlen
  have hc := totalWeight_contraction (canonicalFamily A.C A.K s t) hunit e hz (level f k) hl
  rw [hQ]
  change (totalWeight (canonicalFamily A.C A.K s t) ((P.insert e).graph A) (level f k) : ℚ) ≤ _
  rw [Phase.State.graph_insert]
  exact hc

/-- The one-step alternatives on an honest oracle. -/
structure StepSpec (G : WeightedGraph V) (A : CoreData V) (s t : V) (f k : ℕ)
    (P : Phase.State V) (r : Phase.Result V) : Prop where
  invariant : Phase.Invariant G A r.state
  grows : (P.graph A).IsSubgraph (r.state.graph A)
  result : match r.outcome with
    | .success => ((f - k / 2 : ℕ) : ℝ) ≤ Augmentation.terminalValue (r.state.graph A) s t
    | .refuted => Augmentation.terminalValue G s t < f
    | .pending => (weight A s t f k r.state : ℚ) ≤
        (1 - Phase.threshold V k / 4) * weight A s t f k P
    | .invalid => False

theorem step_correct {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G)
    {D : ℕ} {A : CoreData V} (hA : CoreSpec G D A)
    {P : Phase.State V} (hP : Phase.Invariant G A P) {s t : V} (hst : s ≠ t)
    {f k : ℕ} (hk : 1 ≤ k) (hkf : k ≤ f) (hlower : Phase.Lower A P s t f k) :
    StepSpec G A s t f k P ((step A s t f k P).eval G.cut) := by
  by_cases hw : weight A s t f k P = 0
  · rw [step, ite_eq_left hw, Search.Comp.eval_pure]
    exact ⟨hP, fun _ _ => le_rfl, empty_success hP hst hk hkf hw⟩
  · have hpos : 0 < weight A s t f k P := Nat.pos_of_ne_zero hw
    have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
    have hδ : 0 < Phase.threshold V k := Augmentation.phaseDelta_pos hn hk
    have hφ (v : V) : 0 ≤ phasePotential A s t f k P v ∧ phasePotential A s t f k P v ≤ 1 :=
      ⟨potential_nonneg _ _ _ _, potential_le_one _ _ _ _⟩
    rw [step, ite_eq_right hw, Search.Comp.eval_map, eval_ofDTree,
      validLongEdge_eval hG hP.unit hP.subgraph, resolveValid]
    cases he : (LongEdge.deletionLongEdge (P.graph A) (phasePotential A s t f k P)
        (Phase.threshold V k)).eval G.cut with
    | none =>
        exact ⟨hP, fun _ _ => le_rfl, search_refutes hG hP hst hk hkf hlower hpos he⟩
    | some pair =>
        rcases pair with ⟨u, v⟩
        obtain ⟨hz, hactual, hlen⟩ := LongEdge.deletionLongEdge_found_unit G (P.graph A)
          hG hP.unit hP.subgraph (phasePotential A s t f k P) hδ hφ he
        obtain ⟨Q, hQ, hi, hm⟩ := Phase.learn_actual hA hP hactual hz
        simp only [resolve, hQ]
        exact ⟨hi, hm, learn_contracts hP.unit hQ hlen⟩

/-- A `pending` result is possible only after every allotted step succeeded; it records the
cumulative contraction of the total weight. -/
structure RunSpec (G : WeightedGraph V) (A : CoreData V) (s t : V) (f k slots : ℕ)
    (P : Phase.State V) (r : Phase.Result V) : Prop where
  invariant : Phase.Invariant G A r.state
  grows : (P.graph A).IsSubgraph (r.state.graph A)
  result : match r.outcome with
    | .success => ((f - k / 2 : ℕ) : ℝ) ≤ Augmentation.terminalValue (r.state.graph A) s t
    | .refuted => Augmentation.terminalValue G s t < f
    | .pending => 0 < weight A s t f k r.state ∧
        (weight A s t f k r.state : ℚ) ≤
          (1 - Phase.threshold V k / 4) ^ slots * weight A s t f k P
    | .invalid => False

theorem run_correct {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G)
    {D : ℕ} {A : CoreData V} (hA : CoreSpec G D A)
    {P : Phase.State V} (hP : Phase.Invariant G A P) {s t : V} (hst : s ≠ t)
    {f k : ℕ} (hk : 1 ≤ k) (hkf : k ≤ f) (hfn : f ≤ Fintype.card V - 1)
    (hlower : Phase.Lower A P s t f k) (slots : ℕ) :
    RunSpec G A s t f k slots P ((run A s t f k slots P).eval G.cut) := by
  induction slots generalizing P with
  | zero =>
      by_cases hw : weight A s t f k P = 0
      · simp only [run, Search.Comp.eval_pure, ite_eq_left hw]
        exact ⟨hP, fun _ _ => le_rfl, empty_success hP hst hk hkf hw⟩
      · simp only [run, Search.Comp.eval_pure, ite_eq_right hw]
        refine ⟨hP, fun _ _ => le_rfl, Nat.pos_of_ne_zero hw, ?_⟩
        simp only [pow_zero, one_mul, le_refl]
  | succ slots ih =>
      have hs : StepSpec G A s t f k P ((step A s t f k P).eval G.cut) :=
        step_correct hG hA hP hst hk hkf hlower
      have hl : Phase.Lower A ((step A s t f k P).eval G.cut).state s t f k :=
        Phase.lower_mono hst hlower hs.grows
      rw [run, Search.Comp.eval_bind]
      generalize (step A s t f k P).eval G.cut = r at hs hl ⊢
      cases ho : r.outcome with
      | success =>
          rw [Search.Comp.eval_pure]
          exact ⟨hs.invariant, hs.grows, by simpa only [ho] using hs.result⟩
      | refuted =>
          rw [Search.Comp.eval_pure]
          exact ⟨hs.invariant, hs.grows, by simpa only [ho] using hs.result⟩
      | invalid =>
          exact False.elim (by simpa only [ho] using hs.result)
      | pending =>
          have hi := ih hs.invariant hl
          refine ⟨hi.invariant, fun u v => (hs.grows u v).trans (hi.grows u v), ?_⟩
          cases hf : ((run A s t f k slots r.state).eval G.cut).outcome with
          | success => simpa only [hf] using hi.result
          | refuted => simpa only [hf] using hi.result
          | invalid => simpa only [hf] using hi.result
          | pending =>
              have hi' : 0 < weight A s t f k ((run A s t f k slots r.state).eval G.cut).state ∧
                  (weight A s t f k ((run A s t f k slots r.state).eval G.cut).state : ℚ) ≤
                    (1 - Phase.threshold V k / 4) ^ slots * weight A s t f k r.state := by
                simpa only [hf] using hi.result
              have hs' : (weight A s t f k r.state : ℚ) ≤
                  (1 - Phase.threshold V k / 4) * weight A s t f k P := by
                simpa only [ho] using hs.result
              have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
              have hd : Phase.threshold V k ≤ 1 / 2 :=
                Augmentation.phaseDelta_le_half hn hk (by omega)
              have hbase : 0 ≤ 1 - Phase.threshold V k / 4 := by linarith
              refine ⟨hi'.1, hi'.2.trans ?_⟩
              calc (1 - Phase.threshold V k / 4) ^ slots * (weight A s t f k r.state : ℚ)
                  ≤ (1 - Phase.threshold V k / 4) ^ slots *
                      ((1 - Phase.threshold V k / 4) * weight A s t f k P) :=
                    mul_le_mul_of_nonneg_left hs' (pow_nonneg hbase _)
                _ = _ := by rw [pow_succ]; ring

/-- **Lemma 34** (`lem:phase`), honest run, without a feasibility promise. Suppose `J ⊇ J₀`
(`Phase.Invariant`), `1 ≤ k ≤ f ≤ n − 1` and `λ_J ≥ f − k` (`Phase.Lower`; the paper's
`k = f − λ_J` is a special case). The returned learned graph `J' ⊇ J` is a subgraph of `G`
with `λ_{J'} ≥ f − ⌊k/2⌋` (`success`), or the run proves `λ_G < f` (`refuted`). It never
ends with fuel exhausted or a malformed answer. -/
theorem phase_correct {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G)
    {D : ℕ} {A : CoreData V} (hA : CoreSpec G D A) (hD : 2 ≤ D)
    {P : Phase.State V} (hP : Phase.Invariant G A P) {s t : V} (hst : s ≠ t)
    {f k : ℕ} (hk : 1 ≤ k) (hkf : k ≤ f) (hfn : f ≤ Fintype.card V - 1)
    (hlower : Phase.Lower A P s t f k) :
    Phase.ProgramSpec G A s t f k P ((phase A s t D f k P).eval G.cut) := by
  have hr := run_correct hG hA hP hst hk hkf hfn hlower (fuel V D k)
  change RunSpec G A s t f k (fuel V D k) P ((phase A s t D f k P).eval G.cut) at hr
  refine ⟨hr.invariant, hr.grows, ?_⟩
  cases ho : ((phase A s t D f k P).eval G.cut).outcome with
  | success => simpa only [ho] using hr.result
  | refuted => simpa only [ho] using hr.result
  | invalid => simpa only [ho] using hr.result
  | pending =>
      have hp : 0 < weight A s t f k ((phase A s t D f k P).eval G.cut).state ∧
          (weight A s t f k ((phase A s t D f k P).eval G.cut).state : ℚ) ≤
            (1 - Phase.threshold V k / 4) ^ fuel V D k * weight A s t f k P := by
        simpa only [ho] using hr.result
      have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
      have hd : 0 < Phase.threshold V k := Augmentation.phaseDelta_pos hn hk
      have hd4 : Phase.threshold V k ≤ 4 :=
        (Augmentation.phaseDelta_le_half hn hk (by omega)).trans (by norm_num)
      have hcount := weight_le_two_pow hA hP hst hD hkf hfn hlower
      have hlt := Phase.contractionFuel_lt_one hd hd4 (phaseBits (Fintype.card V) D k)
        (weight A s t f k P) hcount
      have h1 : (1 : ℚ) ≤ weight A s t f k ((phase A s t D f k P).eval G.cut).state := by
        exact_mod_cast hp.1
      change (1 - Phase.threshold V k / 4) ^ fuel V D k * (weight A s t f k P : ℚ) < 1 at hlt
      linarith [hp.2]

/-- **Lemma 34** (`lem:phase`) in the paper's form. Suppose `f ≤ λ_G`, `J ⊇ J₀` explicit
(`Phase.Invariant`) and `k = f − λ_J ≥ 1`. Then the honest run succeeds, and its explicit
learned graph `J' ⊇ J` (a subgraph of `G`) has `λ_{J'} ≥ f − ⌊k/2⌋`. Its cost is at most
`phaseBudget V D k` on every oracle (`phase_cost_le`), and
`phaseBudget V D k ≤ 2^19 (n/√k)((n/D)L + k)L` (`phaseBudget_le`, `lemma34_cost`). -/
theorem lemma34 {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G)
    {D : ℕ} {A : CoreData V} (hA : CoreSpec G D A) (hD : 2 ≤ D)
    {P : Phase.State V} (hP : Phase.Invariant G A P) {s t : V} (hst : s ≠ t)
    {f k : ℕ} (hk : 1 ≤ k) (hfeas : (f : ℝ) ≤ Augmentation.terminalValue G s t)
    (hdef : Augmentation.terminalValue (P.graph A) s t = (f : ℝ) - k) :
    ((phase A s t D f k P).eval G.cut).outcome = .success ∧
      Phase.Invariant G A ((phase A s t D f k P).eval G.cut).state ∧
      (P.graph A).IsSubgraph (((phase A s t D f k P).eval G.cut).state.graph A) ∧
      ((f - k / 2 : ℕ) : ℝ) ≤
        Augmentation.terminalValue (((phase A s t D f k P).eval G.cut).state.graph A) s t := by
  have hkf : k ≤ f := by
    have h0 := Augmentation.terminalValue_nonneg (P.graph A) s t
    rw [hdef] at h0
    exact_mod_cast (by linarith : (k : ℝ) ≤ f)
  have hfn : f ≤ Fintype.card V - 1 := by
    have hlt : (f : ℝ) < Fintype.card V := hfeas.trans_lt (terminalValue_lt_card hG hst)
    have hlt' : f < Fintype.card V := by exact_mod_cast hlt
    omega
  have hlower : Phase.Lower A P s t f k := by
    unfold Phase.Lower
    rw [hdef]
  have hspec := phase_correct hG hA hD hP hst hk hkf hfn hlower
  cases ho : ((phase A s t D f k P).eval G.cut).outcome with
  | success => exact ⟨rfl, hspec.invariant, hspec.grows, by simpa only [ho] using hspec.result⟩
  | refuted =>
      have h : Augmentation.terminalValue G s t < f := by simpa only [ho] using hspec.result
      exact absurd hfeas (not_le.mpr h)
  | pending => exact False.elim (by simpa only [ho] using hspec.result)
  | invalid => exact False.elim (by simpa only [ho] using hspec.result)

/-- The paper's `σ = (⌊k/2⌋+1)/(2n⌈√k⌉)` (`Phase.threshold`, `Augmentation.phaseDelta`)
satisfies `√k/(8n) ≤ σ` and, for `k ≤ n − 1`, `σ < 1` (indeed `σ ≤ 1/2`). -/
theorem threshold_bounds (V : Type) [Fintype V] {k : ℕ} (hn : 1 ≤ Fintype.card V) (hk : 1 ≤ k)
    (hkn : k ≤ Fintype.card V - 1) :
    Real.sqrt (k : ℝ) / (8 * (Fintype.card V : ℝ)) ≤ (Phase.threshold V k : ℝ) ∧
      Phase.threshold V k < 1 :=
  ⟨Augmentation.phaseDelta_ge_sqrt hn hk,
    (Augmentation.phaseDelta_le_half hn hk (by omega)).trans_lt (by norm_num)⟩

/-! ### The budget of a phase -/

/-- `phaseBits + 1 ≤ 66 ((n/D)L + k)` for `1 ≤ D ≤ n`: the `O((n/D)L + k)` bits of Lemma 34. -/
theorem phaseBits_add_one_le {n D k : ℕ} (hn : 2 ≤ n) (hD : 1 ≤ D) (hDn : D ≤ n) :
    (phaseBits n D k : ℝ) + 1 ≤ 66 * ((n : ℝ) / D * logFactor n + k) := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hDnR : (D : ℝ) ≤ n := by exact_mod_cast hDn
  have hratio : (1 : ℝ) ≤ (n : ℝ) / D := (le_div_iff₀ hDR).mpr (by simpa using hDnR)
  have hell : (1 : ℝ) ≤ logFactor n := by
    exact_mod_cast (show 1 ≤ logFactor n by have := logFactor_two_le hn; omega)
  have hc := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 64 * (n : ℝ) / D by positivity)).le
  have hceil : (⌈64 * (n : ℝ) / D⌉₊ : ℝ) ≤ 65 * ((n : ℝ) / D) := by
    have he : 64 * (n : ℝ) / D = 64 * ((n : ℝ) / D) := by ring
    linarith
  have hprod : (1 : ℝ) ≤ (n : ℝ) / D * logFactor n := by nlinarith
  have h1 : (⌈64 * (n : ℝ) / D⌉₊ : ℝ) * logFactor n ≤ 65 * ((n : ℝ) / D) * logFactor n :=
    mul_le_mul_of_nonneg_right hceil (by positivity)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold phaseBits
  push_cast
  nlinarith

/-- The public fuel is `O((n/√k)((n/D)L + k))`: `⌈4/σ⌉ + 1 ≤ 33 n/√k` since `σ ≥ √k/(8n)`. -/
theorem fuel_le (V : Type) [Fintype V] {D k : ℕ} (hn : 2 ≤ Fintype.card V) (hD : 1 ≤ D)
    (hDn : D ≤ Fintype.card V) (hk : 1 ≤ k) (hkn : k ≤ Fintype.card V) :
    (fuel V D k : ℝ) ≤ (33 * (Fintype.card V : ℝ) / Real.sqrt k) *
      (66 * ((Fintype.card V : ℝ) / D * logFactor (Fintype.card V) + k)) := by
  have hn1 : 1 ≤ Fintype.card V := by omega
  have hs : (0 : ℝ) < Real.sqrt (k : ℝ) := lt_of_lt_of_le (by norm_num) (sqrt_nat_one_le hk)
  have hsn : Real.sqrt (k : ℝ) ≤ Fintype.card V := sqrt_nat_le hn1 hkn
  have hratio : (1 : ℝ) ≤ Fintype.card V / Real.sqrt (k : ℝ) :=
    (le_div_iff₀ hs).mpr (by simpa using hsn)
  have hd := Augmentation.phaseDelta_pos hn1 hk
  have hf : (fuel V D k : ℝ) ≤ (4 / (Augmentation.phaseDelta (Fintype.card V) k : ℝ) + 1) *
      ((phaseBits (Fintype.card V) D k : ℝ) + 1) := by
    exact_mod_cast Phase.contractionFuel_le hd (phaseBits (Fintype.card V) D k)
  have hi : 4 / (Augmentation.phaseDelta (Fintype.card V) k : ℝ) + 1 ≤
      33 * (Fintype.card V : ℝ) / Real.sqrt (k : ℝ) := by
    have h := Augmentation.phaseDelta_four_div_le hn1 hk
    simp only [div_eq_mul_inv] at h hratio ⊢
    nlinarith
  have hb := phaseBits_add_one_le (k := k) hn hD hDn
  exact hf.trans (mul_le_mul hi hb (by positivity) (by positivity))

/-- **The cost of Lemma 34**: `phaseBudget V D k ≤ 2^19 (n/√k)((n/D)L + k)L`, `L = ⌈log₂ 2n⌉`,
for `2 ≤ n`, `1 ≤ D ≤ n` and `1 ≤ k ≤ n` (the long-edge step costs at most `228 L` queries,
`phaseStepBudget_le`). -/
theorem phaseBudget_le (V : Type) [Fintype V] {D k : ℕ} (hn : 2 ≤ Fintype.card V)
    (hD : 1 ≤ D) (hDn : D ≤ Fintype.card V) (hk : 1 ≤ k) (hkn : k ≤ Fintype.card V) :
    (phaseBudget V D k : ℝ) ≤ 2 ^ 19 * ((Fintype.card V : ℝ) / Real.sqrt k) *
      ((Fintype.card V : ℝ) / D * logFactor (Fintype.card V) + k) *
      logFactor (Fintype.card V) := by
  have hf := fuel_le V hn hD hDn hk hkn
  have hstep : (Phase.stepBudget V k : ℝ) ≤ 228 * logFactor (Fintype.card V) := by
    exact_mod_cast phaseStepBudget_le V hn hk
  have hx : 0 ≤ ((Fintype.card V : ℝ) / Real.sqrt k) *
      ((Fintype.card V : ℝ) / D * logFactor (Fintype.card V) + k) *
      logFactor (Fintype.card V) := by positivity
  rw [phaseBudget, Nat.cast_mul]
  calc (fuel V D k : ℝ) * Phase.stepBudget V k
      ≤ ((33 * (Fintype.card V : ℝ) / Real.sqrt k) *
          (66 * ((Fintype.card V : ℝ) / D * logFactor (Fintype.card V) + k))) *
        (228 * logFactor (Fintype.card V)) :=
        mul_le_mul hf hstep (by positivity) (by positivity)
    _ = 496584 * (((Fintype.card V : ℝ) / Real.sqrt k) *
          ((Fintype.card V : ℝ) / D * logFactor (Fintype.card V) + k) *
          logFactor (Fintype.card V)) := by ring
    _ ≤ 2 ^ 19 * (((Fintype.card V : ℝ) / Real.sqrt k) *
          ((Fintype.card V : ℝ) / D * logFactor (Fintype.card V) + k) *
          logFactor (Fintype.card V)) := mul_le_mul_of_nonneg_right (by norm_num) hx
    _ = _ := by ring

/-- The same bound split as `2^19 (n²L²/D · (1/√k) + nL · √k)`, the form summed over phases. -/
theorem phaseBudget_le_split (V : Type) [Fintype V] {D k : ℕ} (hn : 2 ≤ Fintype.card V)
    (hD : 1 ≤ D) (hDn : D ≤ Fintype.card V) (hk : 1 ≤ k) (hkn : k ≤ Fintype.card V) :
    (phaseBudget V D k : ℝ) ≤ 2 ^ 19 *
      ((Fintype.card V : ℝ) ^ 2 * (logFactor (Fintype.card V) : ℝ) ^ 2 / D *
          (1 / Real.sqrt k) +
        (Fintype.card V : ℝ) * logFactor (Fintype.card V) * Real.sqrt k) := by
  have h := phaseBudget_le V hn hD hDn hk hkn
  have hs : (0 : ℝ) < Real.sqrt (k : ℝ) := lt_of_lt_of_le (by norm_num) (sqrt_nat_one_le hk)
  have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = k :=
    Real.mul_self_sqrt (Nat.cast_nonneg k)
  have hkdiv : (k : ℝ) / Real.sqrt (k : ℝ) = Real.sqrt (k : ℝ) := by
    rw [div_eq_iff hs.ne', hsq]
  calc (phaseBudget V D k : ℝ) ≤ _ := h
    _ = 2 ^ 19 *
        ((Fintype.card V : ℝ) ^ 2 * (logFactor (Fintype.card V) : ℝ) ^ 2 / D *
            (1 / Real.sqrt k) +
          (Fintype.card V : ℝ) * logFactor (Fintype.card V) * ((k : ℝ) / Real.sqrt k)) := by
        ring
    _ = _ := by rw [hkdiv]

/-- **The query bound of Lemma 34**, on every oracle: for `2 ≤ n`, `1 ≤ D ≤ n` and
`1 ≤ k ≤ n`, a phase asks at most `2^19 (n/√k)((n/D)L + k)L` queries, `L = ⌈log₂ 2n⌉`. -/
theorem lemma34_cost (A : CoreData V) (s t : V) {D f k : ℕ} (P : Phase.State V)
    (hn : 2 ≤ Fintype.card V) (hD : 1 ≤ D) (hDn : D ≤ Fintype.card V) (hk : 1 ≤ k)
    (hkn : k ≤ Fintype.card V) (o : Finset V → ℝ) :
    ((phase A s t D f k P).cost o : ℝ) ≤ 2 ^ 19 * ((Fintype.card V : ℝ) / Real.sqrt k) *
      ((Fintype.card V : ℝ) / D * logFactor (Fintype.card V) + k) *
      logFactor (Fintype.card V) :=
  (Nat.cast_le.mpr (phase_cost_le A s t D f k P o)).trans (phaseBudget_le V hn hD hDn hk hkn)

end

end CutQueryComplexity.UnitSTMinCut.WeightedPhase
