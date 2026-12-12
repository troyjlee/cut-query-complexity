import CutQueryComplexity.Model.Randomized

/-!
# Averaging a randomized tree into a deterministic one

The algorithm side of Yao's principle, for the library's randomized trees `RTree`. Fix a finite set
`s` of inputs, each giving an oracle `read x`, and nonnegative weights `ν`. Some deterministic tree
`D` with the same budget does at least as well as a randomized tree `T` on `ν`-average
(`RTree.exists_dtree_ge`). Moreover, on every input of `s` the run of `D` is a supported run of `T`:
it has an output and a query count that `T` produces with positive probability. So every worst-case
bound on the supported query counts of `T` on `s` also holds for `D`.

The proof is by induction on the budget. At each node `T` draws its next action from a probability
mass function. Some action in its support scores at least the mean, where an action's score is the
`ν`-weighted success probability of `T` after taking it. After a query, the inputs of `s` split by
their answer, and the induction runs on each part.

Nothing here assumes that answers, outputs or random choices range over finite sets.

The file also cuts a deterministic tree down to a smaller budget (`DTree.truncate`), which changes
nothing on oracles where the tree already stays within that budget (`DTree.run_truncate`), and
combines the two (`RTree.exists_dtree_of_cost_le`, `RTree.exists_dtree_err`).
-/

namespace CutQueryComplexity

open scoped ENNReal

namespace DTree

variable {I A O : Type}

/-- Cut a tree down to budget `k`. Where the original tree would query with no budget left, output
the fallback `o`. A budget-`0` tree is an output, so a fallback is needed in general. -/
def truncate (o : O) : {q : ℕ} → (k : ℕ) → DTree I A O q → DTree I A O k
  | 0, _, T => pure (O := O) T
  | _ + 1, _, Sum.inl o' => pure o'
  | _ + 1, 0, Sum.inr _ => o
  | _ + 1, k + 1, Sum.inr (i, next) => query i fun a => truncate o k (next a)

/-- Truncating at a budget that the tree respects on the oracle `read` changes neither the output
nor the query count there. -/
theorem run_truncate (o : O) {q : ℕ} (k : ℕ) (T : DTree I A O q) (read : I → A)
    (h : T.cost read ≤ k) : (T.truncate o k).run read = T.run read := by
  induction q generalizing k with
  | zero => rw [truncate]; exact run_pure (q := k) read T
  | succ q ih =>
      rcases T with o' | ⟨i, next⟩
      · rw [truncate, run_pure]; rfl
      · cases k with
        | zero => simp [cost, run] at h
        | succ k =>
            have hk : (next (read i)).cost read ≤ k := by
              simpa [cost, run] using h
            simp [truncate, run_query, ih k (next (read i)) hk, run]

end DTree

namespace RTree

variable {I A O X : Type}

noncomputable section

/-! ### Success probabilities, one step at a time -/

/-- One step of `run` for a tree with budget `q + 1`, drawn from `μ`. -/
theorem run_succ {q : ℕ} (μ : PMF (O ⊕ (I × (A → RTree I A O q)))) (read : I → A) :
    run (q := q + 1) read μ = μ.bind fun action => match action with
      | Sum.inl o => PMF.pure (o, 0)
      | Sum.inr (i, next) => (run read (next (read i))).map fun p => (p.1, p.2 + 1) := rfl

theorem successProb_nonneg {q : ℕ} (T : RTree I A O q) (read : I → A) (Good : O → Prop) :
    0 ≤ T.successProb read Good :=
  ENNReal.toReal_nonneg

theorem successProb_le_one {q : ℕ} (T : RTree I A O q) (read : I → A) (Good : O → Prop) :
    T.successProb read Good ≤ 1 := by
  unfold successProb
  have h : (run read T).toOuterMeasure {p | Good p.1} ≤ 1 := by
    calc (run read T).toOuterMeasure {p | Good p.1}
        ≤ (run read T).toOuterMeasure Set.univ := MeasureTheory.measure_mono (Set.subset_univ _)
      _ = 1 := by simp [PMF.toOuterMeasure_apply, PMF.tsum_coe]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h)

open Classical in
/-- `1` if `o` is a good output, else `0`. -/
def goodInd (Good : O → Prop) (o : O) : ℝ := if Good o then 1 else 0

theorem goodInd_nonneg (Good : O → Prop) (o : O) : 0 ≤ goodInd Good o := by
  unfold goodInd; split_ifs <;> norm_num

theorem goodInd_le_one (Good : O → Prop) (o : O) : goodInd Good o ≤ 1 := by
  unfold goodInd; split_ifs <;> norm_num

/-- The success probability of a deterministic tree is `1` if its output is good, else `0`. -/
theorem successProb_ofDeterministic {q : ℕ} (D : DTree I A O q) (read : I → A)
    (Good : O → Prop) :
    (ofDeterministic D).successProb read Good = goodInd Good (D.eval read) := by
  classical
  rw [successProb, run_ofDeterministic, PMF.toOuterMeasure_pure_apply]
  by_cases h : Good (D.eval read) <;> simp_all [goodInd, DTree.eval]

/-- The score of a first action of a tree with budget `q + 1`: the success probability after
taking it. -/
def actionProb {q : ℕ} (read : I → A) (Good : O → Prop) :
    O ⊕ (I × (A → RTree I A O q)) → ℝ
  | Sum.inl o => goodInd Good o
  | Sum.inr (i, next) => (next (read i)).successProb read Good

theorem actionProb_nonneg {q : ℕ} (read : I → A) (Good : O → Prop)
    (act : O ⊕ (I × (A → RTree I A O q))) : 0 ≤ actionProb read Good act := by
  rcases act with o | ⟨i, next⟩
  · exact goodInd_nonneg Good o
  · exact successProb_nonneg _ _ _

theorem actionProb_le_one {q : ℕ} (read : I → A) (Good : O → Prop)
    (act : O ⊕ (I × (A → RTree I A O q))) : actionProb read Good act ≤ 1 := by
  rcases act with o | ⟨i, next⟩
  · exact goodInd_le_one Good o
  · exact successProb_le_one _ _ _

/-- The real-valued form of the measure of a set under a probability mass function. -/
private theorem toReal_toOuterMeasure {α : Type} (μ : PMF α) (S : Set α) :
    (μ.toOuterMeasure S).toReal = ∑' a, (μ a).toReal * S.indicator 1 a := by
  classical
  rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq]
  · congr 1; ext a
    by_cases ha : a ∈ S <;> simp [Set.indicator, ha]
  · intro a
    by_cases ha : a ∈ S <;> simp [Set.indicator, ha, PMF.apply_ne_top]

/-- A budget-`0` tree is a distribution `μ` on outputs. -/
theorem successProb_zero (μ : PMF O) (read : I → A) (Good : O → Prop) :
    successProb (I := I) (A := A) (q := 0) μ read Good = ∑' o, (μ o).toReal * goodInd Good o := by
  classical
  show ((PMF.map (fun o => (o, 0)) μ).toOuterMeasure {p | Good p.1}).toReal = _
  rw [PMF.toOuterMeasure_map_apply, toReal_toOuterMeasure]
  congr 1

/-- A budget-`(q + 1)` tree is a distribution `μ` on first actions. -/
theorem successProb_succ {q : ℕ} (μ : PMF (O ⊕ (I × (A → RTree I A O q)))) (read : I → A)
    (Good : O → Prop) :
    successProb (q := q + 1) μ read Good = ∑' act, (μ act).toReal * actionProb read Good act := by
  classical
  unfold successProb
  rw [run_succ, PMF.toOuterMeasure_bind_apply, ENNReal.tsum_toReal_eq]
  · congr 1; ext act
    rw [ENNReal.toReal_mul]
    congr 1
    rcases act with o | ⟨i, next⟩
    · by_cases h : Good o <;>
        simp [PMF.toOuterMeasure_pure_apply, actionProb, goodInd, h]
    · simp only [actionProb, successProb, PMF.toOuterMeasure_map_apply]
      rfl
  · intro act
    refine ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)
    calc _ ≤ PMF.toOuterMeasure _ Set.univ := MeasureTheory.measure_mono (Set.subset_univ _)
      _ = 1 := by simp [PMF.toOuterMeasure_apply, PMF.tsum_coe]

/-! ### Choosing an action at least as good as the mean -/

/-- A bounded nonnegative function takes, at some point of the support of a probability mass
function, a value at least its mean. -/
theorem exists_mem_support_mean_le {α : Type} (μ : PMF α) (f : α → ℝ) (B : ℝ)
    (h0 : ∀ a, 0 ≤ f a) (hB : ∀ a, f a ≤ B) :
    ∃ a ∈ μ.support, ∑' b, (μ b).toReal * f b ≤ f a := by
  by_contra hcon
  push Not at hcon
  set E := ∑' b, (μ b).toReal * f b
  have hμ : Summable fun b => (μ b).toReal :=
    ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
  have hμ1 : ∑' b, (μ b).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (PMF.apply_ne_top μ), PMF.tsum_coe, ENNReal.toReal_one]
  have hf : Summable fun b => (μ b).toReal * f b :=
    Summable.of_nonneg_of_le (fun b => mul_nonneg ENNReal.toReal_nonneg (h0 b))
      (fun b => mul_le_mul_of_nonneg_left (hB b) ENNReal.toReal_nonneg) (hμ.mul_right B)
  obtain ⟨a₀, ha₀⟩ := μ.support_nonempty
  have hle : (fun b => (μ b).toReal * f b) ≤ fun b => (μ b).toReal * E := by
    intro b
    by_cases hb : b ∈ μ.support
    · exact mul_le_mul_of_nonneg_left (hcon b hb).le ENNReal.toReal_nonneg
    · rw [PMF.mem_support_iff, not_not] at hb
      simp [hb]
  have hlt : (μ a₀).toReal * f a₀ < (μ a₀).toReal * E := by
    refine mul_lt_mul_of_pos_left (hcon a₀ ha₀) ?_
    exact ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp ha₀) (PMF.apply_ne_top _ _)
  have := Summable.tsum_lt_tsum hle hlt hf (hμ.mul_right E)
  rw [tsum_mul_right, hμ1, one_mul] at this
  exact lt_irrefl _ this

/-- The weighted form: for scores `g x` in `[0, 1]` and nonnegative weights, some action in the
support has weighted score at least the weighted mean score. -/
theorem exists_mem_support_weighted {α : Type} (μ : PMF α) (s : Finset X) (ν : X → ℝ)
    (hν : ∀ x, 0 ≤ ν x) (g : X → α → ℝ) (h0 : ∀ x a, 0 ≤ g x a) (h1 : ∀ x a, g x a ≤ 1) :
    ∃ a ∈ μ.support,
      ∑ x ∈ s, ν x * ∑' b, (μ b).toReal * g x b ≤ ∑ x ∈ s, ν x * g x a := by
  have hμ : Summable fun b => (μ b).toReal :=
    ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
  have hsum : ∀ x, Summable fun b => (μ b).toReal * g x b := fun x =>
    Summable.of_nonneg_of_le (fun b => mul_nonneg ENNReal.toReal_nonneg (h0 x b))
      (fun b => by simpa using mul_le_mul_of_nonneg_left (h1 x b) ENNReal.toReal_nonneg) hμ
  obtain ⟨a, ha, hle⟩ := exists_mem_support_mean_le μ (fun b => ∑ x ∈ s, ν x * g x b)
    (∑ x ∈ s, ν x)
    (fun b => Finset.sum_nonneg fun x _ => mul_nonneg (hν x) (h0 x b))
    (fun b => Finset.sum_le_sum fun x _ => by
      simpa using mul_le_mul_of_nonneg_left (h1 x b) (hν x))
  refine ⟨a, ha, le_of_eq_of_le ?_ hle⟩
  have hx : ∀ x, ν x * ∑' b, (μ b).toReal * g x b = ∑' b, (μ b).toReal * (ν x * g x b) :=
    fun x => by rw [← tsum_mul_left]; congr 1; ext b; ring
  rw [Finset.sum_congr rfl fun x _ => hx x, ← Summable.tsum_finsetSum fun x _ => by
    simpa only [mul_left_comm] using (hsum x).mul_left (ν x)]
  congr 1; ext b; rw [Finset.mul_sum]

/-! ### The averaging theorem -/

/-- **Averaging.** For every randomized tree `T`, every finite set `s` of inputs and nonnegative
weights `ν`, some deterministic tree `D` with the same budget has `ν`-weighted success at least that
of `T` on `s`, and on every input of `s` the run of `D` (its output and query count) is a supported
run of `T`. -/
theorem exists_dtree_ge {q : ℕ} (T : RTree I A O q) (read : X → I → A) (Good : X → O → Prop)
    (s : Finset X) (ν : X → ℝ) (hν : ∀ x, 0 ≤ ν x) :
    ∃ D : DTree I A O q,
      ∑ x ∈ s, ν x * T.successProb (read x) (Good x) ≤
        ∑ x ∈ s, ν x * (ofDeterministic D).successProb (read x) (Good x) ∧
      ∀ x ∈ s, D.run (read x) ∈ (T.run (read x)).support := by
  classical
  induction q generalizing s with
  | zero =>
      obtain ⟨o, ho, hle⟩ := exists_mem_support_weighted (show PMF O from T) s ν hν
        (fun x o => goodInd (Good x) o) (fun x o => goodInd_nonneg _ _)
        (fun x o => goodInd_le_one _ _)
      refine ⟨DTree.pure o, le_trans (le_of_eq ?_) (le_trans hle (le_of_eq ?_)), fun x _ => ?_⟩
      · exact Finset.sum_congr rfl fun x _ => congrArg _ (successProb_zero _ _ _)
      · refine Finset.sum_congr rfl fun x _ => congrArg _ ?_
        rw [successProb_ofDeterministic, DTree.eval_pure]
      · rw [DTree.run_pure]
        show (o, 0) ∈ (PMF.map (fun o => (o, 0)) (show PMF O from T)).support
        exact (PMF.mem_support_map_iff _ _ _).mpr ⟨o, ho, rfl⟩
  | succ q ih =>
      obtain ⟨act, hact, hle⟩ := exists_mem_support_weighted (show PMF _ from T) s ν hν
        (fun x act => actionProb (read x) (Good x) act)
        (fun x act => actionProb_nonneg _ _ _) (fun x act => actionProb_le_one _ _ _)
      have hrun : ∀ x, run (read x) T = _ := fun x => run_succ (show PMF _ from T) (read x)
      have hsp : ∀ x, T.successProb (read x) (Good x) =
          ∑' act, ((show PMF _ from T) act).toReal * actionProb (read x) (Good x) act :=
        fun x => successProb_succ _ _ _
      rcases act with o | ⟨i, next⟩
      · refine ⟨DTree.pure o, ?_, fun x _ => ?_⟩
        · refine le_trans (le_of_eq ?_) (le_trans hle (le_of_eq ?_))
          · exact Finset.sum_congr rfl fun x _ => by rw [hsp x]
          · refine Finset.sum_congr rfl fun x _ => ?_
            rw [successProb_ofDeterministic, DTree.eval_pure]
            rfl
        · rw [hrun x, DTree.run_pure]
          exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨_, hact, by simp⟩
      · -- Split the inputs by their answer to the query `i`.
        let part : A → Finset X := fun a => s.filter fun x => read x i = a
        have hD : ∀ a, ∃ D : DTree I A O q,
            ∑ x ∈ part a, ν x * (next a).successProb (read x) (Good x) ≤
              ∑ x ∈ part a, ν x * (ofDeterministic D).successProb (read x) (Good x) ∧
            ∀ x ∈ part a, D.run (read x) ∈ ((next a).run (read x)).support :=
          fun a => ih (next a) (part a)
        choose Dn hDle hDsupp using hD
        refine ⟨DTree.query i Dn, ?_, fun x hx => ?_⟩
        · refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => by rw [hsp x]))
            (le_trans hle ?_)
          have hmaps : ∀ x ∈ s, read x i ∈ s.image fun x => read x i :=
            fun x hx => Finset.mem_image_of_mem _ hx
          rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← Finset.sum_fiberwise_of_maps_to hmaps]
          refine Finset.sum_le_sum fun a _ => ?_
          calc ∑ x ∈ s with read x i = a, ν x * actionProb (read x) (Good x) (Sum.inr (i, next))
              = ∑ x ∈ part a, ν x * (next a).successProb (read x) (Good x) := by
                refine Finset.sum_congr rfl fun x hx => ?_
                rw [(Finset.mem_filter.mp hx).2.symm]
                rfl
            _ ≤ ∑ x ∈ part a, ν x * (ofDeterministic (Dn a)).successProb (read x) (Good x) :=
                hDle a
            _ = ∑ x ∈ s with read x i = a,
                  ν x * (ofDeterministic (DTree.query i Dn)).successProb (read x) (Good x) := by
                refine Finset.sum_congr rfl fun x hx => ?_
                rw [successProb_ofDeterministic, successProb_ofDeterministic, DTree.eval_query,
                  (Finset.mem_filter.mp hx).2]
        · have hxp : x ∈ part (read x i) := Finset.mem_filter.mpr ⟨hx, rfl⟩
          rw [hrun x]
          refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨_, hact, ?_⟩
          refine (PMF.mem_support_map_iff _ _ _).mpr ⟨_, hDsupp _ x hxp, ?_⟩
          simp [DTree.run_query]

/-! ### The largest supported query count -/

/-- On a finite set of inputs, the largest query count of a supported run exists and is attained
(or is `0`). -/
theorem exists_maxCost {q : ℕ} (T : RTree I A O q) (read : X → I → A) (s : Finset X) :
    ∃ k ≤ q, (∀ x ∈ s, ∀ p ∈ (T.run (read x)).support, p.2 ≤ k) ∧
      (k = 0 ∨ ∃ x ∈ s, ∃ p ∈ (T.run (read x)).support, p.2 = k) := by
  classical
  let P : ℕ → Prop := fun k => ∀ x ∈ s, ∀ p ∈ (T.run (read x)).support, p.2 ≤ k
  have hq : P q := fun x _ p hp => cost_le T (read x) hp
  refine ⟨Nat.find ⟨q, hq⟩, Nat.find_min' _ hq, Nat.find_spec ⟨q, hq⟩, ?_⟩
  rcases h : Nat.find ⟨q, hq⟩ with _ | j
  · exact Or.inl rfl
  · right
    have hj : ¬ P j := Nat.find_min ⟨q, hq⟩ (by omega)
    simp only [P, not_forall, not_le] at hj
    obtain ⟨x, hx, p, hp, hlt⟩ := hj
    have hle := Nat.find_spec ⟨q, hq⟩ x hx p hp
    exact ⟨x, hx, p, hp, by omega⟩

/-! ### Combinations used by the reduction -/

/-- Averaging at a smaller budget: if every supported run of `T` on `s` makes at most `k` queries,
some deterministic tree with budget `k` does at least as well on `ν`-average, and its runs on `s` are
supported runs of `T`. The fallback output `o` is never used on `s`. -/
theorem exists_dtree_of_cost_le (o : O) {q : ℕ} (T : RTree I A O q) (read : X → I → A)
    (Good : X → O → Prop) (s : Finset X) (ν : X → ℝ) (hν : ∀ x, 0 ≤ ν x) (k : ℕ)
    (hk : ∀ x ∈ s, ∀ p ∈ (T.run (read x)).support, p.2 ≤ k) :
    ∃ D : DTree I A O k,
      ∑ x ∈ s, ν x * T.successProb (read x) (Good x) ≤
        ∑ x ∈ s, ν x * (ofDeterministic D).successProb (read x) (Good x) ∧
      ∀ x ∈ s, D.run (read x) ∈ (T.run (read x)).support := by
  obtain ⟨D, hle, hsupp⟩ := exists_dtree_ge T read Good s ν hν
  have hrun : ∀ x ∈ s, (D.truncate o k).run (read x) = D.run (read x) := fun x hx =>
    DTree.run_truncate o k D (read x) (hk x hx _ (hsupp x hx))
  refine ⟨D.truncate o k, le_trans hle (le_of_eq ?_), fun x hx => (hrun x hx).symm ▸ hsupp x hx⟩
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [successProb_ofDeterministic, successProb_ofDeterministic, DTree.eval, DTree.eval,
    hrun x hx]

/-- The error form, for weights summing to `1` and a tree that succeeds with probability at least
`1 - ε` on every input of `s`: some deterministic tree with budget `k` has `ν`-average error at most
`ε`, and its runs on `s` are supported runs of `T`. -/
theorem exists_dtree_err (o : O) {q : ℕ} (T : RTree I A O q) (read : X → I → A)
    (Good : X → O → Prop) (s : Finset X) (ν : X → ℝ) (hν : ∀ x, 0 ≤ ν x)
    (hsum : ∑ x ∈ s, ν x = 1) (ε : ℝ) (hT : ∀ x ∈ s, 1 - ε ≤ T.successProb (read x) (Good x))
    (k : ℕ) (hk : ∀ x ∈ s, ∀ p ∈ (T.run (read x)).support, p.2 ≤ k) :
    ∃ D : DTree I A O k,
      ∑ x ∈ s, ν x * (1 - (ofDeterministic D).successProb (read x) (Good x)) ≤ ε ∧
      ∀ x ∈ s, D.run (read x) ∈ (T.run (read x)).support := by
  obtain ⟨D, hle, hsupp⟩ := exists_dtree_of_cost_le o T read Good s ν hν k hk
  refine ⟨D, ?_, hsupp⟩
  have hT' : ∑ x ∈ s, ν x * (1 - ε) ≤ ∑ x ∈ s, ν x * T.successProb (read x) (Good x) :=
    Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hT x hx) (hν x)
  have h1 : ∑ x ∈ s, ν x * (1 - ε) = 1 - ε := by rw [← Finset.sum_mul, hsum, one_mul]
  have h2 : ∑ x ∈ s, ν x * (1 - (ofDeterministic D).successProb (read x) (Good x)) =
      1 - ∑ x ∈ s, ν x * (ofDeterministic D).successProb (read x) (Good x) := by
    simp_rw [mul_sub, mul_one]; rw [Finset.sum_sub_distrib, hsum]
  linarith

end
end RTree
end CutQueryComplexity
