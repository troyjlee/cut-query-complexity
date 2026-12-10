import CutQueryComplexity.Quantum.WeightedGlobalMinCut.DualTools

set_option autoImplicit false

/-! # The quantum Monge minimum, at the dual level (Lemma 22 of [QGMC], plan step 3)

A rectangle of entries `M x i j = val i j (read x (cell i j))`: each entry is one native query
(`cell i j`) read through a per-cell value map. For every promise input `x` the entries are
**Monge** on the box. We bound the dual cost of the threshold decision

  `∃ i ∈ [r₀, r₀ + r), ∃ j ∈ [c₀, c₁), M x i j ≤ θ`

by `32 (1 + ⌊log₂ r⌋) √(r + b − 1)` for `b = c₁ − c₀` columns, uniformly in `θ` and in the entry
alphabet (`hasDualOn_mongeBox`, and `hasDualOn_mongeDecide` on `[0, r) × [0, b)`).

The recursion: in the middle row `mid`, a minimizing column `j` (with value `v`) is the
descriptor, of cost `32 √b` by the promise maximum `HasDualOn.maxMapFam` (reversed order,
column tie-break). On its fiber the decision is `v ≤ θ`, or else the OR of the upper rows on
columns `[c₀, j]` and the lower rows on columns `[j, c₁)`: any minimizer of the middle row
dominates, by the Monge inequality, the columns cut away on either side. The two children's
sizes `σ = r + b − 1` add up to at most the parent's, so their OR (`hasDualOn_or₂`, in
quadrature) costs at most `32 ⌊log₂ r⌋ √σ`, and the descriptor step adds `32 √b ≤ 32 √σ`.
-/

namespace CutQueryComplexity.Quantum.WeightedGlobalMinCut

open QuantumQueryComplexity

noncomputable section

/-- The Monge inequality on the box `[r₀, r₁) × [c₀, c₁)`. -/
def MongeOn (M : ℕ → ℕ → ℕ) (r₀ r₁ c₀ c₁ : ℕ) : Prop :=
  ∀ i i' j j', r₀ ≤ i → i < i' → i' < r₁ → c₀ ≤ j → j < j' → j' < c₁ →
    M i j + M i' j' ≤ M i j' + M i' j

theorem MongeOn.mono {M : ℕ → ℕ → ℕ} {r₀ r₁ c₀ c₁ r₀' r₁' c₀' c₁' : ℕ}
    (h : MongeOn M r₀ r₁ c₀ c₁) (hr₀ : r₀ ≤ r₀') (hr₁ : r₁' ≤ r₁) (hc₀ : c₀ ≤ c₀')
    (hc₁ : c₁' ≤ c₁) : MongeOn M r₀' r₁' c₀' c₁' :=
  fun i i' j j' hi hii hi' hj hjj hj' =>
    h i i' j j' (by omega) hii (by omega) (by omega) hjj (by omega)

open scoped Classical in
/-- The threshold decision on the box `[r₀, r₁) × [c₀, c₁)`. -/
def boxDecide (M : ℕ → ℕ → ℕ) (θ r₀ r₁ c₀ c₁ : ℕ) : Bool :=
  decide (∃ i, r₀ ≤ i ∧ i < r₁ ∧ ∃ j, c₀ ≤ j ∧ j < c₁ ∧ M i j ≤ θ)

theorem boxDecide_eq_true {M : ℕ → ℕ → ℕ} {θ r₀ r₁ c₀ c₁ : ℕ} :
    boxDecide M θ r₀ r₁ c₀ c₁ = true ↔
      ∃ i, r₀ ≤ i ∧ i < r₁ ∧ ∃ j, c₀ ≤ j ∧ j < c₁ ∧ M i j ≤ θ := by
  simp [boxDecide]

theorem boxDecide_of_le {M : ℕ → ℕ → ℕ} {θ r₀ r₁ c₀ c₁ : ℕ} (h : r₁ ≤ r₀) :
    boxDecide M θ r₀ r₁ c₀ c₁ = false := by
  simp only [boxDecide, decide_eq_false_iff_not]
  rintro ⟨i, hi, hi', -⟩
  omega

/-- **The splitting identity.** If `j ∈ [c₀, c₁)` minimizes the middle row `m` of a Monge
box, the threshold decision on the box is `M m j ≤ θ`, or the decision on the upper rows over
columns `[c₀, j]`, or the decision on the lower rows over columns `[j, c₁)`. -/
theorem boxDecide_split {M : ℕ → ℕ → ℕ} {θ r₀ r₁ c₀ c₁ m j : ℕ}
    (hM : MongeOn M r₀ r₁ c₀ c₁) (hm : r₀ ≤ m) (hm' : m < r₁) (hj : c₀ ≤ j) (hj' : j < c₁)
    (hmin : ∀ j', c₀ ≤ j' → j' < c₁ → M m j ≤ M m j') :
    boxDecide M θ r₀ r₁ c₀ c₁ =
      (decide (M m j ≤ θ) || boxDecide M θ r₀ m c₀ (j + 1) ||
        boxDecide M θ (m + 1) r₁ j c₁) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq, boxDecide_eq_true]
  constructor
  · rintro ⟨i, hi, hi', j', hj₀, hj₁, hle⟩
    rcases lt_trichotomy i m with him | rfl | him
    · -- an upper row: column `j` is at least as good as any column right of it
      left; right
      by_cases hjj : j' ≤ j
      · exact ⟨i, hi, him, j', hj₀, by omega, hle⟩
      · have := hM i m j j' hi him hm' hj (by omega) hj₁
        have := hmin j' hj₀ hj₁
        exact ⟨i, hi, him, j, hj, by omega, by omega⟩
    · left; left
      exact le_trans (hmin j' hj₀ hj₁) hle
    · -- a lower row: column `j` is at least as good as any column left of it
      right
      by_cases hjj : j ≤ j'
      · exact ⟨i, by omega, hi', j', hjj, hj₁, hle⟩
      · have := hM m i j' j hm him hi' hj₀ (by omega) hj'
        have := hmin j' hj₀ hj₁
        exact ⟨i, by omega, hi', j, le_rfl, hj', by omega⟩
  · rintro ((hv | ⟨i, hi, hi', j', hj₀, hj₁, hle⟩) | ⟨i, hi, hi', j', hj₀, hj₁, hle⟩)
    · exact ⟨m, hm, hm', j, hj, hj', hv⟩
    · exact ⟨i, hi, by omega, j', hj₀, by omega, hle⟩
    · exact ⟨i, by omega, hi', j', by omega, hj₁, hle⟩

/-- A real inequality for combining two children in quadrature. -/
theorem sqrt_sq_add_sq_le {β₁ β₂ K s₁ s₂ σ : ℝ} (hK : 0 ≤ K) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (h₁ : β₁ ^ 2 ≤ K ^ 2 * s₁) (h₂ : β₂ ^ 2 ≤ K ^ 2 * s₂) (hs : s₁ + s₂ ≤ σ) :
    Real.sqrt (β₁ ^ 2 + β₂ ^ 2) ≤ K * Real.sqrt σ := by
  have hσ : 0 ≤ σ := by linarith
  rw [← Real.sqrt_sq hK, ← Real.sqrt_mul (sq_nonneg K)]
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg K]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {σ : Type} [Fintype σ] [DecidableEq σ]
  {X : Type} [Fintype X] [DecidableEq X]

/-- The entry `(i, j)` of the rectangle on input `x`: one query, read through a value map. -/
def mongeEntry (read : X → ι → σ) (cell : ℕ → ℕ → ι) (val : ℕ → ℕ → σ → ℕ) (x : X)
    (i j : ℕ) : ℕ :=
  val i j (read x (cell i j))

/-- The cost bound of the Monge recursion for `r` rows and `b` columns. -/
def mongeCost (r b : ℕ) : ℝ := 32 * (1 + (Nat.log 2 r : ℝ)) * Real.sqrt ((r + b - 1 : ℕ) : ℝ)

theorem mongeCost_nonneg (r b : ℕ) : 0 ≤ mongeCost r b := by
  unfold mongeCost
  positivity

/-- A child with at most half the rows costs at most `32 ⌊log₂ r⌋ √σ_child`. -/
theorem mongeCost_sq_le {r r' b' : ℕ} (hr : 2 ≤ r) (hr' : r' ≤ r / 2) :
    mongeCost r' b' ^ 2 ≤ (32 * (Nat.log 2 r : ℝ)) ^ 2 * ((r' + b' - 1 : ℕ) : ℝ) := by
  have hlog : 1 + Nat.log 2 r' ≤ Nat.log 2 r := by
    have h1 : Nat.log 2 r' ≤ Nat.log 2 (r / 2) := Nat.log_mono_right hr'
    have h2 := Nat.log_div_base 2 r
    have h3 : 0 < Nat.log 2 r := Nat.log_pos (by norm_num) hr
    omega
  have hlog' : (1 + (Nat.log 2 r' : ℝ)) ≤ (Nat.log 2 r : ℝ) := by exact_mod_cast hlog
  unfold mongeCost
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_pow]
  have h0 : (0 : ℝ) ≤ 1 + (Nat.log 2 r' : ℝ) := by positivity
  have : (1 + (Nat.log 2 r' : ℝ)) ^ 2 ≤ (Nat.log 2 r : ℝ) ^ 2 := pow_le_pow_left₀ h0 hlog' 2
  have hc : (0 : ℝ) ≤ ((r' + b' - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- **The Monge recursion on a box.** -/
theorem hasDualOn_mongeBox (read : X → ι → σ) (cell : ℕ → ℕ → ι) (val : ℕ → ℕ → σ → ℕ)
    (θ : ℕ) : ∀ r r₀ c₀ c₁, 1 ≤ r → c₀ < c₁ →
      (∀ x, MongeOn (mongeEntry read cell val x) r₀ (r₀ + r) c₀ c₁) →
      HasDualOn read (fun x => boxDecide (mongeEntry read cell val x) θ r₀ (r₀ + r)
        c₀ c₁) (mongeCost r (c₁ - c₀)) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro r₀ c₀ c₁ hr hc hMon
  let M : X → ℕ → ℕ → ℕ := mongeEntry read cell val
  set b := c₁ - c₀ with hb
  set m := r₀ + r / 2 with hm
  have hmr : m < r₀ + r := by omega
  have : Nonempty (Fin b) := ⟨⟨0, by omega⟩⟩
  -- the descriptor: the least `(value, column)` of the middle row
  let key : Fin b → σ → (Lex (ℕ × ℕ))ᵒᵈ := fun p s =>
    OrderDual.toDual (toLex (val m (c₀ + p) s, c₀ + (p : ℕ)))
  let D : X → (Lex (ℕ × ℕ))ᵒᵈ := fun x => maxFun fun p => key p (read x (cell m (c₀ + p)))
  have hD : HasDualOn read D (32 * Real.sqrt b) := by
    have h := HasDualOn.maxMapFam (read := read) (P := Fin b) (V := σ)
      (A := (Lex (ℕ × ℕ))ᵒᵈ) (g := fun p x => read x (cell m (c₀ + p)))
      (c := fun _ => 2) (fun _ => by norm_num) key
      (fun p => hasDualOn_coord read (cell m (c₀ + p)) id)
    rw [costNorm_const (by norm_num), Fintype.card_fin] at h
    exact h.mono (le_of_eq (by ring))
  -- what a descriptor value says about the inputs in its fiber
  have hspec : ∀ x d, D x = d →
      c₀ ≤ (ofLex (OrderDual.ofDual d)).2 ∧ (ofLex (OrderDual.ofDual d)).2 < c₁ ∧
        M x m (ofLex (OrderDual.ofDual d)).2 = (ofLex (OrderDual.ofDual d)).1 ∧
        ∀ j', c₀ ≤ j' → j' < c₁ → (ofLex (OrderDual.ofDual d)).1 ≤ M x m j' := by
    rintro x d rfl
    obtain ⟨p, hp⟩ := exists_eq_maxFun fun p => key p (read x (cell m (c₀ + p)))
    have hval : ofLex (OrderDual.ofDual (D x)) = (M x m (c₀ + p), c₀ + (p : ℕ)) := by
      show ofLex (OrderDual.ofDual (maxFun _)) = _
      rw [← hp]
      rfl
    rw [hval]
    refine ⟨by omega, by omega, rfl, fun j' hj₀ hj₁ => ?_⟩
    have hle := le_maxFun (fun p => key p (read x (cell m (c₀ + p)))) ⟨j' - c₀, by omega⟩
    rw [← hp] at hle
    have hj' : c₀ + (j' - c₀) = j' := by omega
    rcases Prod.Lex.le_iff.mp (OrderDual.toDual_le_toDual.mp hle) with h | h
    · have h' : M x m (c₀ + p) < M x m (c₀ + (j' - c₀)) := h
      rw [hj'] at h'
      exact h'.le
    · have h' : M x m (c₀ + p) = M x m (c₀ + (j' - c₀)) := h.1
      rw [hj'] at h'
      exact h'.le
  -- the child cost bound
  set B : ℝ := 32 * (Nat.log 2 r : ℝ) * Real.sqrt ((r + b - 1 : ℕ) : ℝ) with hB
  have hB0 : 0 ≤ B := by positivity
  have hstep := hasDualOn_descriptorStep hD
    (fun x => boxDecide (M x) θ r₀ (r₀ + r) c₀ c₁) (c := B) fun d ⟨x₀, hx₀⟩ => by
    set v := (ofLex (OrderDual.ofDual d)).1
    set j := (ofLex (OrderDual.ofDual d)).2
    obtain ⟨hj₀, hj₁, -, -⟩ := hspec x₀ d hx₀
    have hsplit : ∀ z : {x // D x = d}, boxDecide (M z.val) θ r₀ (r₀ + r) c₀ c₁ =
        (decide (v ≤ θ) || boxDecide (M z.val) θ r₀ m c₀ (j + 1) ||
          boxDecide (M z.val) θ (m + 1) (r₀ + r) j c₁) := by
      intro z
      obtain ⟨-, -, hzv, hzmin⟩ := hspec z.val d z.2
      rw [boxDecide_split (hMon z.val) (by omega) hmr hj₀ hj₁ fun j' h₀ h₁ =>
        hzv.trans_le (hzmin j' h₀ h₁)]
      exact congrArg (fun t => (decide (t ≤ θ) || _ || _)) hzv
    by_cases hv : v ≤ θ
    · -- the middle row already decides
      refine (hasDualOn_of_const _ (f := fun z : {x // D x = d} =>
        boxDecide (M z.val) θ r₀ (r₀ + r) c₀ c₁) fun z w => ?_).mono hB0
      rw [hsplit z, hsplit w]
      simp [hv]
    · -- the OR of the two children, in quadrature
      set rt := r / 2 with hrt
      set rb := r - r / 2 - 1 with hrb
      have hK : (0 : ℝ) ≤ 32 * (Nat.log 2 r : ℝ) := by positivity
      -- the upper child: rows `[r₀, m)`, columns `[c₀, j]`
      obtain ⟨βt, st, hβt0, hst0, htop, hβt, hsts⟩ : ∃ βt st : ℝ, 0 ≤ βt ∧ 0 ≤ st ∧
          HasDualOn read (fun x => boxDecide (M x) θ r₀ m c₀ (j + 1)) βt ∧
          βt ^ 2 ≤ (32 * (Nat.log 2 r : ℝ)) ^ 2 * st ∧
          st ≤ (if rt = 0 then 0 else ((rt + (j + 1 - c₀) - 1 : ℕ) : ℝ)) := by
        by_cases h0 : rt = 0
        · refine ⟨0, 0, le_rfl, le_rfl, (hasDualOn_of_const read fun x y => ?_), by simp,
            by simp [h0]⟩
          rw [boxDecide_of_le (by omega), boxDecide_of_le (by omega)]
        · have hr2 : 2 ≤ r := by omega
          refine ⟨mongeCost rt (j + 1 - c₀), ((rt + (j + 1 - c₀) - 1 : ℕ) : ℝ),
            mongeCost_nonneg _ _, Nat.cast_nonneg _, ?_, mongeCost_sq_le hr2 le_rfl, by simp [h0]⟩
          exact ih rt (by omega) r₀ c₀ (j + 1) (by omega) (by omega) fun x =>
            (hMon x).mono le_rfl (by omega) le_rfl (by omega)
      -- the lower child: rows `[m + 1, r₀ + r)`, columns `[j, c₁)`
      obtain ⟨βb, sb, hβb0, hsb0, hbot, hβb, hsbs⟩ : ∃ βb sb : ℝ, 0 ≤ βb ∧ 0 ≤ sb ∧
          HasDualOn read (fun x => boxDecide (M x) θ (m + 1) (r₀ + r) j c₁) βb ∧
          βb ^ 2 ≤ (32 * (Nat.log 2 r : ℝ)) ^ 2 * sb ∧
          sb ≤ (if rb = 0 then 0 else ((rb + (c₁ - j) - 1 : ℕ) : ℝ)) := by
        by_cases h0 : rb = 0
        · refine ⟨0, 0, le_rfl, le_rfl, (hasDualOn_of_const read fun x y => ?_), by simp,
            by simp [h0]⟩
          rw [boxDecide_of_le (by omega), boxDecide_of_le (by omega)]
        · have hr2 : 2 ≤ r := by omega
          refine ⟨mongeCost rb (c₁ - j), ((rb + (c₁ - j) - 1 : ℕ) : ℝ),
            mongeCost_nonneg _ _, Nat.cast_nonneg _, ?_, mongeCost_sq_le hr2 (by omega),
            by simp [h0]⟩
          have hend : m + 1 + rb = r₀ + r := by omega
          have h := ih rb (by omega) (m + 1) j c₁ (by omega) (by omega) fun x =>
            (hMon x).mono (by omega) (by omega) hj₀ le_rfl
          rw [hend] at h
          exact h
      -- the sizes add up
      have hsum : st + sb ≤ ((r + b - 1 : ℕ) : ℝ) := by
        have hnat : (if rt = 0 then 0 else rt + (j + 1 - c₀) - 1) +
            (if rb = 0 then 0 else rb + (c₁ - j) - 1) ≤ r + b - 1 := by
          split_ifs <;> omega
        have hcast : (if rt = 0 then (0 : ℝ) else ((rt + (j + 1 - c₀) - 1 : ℕ) : ℝ)) +
            (if rb = 0 then (0 : ℝ) else ((rb + (c₁ - j) - 1 : ℕ) : ℝ)) ≤
              ((r + b - 1 : ℕ) : ℝ) := by
          have := (Nat.cast_le (α := ℝ)).mpr hnat
          push_cast at this ⊢
          split_ifs at this ⊢ <;> linarith
        linarith
      have hor := hasDualOn_or₂ hβt0 hβb0 htop hbot
      have hcost := sqrt_sq_add_sq_le hK hst0 hsb0 hβt hβb hsum
      refine ((hor.comap (fun z : {x // D x = d} => z.val)).ofEq fun z => ?_).mono hcost
      rw [hsplit z]
      simp [hv]
  -- the descriptor plus the children
  refine hstep.mono ?_
  have hbσ : (b : ℝ) ≤ ((r + b - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show b ≤ r + b - 1 by omega)
  have hsq : Real.sqrt b ≤ Real.sqrt ((r + b - 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt hbσ
  unfold mongeCost
  rw [hB]
  nlinarith [Real.sqrt_nonneg ((r + b - 1 : ℕ) : ℝ)]

/-- **The quantum Monge lemma, dual form** (Lemma 22, threshold decision). For `r, b ≥ 1` and
entries `val i j (read x (cell i j))` that are Monge on `[0, r) × [0, b)` for every promise
input, deciding whether some entry is at most `θ` has a promise dual solution of cost
`32 (1 + ⌊log₂ r⌋) √(r + b − 1)`, uniformly in `θ` and in the entry alphabet. -/
theorem hasDualOn_mongeDecide (read : X → ι → σ) (cell : ℕ → ℕ → ι) (val : ℕ → ℕ → σ → ℕ)
    (r b : ℕ) (hr : 1 ≤ r) (hb : 1 ≤ b)
    (hM : ∀ x, ∀ i i' j j', i < i' → i' < r → j < j' → j' < b →
      val i j (read x (cell i j)) + val i' j' (read x (cell i' j')) ≤
        val i j' (read x (cell i j')) + val i' j (read x (cell i' j)))
    (θ : ℕ) :
    HasDualOn read (fun x => decide (∃ i < r, ∃ j < b, val i j (read x (cell i j)) ≤ θ))
      (32 * (1 + Nat.log 2 r) * Real.sqrt (r + b - 1)) := by
  have h := hasDualOn_mongeBox read cell val θ r 0 0 b hr (by omega) fun x i i' j j' _ hii hi' _
    hjj hj' => hM x i i' j j' hii (by omega) hjj hj'
  have hcast : ((r + b - 1 : ℕ) : ℝ) = (r : ℝ) + b - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  refine (h.ofEq fun x => ?_).mono (le_of_eq ?_)
  · apply Bool.eq_iff_iff.mpr
    simp only [boxDecide_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨i, -, hi, j, -, hj, hle⟩
      exact ⟨i, by omega, j, by omega, hle⟩
    · rintro ⟨i, hi, j, hj, hle⟩
      exact ⟨i, Nat.zero_le _, by omega, j, Nat.zero_le _, by omega, hle⟩
  · rw [mongeCost, Nat.sub_zero, hcast]

end

end CutQueryComplexity.Quantum.WeightedGlobalMinCut
