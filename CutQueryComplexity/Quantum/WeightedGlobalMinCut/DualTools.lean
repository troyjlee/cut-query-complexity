import QuantumQueryComplexity.Adaptive
import QuantumQueryComplexity.Promise.Max
import QuantumQueryComplexity.Promise.TreeSearch
import QuantumQueryComplexity.Promise.PredictionTreeCompose

set_option autoImplicit false

/-! # Promise-dual tools with coefficient one

Three bounds on promise dual solutions (`HasDualOn`) that the quantum Monge search needs with
**unit coefficient** on the recursive costs (plan, step 3):

* `HasDualOn.toBool` — a Boolean function determined by `f` costs no more than `f`. Tag the
  left vectors with the output bit and the right vectors with the complemented bit: the tags
  are orthogonal exactly on pairs with equal Boolean outputs.
* `hasDualOn_or` — the OR of Boolean children of costs `a_p > 0` costs `√(∑ a_p²)`. A positive
  input uses one canonical true child scaled by `√(a/a_p)`; a negative input uses all children
  scaled by `√(a_p/a)`.
* `HasDualOn.descriptorStep` — a descriptor of cost `g`, and on every nonempty fiber a cost-`c`
  solution of a Boolean function, give that function at cost `g + c` (descriptor composition,
  `HasDualOn.descriptorCompose`, followed by the free Boolean projection).

Both of the first two are instances of one construction, the scaled direct sum
`scaledSum`: child solutions are direct-summed with input-dependent scalars on each side.
-/

namespace CutQueryComplexity.Quantum.WeightedGlobalMinCut

open QuantumQueryComplexity

noncomputable section

variable {ι : Type} [Fintype ι] {σ : Type} [DecidableEq σ]
  {X : Type} [Fintype X] {read : X → ι → σ}

/-! ## Scaled direct sums -/

section ScaledSum

variable {P : Type} [Fintype P] [DecidableEq P] {O O' : Type} [DecidableEq O] [DecidableEq O']
  {K : P → Type} [∀ p, Fintype (K p)] {f : P → X → O}

/-- **Scaled direct sum.** The child solutions `Q p` are direct-summed, the left vectors of
input `x` scaled by `su x p` and the right vectors of input `y` by `sv y p`. It is feasible
for `F` as soon as the scalars satisfy the scalar identity `hs`. -/
def scaledSumDual (Q : ∀ p, DualPairOn read (K p) (f p)) (su sv : X → P → ℝ) (F : X → O')
    (hs : ∀ x y, (∑ p, su x p * sv y p * (if f p x = f p y then (0 : ℝ) else 1)) =
      if F x = F y then 0 else 1) :
    DualPairOn read (Σ p, K p) F where
  u x i pk := su x pk.1 * (Q pk.1).u x i pk.2
  v y i pk := sv y pk.1 * (Q pk.1).v y i pk.2
  constraint x y := by
    have h1 : ∀ i, (if read x i = read y i then (0 : ℝ) else
        ∑ pk : (Σ p, K p), su x pk.1 * (Q pk.1).u x i pk.2 * (sv y pk.1 * (Q pk.1).v y i pk.2))
        = ∑ p, su x p * sv y p * (if read x i = read y i then (0 : ℝ) else
            ∑ k, (Q p).u x i k * (Q p).v y i k) := by
      intro i
      by_cases hi : read x i = read y i
      · simp [hi]
      · simp only [hi, ite_false, Fintype.sum_sigma, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => by ring
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm, ← hs x y]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.mul_sum, (Q p).constraint x y]

omit [DecidableEq P] in
/-- The cost of a scaled direct sum: the scaled child costs, summed. -/
theorem scaledSumDual_isCostLe (Q : ∀ p, DualPairOn read (K p) (f p)) (su sv : X → P → ℝ)
    (F : X → O') (hs : ∀ x y, (∑ p, su x p * sv y p * (if f p x = f p y then (0 : ℝ) else 1)) =
      if F x = F y then 0 else 1)
    {c : P → ℝ} (hQ : ∀ p, (Q p).IsCostLe (c p)) {C : ℝ}
    (hu : ∀ x, ∑ p, su x p ^ 2 * c p ≤ C) (hv : ∀ x, ∑ p, sv x p ^ 2 * c p ≤ C) :
    (scaledSumDual Q su sv F hs).IsCostLe C := by
  have key : ∀ (s : X → P → ℝ) (w : ∀ p, X → ι → K p → ℝ) (x : X),
      (∑ i, ∑ pk : (Σ p, K p), s x pk.1 * w pk.1 x i pk.2 * (s x pk.1 * w pk.1 x i pk.2))
        = ∑ p, s x p ^ 2 * ∑ i, ∑ k, w p x i k * w p x i k := by
    intro s w x
    simp only [Fintype.sum_sigma]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  constructor
  · intro x
    refine le_trans (le_of_eq (key su (fun p => (Q p).u) x)) (le_trans ?_ (hu x))
    exact Finset.sum_le_sum fun p _ =>
      mul_le_mul_of_nonneg_left ((hQ p).1 x) (sq_nonneg _)
  · intro x
    refine le_trans (le_of_eq (key sv (fun p => (Q p).v) x)) (le_trans ?_ (hv x))
    exact Finset.sum_le_sum fun p _ =>
      mul_le_mul_of_nonneg_left ((hQ p).2 x) (sq_nonneg _)

end ScaledSum

/-- **Scaled direct sum, bundled.** -/
theorem hasDualOn_scaledSum {P : Type} [Fintype P] [DecidableEq P] {O O' : Type}
    [DecidableEq O] [DecidableEq O'] {f : P → X → O} {c : P → ℝ}
    (h : ∀ p, HasDualOn read (f p) (c p)) (su sv : X → P → ℝ) (F : X → O')
    (hs : ∀ x y, (∑ p, su x p * sv y p * (if f p x = f p y then (0 : ℝ) else 1)) =
      if F x = F y then 0 else 1) {C : ℝ}
    (hu : ∀ x, ∑ p, su x p ^ 2 * c p ≤ C) (hv : ∀ x, ∑ p, sv x p ^ 2 * c p ≤ C) :
    HasDualOn read F C := by
  choose K hK Q hQ using h
  let _ := hK
  exact ⟨Σ p, K p, inferInstance, scaledSumDual Q su sv F hs,
    scaledSumDual_isCostLe Q su sv F hs hQ hu hv⟩

/-! ## Boolean projection is free -/

/-- **A Boolean function determined by `f` costs no more than `f`.** The left vectors are
tagged by the output bit, the right vectors by its complement. -/
theorem hasDualOn_toBool {O : Type} [DecidableEq O] {f : X → O} {c : ℝ}
    (h : HasDualOn read f c) (b : X → Bool) (hb : ∀ x y, f x = f y → b x = b y) :
    HasDualOn read b c := by
  refine hasDualOn_scaledSum (P := Bool) (f := fun _ => f) (c := fun _ => c) (fun _ => h)
    (fun x t => if t = b x then 1 else 0) (fun y t => if t = !b y then 1 else 0) b
    (fun x y => ?_) (fun x => ?_) (fun x => ?_)
  · rw [Fintype.sum_bool]
    by_cases hf : f x = f y
    · have := hb x y hf
      simp [hf, this]
    · rcases hbx : b x <;> rcases hby : b y <;> simp [hf]
  · rw [Fintype.sum_bool]
    rcases b x <;> simp
  · rw [Fintype.sum_bool]
    rcases b x <;> simp

/-! ## OR in quadrature -/

/-- **The OR of Boolean children combines in quadrature, with coefficient one.** On any
promise, children `f p` with dual solutions of costs `a p > 0` give their OR a dual solution of
cost `√(∑ a_p²)`. -/
theorem hasDualOn_or {P : Type} [Fintype P] [DecidableEq P] {f : P → X → Bool} {a : P → ℝ}
    (ha : ∀ p, 0 < a p) (h : ∀ p, HasDualOn read (f p) (a p)) :
    HasDualOn read (fun x => decide (∃ p, f p x = true)) (Real.sqrt (∑ p, a p ^ 2)) := by
  classical
  set A := Real.sqrt (∑ p, a p ^ 2) with hA
  have hsum : 0 ≤ ∑ p, a p ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
  have hA2 : A ^ 2 = ∑ p, a p ^ 2 := Real.sq_sqrt hsum
  have hApos : ∀ p, 0 < A := fun p => by
    rw [hA]
    apply Real.sqrt_pos.mpr
    exact lt_of_lt_of_le (pow_pos (ha p) 2)
      (Finset.single_le_sum (f := fun p => a p ^ 2) (fun p _ => sq_nonneg _) (Finset.mem_univ p))
  -- the scalars: a canonical true child on positive inputs, every child on negative inputs
  let s : X → P → ℝ := fun x p =>
    if hx : ∃ q, f q x = true then (if p = hx.choose then Real.sqrt (A / a p) else 0)
    else Real.sqrt (a p / A)
  have hone : ∀ p, Real.sqrt (A / a p) * Real.sqrt (a p / A) = 1 := fun p => by
    rw [← Real.sqrt_mul (div_nonneg (hApos p).le (ha p).le), div_mul_div_comm, mul_comm (a p),
      div_self (mul_ne_zero (hApos p).ne' (ha p).ne'), Real.sqrt_one]
  refine hasDualOn_scaledSum h s s _ (fun x y => ?_) (fun x => ?_) (fun x => ?_)
  · by_cases hx : ∃ q, f q x = true <;> by_cases hy : ∃ q, f q y = true
    · -- both positive: the canonical children are true on both inputs
      rw [ite_eq_left (by simp [hx, hy])]
      refine Finset.sum_eq_zero fun p _ => ?_
      simp only [s, dite_eq_left hx, dite_eq_left hy]
      by_cases hpx : p = hx.choose
      · by_cases hpy : p = hy.choose
        · have h1 : f p x = true := hpx ▸ hx.choose_spec
          have h2 : f p y = true := hpy ▸ hy.choose_spec
          simp [h1, h2]
        · simp [hpy]
      · simp [hpx]
    · -- `x` positive, `y` negative: only the canonical child of `x` contributes, once
      push Not at hy
      rw [ite_eq_right (by simp [hx, hy])]
      rw [Finset.sum_eq_single hx.choose]
      · have hy' : ¬ ∃ q, f q y = true := by simpa using hy
        have hfy : f hx.choose y = false := by simpa using hy hx.choose
        simp [s, hx, hy', hx.choose_spec, hfy, hone]
      · intro p _ hp
        simp [s, dite_eq_left hx, hp]
      · simp
    · -- `x` negative, `y` positive: symmetric
      push Not at hx
      rw [ite_eq_right (by simp [hx, hy])]
      rw [Finset.sum_eq_single hy.choose]
      · have hx' : ¬ ∃ q, f q x = true := by simpa using hx
        have hfx : f hy.choose x = false := by simpa using hx hy.choose
        have hone' := hone hy.choose
        rw [mul_comm] at hone'
        simp [s, hy, hx', hy.choose_spec, hfx, hone']
      · intro p _ hp
        simp [s, dite_eq_left hy, hp]
      · simp
    · -- both negative: every child agrees
      push Not at hx hy
      rw [ite_eq_left (by simp [hx, hy])]
      refine Finset.sum_eq_zero fun p _ => ?_
      simp [hx p, hy p]
  all_goals
    by_cases hx : ∃ q, f q x = true
    · rw [Finset.sum_eq_single hx.choose]
      · simp only [s, dite_eq_left hx, ite_true]
        rw [Real.sq_sqrt (div_nonneg (hApos hx.choose).le (ha _).le),
          div_mul_cancel₀ _ (ha _).ne']
      · intro p _ hp
        simp [s, dite_eq_left hx, hp]
      · simp
    · simp only [s, dite_eq_right hx]
      have hP : ∀ p, Real.sqrt (a p / A) ^ 2 * a p = a p ^ 2 / A := fun p => by
        rw [Real.sq_sqrt (div_nonneg (ha p).le (hApos p).le)]
        ring
      simp only [hP]
      rw [← Finset.sum_div, ← hA2]
      by_cases hA0 : A = 0
      · simp [hA0]
      · rw [sq, mul_div_assoc, div_self hA0, mul_one]

/-- **Two children**, with nonnegative costs: a zero-cost child is constant on the promise
and is resolved before scaling. -/
theorem hasDualOn_or₂ {f g : X → Bool} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : HasDualOn read f a) (hg : HasDualOn read g b) :
    HasDualOn read (fun x => f x || g x) (Real.sqrt (a ^ 2 + b ^ 2)) := by
  classical
  have hconst : ∀ {h k : X → Bool} {c : ℝ}, 0 ≤ c → HasDualOn read h 0 → HasDualOn read k c →
      HasDualOn read (fun x => h x || k x) c := by
    intro h k c hc hh hk
    by_cases hX : Nonempty X
    · obtain ⟨x₀⟩ := hX
      have hcst := hh.eq_of_cost_zero
      rcases hx₀ : h x₀
      · refine hk.ofEq fun x => ?_
        rw [hcst x x₀, hx₀, Bool.false_or]
      · exact (hasDualOn_of_const read fun x y => by
          simp [hcst x x₀, hcst y x₀, hx₀]).mono hc
    · exact (hasDualOn_of_const read fun x _ => absurd ⟨x⟩ hX).mono hc
  rcases ha.lt_or_eq with ha' | rfl
  · rcases hb.lt_or_eq with hb' | rfl
    · have h := hasDualOn_or (P := Bool) (f := fun t => if t then g else f)
        (a := fun t => if t then b else a) (fun t => by cases t <;> simpa)
        (fun t => by cases t <;> simpa)
      have hcost : (∑ t : Bool, (if t then b else a) ^ 2) = a ^ 2 + b ^ 2 := by
        simp [add_comm]
      rw [hcost] at h
      refine h.ofEq fun x => ?_
      rcases hfx : f x <;> rcases hgx : g x <;> simp [Bool.exists_bool, hfx, hgx]
    · have := (hconst ha hg hf).ofEq fun x => Bool.or_comm (g x) (f x)
      refine this.mono ?_
      rw [show (0 : ℝ) ^ 2 = 0 by ring, add_zero, Real.sqrt_sq ha]
  · refine (hconst hb hf hg).mono ?_
    rw [show (0 : ℝ) ^ 2 = 0 by ring, zero_add, Real.sqrt_sq hb]

/-! ## Descriptor steps -/

/-- **A descriptor step.** A descriptor `D` (of any type) with a dual solution of cost `g`,
and on every nonempty fiber `{x // D x = d}` a dual solution of cost `c` for a Boolean `F`,
give `F` a dual solution of cost `g + c`. The descriptor is recoded into its finite range,
composed with the branches (`HasDualOn.descriptorCompose`), and the joint output is projected
to `F` for free (`HasDualOn.toBool`). -/
theorem hasDualOn_descriptorStep {Δ : Type} [DecidableEq Δ] {D : X → Δ} {g c : ℝ}
    (hD : HasDualOn read D g) (F : X → Bool)
    (hF : ∀ d, (∃ x, D x = d) →
      HasDualOn (fun z : {x // D x = d} => read z.val) (fun z => F z.val) c) :
    HasDualOn read F (g + c) := by
  classical
  set S : Finset Δ := Finset.univ.image D with hS
  have hmem : ∀ x, D x ∈ S := fun x => Finset.mem_image_of_mem D (Finset.mem_univ x)
  let D' : X → {d // d ∈ S} := fun x => ⟨D x, hmem x⟩
  have hD' : HasDualOn read D' g := hD.ofKer fun x y => by simp [D', Subtype.ext_iff]
  have hjoint := hD'.descriptorCompose (T := F) (c := c) fun d => by
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp d.2
    have h := (hF d.val ⟨x, hx⟩).comap
      (fun z : Fiber D' d => (⟨z.val, congrArg Subtype.val z.2⟩ : {x // D x = d.val}))
    exact h
  exact hasDualOn_toBool hjoint F fun x y hxy => (Prod.mk.inj hxy).2

/-! ## One coordinate -/

/-- **Reading one coordinate costs `2`**, whatever the value map. -/
theorem hasDualOn_coord [DecidableEq ι] [DecidableEq X] [Fintype σ] (read : X → ι → σ) (i₀ : ι) {O : Type} [DecidableEq O]
    (m : σ → O) : HasDualOn read (fun x => m (read x i₀)) 2 :=
  (hasDual_ofCoord i₀ m).restrictToOn read

end

end CutQueryComplexity.Quantum.WeightedGlobalMinCut
