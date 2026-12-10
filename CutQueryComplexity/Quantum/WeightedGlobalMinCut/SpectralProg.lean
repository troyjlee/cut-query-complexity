import CutQueryComplexity.Quantum.WeightedGlobalMinCut.SpectralLayer
import CutQueryComplexity.Quantum.WeightedGlobalMinCut.SpectralGrid
import CutQueryComplexity.Model.Prog

set_option autoImplicit false

/-! # The product program of the spectral phase (plan, step 6)

A deterministic product-query program (`Prog`) for one layer, given the grid matrix `Ω`:

* two products give the residual degrees `d` (`degEst`);
* for every test column `ω_c`, exact power iteration: `applyB` computes `B x` for a dyadic vector
  `x` by products on the bits of the numerators of `J₀ x` (`weighted_sum_bits`): for each bit `β`
  four products, the positive and negative parts on each side of the layer;
  `powerSteps` applies `B` `t` times and `colProg` returns `(B^t ω_c, B^{t+1} ω_c)`;
* the output is the estimator `spEstimate` of every residual cut, computed from the degrees and
  the pairs `(Y_c, (BY)_c)` alone.

Every step makes a fixed number of products, so the program makes exactly `specBudget` products on
every answer function (`cost_specProg`). The honest-run analysis is in `Spectral.lean`.
-/

open scoped RealInnerProductSpace
open CutQueryComplexity.StarContraction2022.Quantum

namespace CutQueryComplexity.Quantum.WeightedGlobalMinCut

noncomputable section

/-! ## Binary expansions -/

/-- Binary expansion of a natural number below `2^b`. -/
theorem nat_eq_sum_testBit : ∀ (b n : ℕ), n < 2 ^ b →
    (n : ℤ) = ∑ β ∈ Finset.range b, 2 ^ β * (if n.testBit β then 1 else 0)
  | 0, n, h => by simp at h; simp [h]
  | b + 1, n, h => by
      rw [Finset.sum_range_succ']
      have hdiv : n / 2 < 2 ^ b := by rw [pow_succ] at h; omega
      have ih := nat_eq_sum_testBit b (n / 2) hdiv
      have hshift : ∀ β, n.testBit (β + 1) = (n / 2).testBit β := fun β => by
        rw [Nat.testBit_succ]
      simp only [hshift, pow_succ]
      have h0 : (if n.testBit 0 then (1 : ℤ) else 0) = (n % 2 : ℕ) := by
        rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
        · have : n.testBit 0 = false := by
            rw [Nat.testBit_zero]; simp [h2]
          simp [this, h2]
        · have : n.testBit 0 = true := by
            rw [Nat.testBit_zero]; simp [h2]
          simp [this, h2]
      rw [pow_zero, one_mul, h0]
      have : ∑ β ∈ Finset.range b, 2 ^ β * 2 * (if (n / 2).testBit β then (1 : ℤ) else 0) =
          2 * ∑ β ∈ Finset.range b, 2 ^ β * (if (n / 2).testBit β then (1 : ℤ) else 0) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ => by ring
      rw [this, ← ih]
      have := Nat.div_add_mod n 2
      omega

/-- **Weighted sums from Boolean sums**: for integers `N_j` with `|N_j| < 2^b`,
`Σ_j w_j N_j = Σ_{β<b} 2^β (Σ_{N_j > 0, bit β of |N_j|} w_j − Σ_{N_j < 0, bit β of |N_j|} w_j)`. -/
theorem weighted_sum_bits {ι : Type*} (s : Finset ι) (w : ι → ℤ) (N : ι → ℤ) (b : ℕ)
    (hN : ∀ j ∈ s, N j < 2 ^ b ∧ -(2 ^ b) < N j) :
    ∑ j ∈ s, w j * N j = ∑ β ∈ Finset.range b, 2 ^ β *
      ((∑ j ∈ s.filter (fun j => 0 < N j ∧ (N j).natAbs.testBit β), w j) -
        ∑ j ∈ s.filter (fun j => N j < 0 ∧ (N j).natAbs.testBit β), w j) := by
  have hexp : ∀ j ∈ s, N j = (if 0 ≤ N j then 1 else -1) *
      ∑ β ∈ Finset.range b, 2 ^ β * (if (N j).natAbs.testBit β then 1 else 0) := by
    intro j hj
    have hlt : (N j).natAbs < 2 ^ b := by
      have h := hN j hj
      have : ((N j).natAbs : ℤ) < 2 ^ b := by
        rw [Int.natCast_natAbs]; exact abs_lt.mpr ⟨by linarith [h.2], h.1⟩
      exact_mod_cast this
    rw [← nat_eq_sum_testBit b _ hlt]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · push Not at h; simp [abs_of_neg h]
  calc ∑ j ∈ s, w j * N j
      = ∑ j ∈ s, ∑ β ∈ Finset.range b, 2 ^ β * (w j * ((if 0 ≤ N j then 1 else -1) *
          (if (N j).natAbs.testBit β then 1 else 0))) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have h : w j * N j = w j * ((if 0 ≤ N j then 1 else -1) *
            ∑ β ∈ Finset.range b, 2 ^ β * (if (N j).natAbs.testBit β then 1 else 0)) :=
          congrArg (fun x => w j * x) (hexp j hj)
        rw [h, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun β _ => by ring
    _ = ∑ β ∈ Finset.range b, 2 ^ β * ∑ j ∈ s, (w j * ((if 0 ≤ N j then 1 else -1) *
          (if (N j).natAbs.testBit β then 1 else 0))) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun β _ => by rw [Finset.mul_sum]
    _ = _ := by
        refine Finset.sum_congr rfl fun β _ => ?_
        congr 1
        rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hpos : 0 < N j
        · have h1 : 0 ≤ N j := hpos.le
          have h2 : ¬ N j < 0 := by omega
          by_cases hb : (N j).natAbs.testBit β <;> simp [hpos, h1, h2, hb]
        · by_cases hz : N j = 0
          · simp [hz]
          · have h2 : N j < 0 := by omega
            have h1 : ¬ 0 ≤ N j := by omega
            by_cases hb : (N j).natAbs.testBit β <;> simp [hpos, h1, h2, hb]


/-! ## Lists of programs -/

section ProgList

variable {I A α β : Type}

/-- Run a program for every element of a list, in order. -/
def progMapList (f : α → Prog I A β) : List α → Prog I A (List β)
  | [] => Prog.pure []
  | a :: l => (f a).bind fun b => (progMapList f l).map (b :: ·)

theorem eval_progMapList (f : α → Prog I A β) (read : I → A) :
    ∀ l : List α, (progMapList f l).eval read = l.map fun a => (f a).eval read
  | [] => rfl
  | a :: l => by
      simp only [progMapList, Prog.eval_bind, Prog.eval_map, eval_progMapList f read l,
        List.map_cons]

theorem cost_progMapList (f : α → Prog I A β) (read : I → A) :
    ∀ l : List α, (progMapList f l).cost read = (l.map fun a => (f a).cost read).sum
  | [] => rfl
  | a :: l => by
      simp only [progMapList, Prog.cost_bind, Prog.cost_map, cost_progMapList f read l,
        List.map_cons, List.sum_cons]

end ProgList

/-! ## Parameters -/

/-- The number of power iterations: `2^t ≥ 2^8 · 2^κ · 2^σ · n³ · ℓ²` for the grid `K = 2^κ` and
`ℓ = spCols n k` columns. -/
def spIters (n W k κ : ℕ) : ℕ :=
  κ + spSigma n W + 3 * Nat.clog 2 n + 2 * Nat.clog 2 (spCols n k) + 8

/-- The numerator bits at power step `s`: numerators of `J₀ x` are below
`2^κ n 2^{(2s+1)σ} ≤ 2^{spBits − 1}`. -/
def spBits (n W κ s : ℕ) : ℕ := κ + Nat.clog 2 n + (2 * s + 1) * spSigma n W + 1

/-- The products of one test column: `4 b_s` for each of the `t + 1` applications of `B`. -/
def colCost (n W k κ : ℕ) : ℕ :=
  ∑ s ∈ Finset.range (spIters n W k κ + 1), 4 * spBits n W κ s

/-- **The budget of the spectral phase**: two degree products and `ℓ` columns. -/
def specBudget (n W k κ : ℕ) : ℕ := 2 + spCols n k * colCost n W k κ

/-! ## The program -/

section Program

variable {n W : ℕ} (side : Fin n → Bool) (H₀ : Fin n → Fin n → ℕ)

/-- The rows `I` of a layer. -/
def rowsOf (side : Fin n → Bool) : Finset (Fin n) := Finset.univ.filter fun i => side i = false

/-- The residual degrees read from the two degree products. -/
def degEst (aJ aI : ProductAnswer n W) (u : Fin n) : ℝ :=
  if side u = false then ((aJ u : ℕ) : ℝ) - ∑ j ∈ cols side, (H₀ u j : ℝ)
  else ((aI u : ℕ) : ℝ) - ∑ i ∈ rowsOf side, (H₀ i u : ℝ)

/-- The integer numerator of `x · 2^e` (exact on dyadic inputs). -/
def numer (e : ℕ) (x : ℝ) : ℤ := ⌊x * 2 ^ e⌋

/-- The four bit sets of bit `β` of the numerators `N`: positive and negative parts, on `J` (read
by the rows) and on `I` (read by the columns). -/
def bitSet (N : Fin n → ℤ) (β : ℕ) (j : Fin 4) : Finset (Fin n) :=
  match j with
  | 0 => (cols side).filter fun v => 0 < N v ∧ (N v).natAbs.testBit β
  | 1 => (cols side).filter fun v => N v < 0 ∧ (N v).natAbs.testBit β
  | 2 => (rowsOf side).filter fun v => 0 < N v ∧ (N v).natAbs.testBit β
  | 3 => (rowsOf side).filter fun v => N v < 0 ∧ (N v).natAbs.testBit β

/-- The four products of one bit. -/
def bitProg (N : Fin n → ℤ) (β : ℕ) :
    Prog (Finset (Fin n)) (ProductAnswer n W) (ℕ × (Fin 4 → ProductAnswer n W)) :=
  (Prog.ask (bitSet side N β 0)).bind fun a0 =>
  (Prog.ask (bitSet side N β 1)).bind fun a1 =>
  (Prog.ask (bitSet side N β 2)).bind fun a2 =>
  (Prog.ask (bitSet side N β 3)).bind fun a3 =>
  Prog.pure (β, fun j => match j with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3)

/-- `A N` for the integer vector `N` with `|N| < 2^b`, rebuilt from the bit answers. -/
def anFromBits (res : List (ℕ × (Fin 4 → ProductAnswer n W))) (u : Fin n) : ℤ :=
  (res.map fun r => 2 ^ r.1 * (if side u = false then
      ((r.2 0 u : ℕ) : ℤ) - ((r.2 1 u : ℕ) : ℤ) else ((r.2 2 u : ℕ) : ℤ) - ((r.2 3 u : ℕ) : ℤ))).sum

/-- **One application of `B = P − J₀ L J₀`** at power step `s`, by `4 b_s` products. -/
def applyB (σ b e : ℕ) (d : Fin n → ℝ) (x : Fin n → ℝ) :
    Prog (Finset (Fin n)) (ProductAnswer n W) (Fin n → ℝ) :=
  let y : Fin n → ℝ := fun v => jz σ (d v) * x v
  let N : Fin n → ℤ := fun v => numer e (y v)
  (progMapList (bitProg side N) (List.range b)).map fun res v =>
    let arN : ℤ := anFromBits side res v - (if side v = false then
      ∑ j ∈ cols side, (H₀ v j : ℤ) * N j else ∑ i ∈ rowsOf side, (H₀ i v : ℤ) * N i)
    (if 0 < d v then x v else 0) - jz σ (d v) * (d v * y v - (arN : ℝ) / 2 ^ e)

/-- `t` applications of `B`, from power step `s` on. -/
def powerSteps (n W k κ : ℕ) (side : Fin n → Bool) (H₀ : Fin n → Fin n → ℕ) (d : Fin n → ℝ) :
    ℕ → ℕ → (Fin n → ℝ) → Prog (Finset (Fin n)) (ProductAnswer n W) (Fin n → ℝ)
  | _, 0, x => Prog.pure x
  | s, m + 1, x =>
      (applyB side H₀ (spSigma n W) (spBits n W κ s) ((2 * s + 1) * spSigma n W) d x).bind
        (powerSteps n W k κ side H₀ d (s + 1) m)

/-- One test column: `(B^t ω, B^{t+1} ω)`. -/
def colProg (n W k κ : ℕ) (side : Fin n → Bool) (H₀ : Fin n → Fin n → ℕ) (d : Fin n → ℝ)
    (ω : Fin n → ℝ) :
    Prog (Finset (Fin n)) (ProductAnswer n W) ((Fin n → ℝ) × (Fin n → ℝ)) :=
  (powerSteps n W k κ side H₀ d 0 (spIters n W k κ) ω).bind fun y =>
    (applyB side H₀ (spSigma n W) (spBits n W κ (spIters n W k κ))
      ((2 * spIters n W k κ + 1) * spSigma n W) d y).map fun z => (y, z)

/-- **The estimate of every residual cut** from the degrees and the pairs `(Y_c, (BY)_c)`:
`‖z‖² − 2⟨z, w⟩ + ⟨E z, w⟩` with `E` the projection onto the span of the `Y_c`, and
`w = Σ c_c (BY)_c` for any coefficients with `Σ c_c Y_c = E z` (on honest runs `w = B E z`). -/
def spEstimate (σ : ℕ) {ℓ : ℕ} (d : Fin n → ℝ) (Y Z : Fin ℓ → Fin n → ℝ)
    (X : Finset (Fin n)) : ℝ :=
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    Submodule.span ℝ (Set.range fun c => WithLp.toLp 2 (Y c))
  let z := zvec σ d X
  let Ez := K.starProjection z
  let coef : Fin ℓ → ℝ := Classical.choose
    ((Submodule.mem_span_range_iff_exists_fun ℝ).mp (Submodule.starProjection_apply_mem K z))
  let w : EuclideanSpace ℝ (Fin n) := ∑ c, coef c • WithLp.toLp 2 (Z c)
  ‖z‖ ^ 2 - 2 * ⟪z, w⟫ + ⟪Ez, w⟫

/-- The grid column `c` as a real vector. -/
def gridCol {ℓ K : ℕ} (Ω : Fin ℓ → Fin n → Fin K) (c : Fin ℓ) : Fin n → ℝ :=
  fun i => ((Ω c i : ℕ) : ℝ)

/-- **The spectral program** for the grid matrix `Ω`. -/
def specProg (n W k κ : ℕ) (side : Fin n → Bool) (H₀ : Fin n → Fin n → ℕ)
    (Ω : Fin (spCols n k) → Fin n → Fin (2 ^ κ)) :
    Prog (Finset (Fin n)) (ProductAnswer n W) (Finset (Fin n) → ℝ) :=
  (Prog.ask (cols side)).bind fun aJ =>
  (Prog.ask (rowsOf side)).bind fun aI =>
    (progMapList (fun c => colProg n W k κ side H₀ (degEst side H₀ aJ aI) (gridCol Ω c))
      (List.finRange (spCols n k))).map fun res =>
        spEstimate (ℓ := spCols n k) (spSigma n W) (degEst side H₀ aJ aI)
          (fun c => (res.getD c.val (0, 0)).1) (fun c => (res.getD c.val (0, 0)).2)

end Program

/-! ## The exact cost -/

section Cost

variable {n W : ℕ} (side : Fin n → Bool) (H₀ : Fin n → Fin n → ℕ)
  (read : Finset (Fin n) → ProductAnswer n W)

theorem cost_bitProg (N : Fin n → ℤ) (β : ℕ) : (bitProg (W := W) side N β).cost read = 4 := by
  simp [bitProg]

theorem cost_applyB (σ b e : ℕ) (d x : Fin n → ℝ) :
    (applyB (W := W) side H₀ σ b e d x).cost read = 4 * b := by
  simp only [applyB, Prog.cost_map, cost_progMapList, cost_bitProg, List.map_const',
    List.sum_replicate, List.length_range, smul_eq_mul]
  ring

theorem cost_powerSteps (k κ : ℕ) (d : Fin n → ℝ) :
    ∀ m s x, (powerSteps n W k κ side H₀ d s m x).cost read =
      ∑ i ∈ Finset.range m, 4 * spBits n W κ (s + i)
  | 0, s, x => by simp [powerSteps]
  | m + 1, s, x => by
      rw [powerSteps, Prog.cost_bind, cost_applyB, cost_powerSteps k κ d m, Finset.sum_range_succ']
      simp only [add_zero]
      rw [add_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring_nf

theorem cost_colProg (k κ : ℕ) (d ω : Fin n → ℝ) :
    (colProg n W k κ side H₀ d ω).cost read = colCost n W k κ := by
  rw [colProg, Prog.cost_bind, Prog.cost_map, cost_applyB, cost_powerSteps, colCost,
    Finset.sum_range_succ]
  simp

/-- **The spectral program makes exactly `specBudget` products on every answer function.** -/
theorem cost_specProg (k κ : ℕ) (Ω : Fin (spCols n k) → Fin n → Fin (2 ^ κ)) :
    (specProg n W k κ side H₀ Ω).cost read = specBudget n W k κ := by
  simp only [specProg, Prog.cost_bind, Prog.cost_ask, Prog.cost_map, cost_progMapList,
    cost_colProg, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul, specBudget]
  ring

end Cost

end

end CutQueryComplexity.Quantum.WeightedGlobalMinCut
