import CutQueryComplexity.Quantum.WeightedGlobalMinCut.Spectral
import CutQueryComplexity.Quantum.WeightedGlobalMinCut.Layers
import CutQueryComplexity.Quantum.WeightedGlobalMinCut.Basic

set_option autoImplicit false

/-! # The approximate graph from the layers (plan, step 5, assembly)

* `layerCut side a X`: the cut of the layer `I × J` of the weights `a`;
  `layerCut_split`: `c_ℓ = (cut of H₀ on I × J) + residCut`;
  `sum_layerCut`: summed over a layer family, every crossing pair `(u, v)` counts
  `sepCount u v` times; `layers_approx`: with `1000 |2 s_uv − m| ≤ m`, the rescaled sum
  `(2/m) Σ_ℓ c_ℓ(X)` is within `c_G(X)/1000` of `c_G(X)`.
* `Feasible F H`: `|F(S) − c_H(S)| ≤ (c_H(S) + 1)/200` for every shore; `searchH F` picks a
  feasible capacity graph (the zero graph if there is none); `approx_of_feasible`: two feasible
  graphs approximate each other in the sense of `ApproximatesCuts` (integrality).
* `approxTree n W`: for each of the `m = layerCount n` layers, the hashing phase and then the
  spectral phase; the layer estimates are accumulated by `RTree.iterate`, rescaled by `2/m`, and
  `searchH` turns the estimate into a capacity graph. **`approxTree_spec`**: for every `G`, the
  output approximates `G` except with probability at most `1/100`.
-/

open scoped ENNReal
open CutQueryComplexity.StarContraction2022.Quantum
open CutQueryComplexity.Probability

namespace CutQueryComplexity.Quantum.WeightedGlobalMinCut

noncomputable section

/-! ## Layer cuts -/

section LayerCut

variable {n : ℕ}

/-- The cut of the layer `I × J` (`I = {side = false}`, `J = {side = true}`) of the weights `a`. -/
def layerCut (side : Fin n → Bool) (a : Fin n → Fin n → ℝ) (X : Finset (Fin n)) : ℝ :=
  ∑ i, ∑ j, if side i = false ∧ side j = true ∧ ((i ∈ X ∧ j ∉ X) ∨ (i ∉ X ∧ j ∈ X)) then a i j
    else 0

theorem layerCut_nonneg (side : Fin n → Bool) {a : Fin n → Fin n → ℝ} (ha : ∀ i j, 0 ≤ a i j)
    (X : Finset (Fin n)) : 0 ≤ layerCut side a X :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> simp [ha]

theorem residCut_eq_layerCut {W : ℕ} (side : Fin n → Bool) (G : CapacityGraph (Fin n) W)
    (H₀ : Fin n → Fin n → ℕ) (X : Finset (Fin n)) :
    residCut side G H₀ X = layerCut side (fun i j => (resid G H₀ i j : ℝ)) X := rfl

/-- **The layer cut splits into the part of `H₀` and the residual cut.** -/
theorem layerCut_split {W : ℕ} (side : Fin n → Bool) (G : CapacityGraph (Fin n) W)
    (H₀ : Fin n → Fin n → ℕ) (X : Finset (Fin n)) :
    layerCut side (fun i j => ((G.w i j : ℕ) : ℝ)) X =
      layerCut side (fun i j => (H₀ i j : ℝ)) X + residCut side G H₀ X := by
  unfold layerCut residCut
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · simp [resid]
  · simp

/-- Membership sums as sums with indicator. -/
theorem sum_mem_eq {α : Type} [Fintype α] [DecidableEq α] (X : Finset α) (f : α → ℝ) :
    ∑ u ∈ X, f u = ∑ u, if u ∈ X then f u else 0 := by
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- **The layer cut as a sum over crossing pairs.** -/
theorem layerCut_eq_sep (side : Fin n → Bool) {a : Fin n → Fin n → ℝ}
    (ha : ∀ i j, a i j = a j i) (X : Finset (Fin n)) :
    layerCut side a X = ∑ u ∈ X, ∑ v ∈ Xᶜ, if side u ≠ side v then a u v else 0 := by
  have h1 : ∀ i j, (if side i = false ∧ side j = true ∧ ((i ∈ X ∧ j ∉ X) ∨ (i ∉ X ∧ j ∈ X))
      then a i j else 0) =
      (if i ∈ X ∧ j ∉ X then (if side i = false ∧ side j = true then a i j else 0) else 0) +
      (if j ∈ X ∧ i ∉ X then (if side i = false ∧ side j = true then a i j else 0) else 0) := by
    intro i j
    by_cases hi : i ∈ X <;> by_cases hj : j ∈ X <;> simp [hi, hj]
  have h2 : ∑ i, ∑ j, (if j ∈ X ∧ i ∉ X then
      (if side i = false ∧ side j = true then a i j else 0) else 0) =
      ∑ u, ∑ v, (if u ∈ X ∧ v ∉ X then
        (if side u = true ∧ side v = false then a u v else 0) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [ha v u]
    simp only [and_comm (a := side v = false)]
  unfold layerCut
  simp only [h1, Finset.sum_add_distrib]
  rw [h2, ← Finset.sum_add_distrib, sum_mem_eq X]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_add_distrib]
  by_cases hu : u ∈ X
  · rw [ite_eq_left hu, sum_mem_eq Xᶜ]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ X
    · simp [hu, hv]
    · simp only [hu, hv, not_false_eq_true, and_self, ite_true, Finset.mem_compl]
      rcases hsu : side u <;> rcases hsv : side v <;> simp
  · simp [hu]

/-- **Summed over a layer family, every crossing pair counts `sepCount` times.** -/
theorem sum_layerCut {m : ℕ} (side : Fin m → Fin n → Bool) {a : Fin n → Fin n → ℝ}
    (ha : ∀ i j, a i j = a j i) (X : Finset (Fin n)) :
    ∑ ℓ, layerCut (side ℓ) a X = ∑ u ∈ X, ∑ v ∈ Xᶜ, (sepCount side u v : ℝ) * a u v := by
  simp only [layerCut_eq_sep _ ha]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

/-- **The rescaled layer sum approximates the cut.** -/
theorem layers_approx {m : ℕ} (hm : 0 < m) (side : Fin m → Fin n → Bool)
    (hsep : ∀ u v, u ≠ v → 1000 * |2 * (sepCount side u v : ℤ) - m| ≤ m)
    {a : Fin n → Fin n → ℝ} (ha : ∀ i j, a i j = a j i) (hpos : ∀ i j, 0 ≤ a i j)
    (X : Finset (Fin n)) :
    |2 / m * ∑ ℓ, layerCut (side ℓ) a X - ∑ u ∈ X, ∑ v ∈ Xᶜ, a u v| ≤
      (∑ u ∈ X, ∑ v ∈ Xᶜ, a u v) / 1000 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [sum_layerCut side ha]
  have he : 2 / (m : ℝ) * ∑ u ∈ X, ∑ v ∈ Xᶜ, (sepCount side u v : ℝ) * a u v -
      ∑ u ∈ X, ∑ v ∈ Xᶜ, a u v =
      ∑ u ∈ X, ∑ v ∈ Xᶜ, (2 / m * sepCount side u v - 1) * a u v := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [he, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u hu => ?_)
  rw [Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v hv => ?_)
  have huv : u ≠ v := by
    rintro rfl
    exact (Finset.mem_compl.mp hv) hu
  have h := hsep u v huv
  have h' : ((1000 * |2 * (sepCount side u v : ℤ) - m| : ℤ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
  push_cast at h'
  have hfac : |2 / (m : ℝ) * sepCount side u v - 1| ≤ 1 / 1000 := by
    have : 2 / (m : ℝ) * sepCount side u v - 1 = (2 * sepCount side u v - m) / m := by
      field_simp
    rw [this, abs_div, abs_of_pos hm', div_le_iff₀ hm']
    linarith
  rw [abs_mul, abs_of_nonneg (hpos u v)]
  calc |2 / (m : ℝ) * sepCount side u v - 1| * a u v ≤ 1 / 1000 * a u v :=
        mul_le_mul_of_nonneg_right hfac (hpos u v)
    _ = a u v / 1000 := by ring

end LayerCut

/-! ## The search for a capacity graph -/

section Search

variable {n W : ℕ}

/-- `H` is consistent with the estimate `F` on every shore. -/
def Feasible (F : Finset (Fin n) → ℝ) (H : CapacityGraph (Fin n) W) : Prop :=
  ∀ S, |F S - (H.cut S : ℝ)| ≤ ((H.cut S : ℝ) + 1) / 200

/-- The zero capacity graph. -/
def zeroCap : CapacityGraph (Fin n) W := ⟨fun _ _ => 0, fun _ _ => rfl, fun _ => rfl⟩

open Classical in
/-- **The search**: a feasible capacity graph, or the zero graph if there is none. -/
def searchH (F : Finset (Fin n) → ℝ) : CapacityGraph (Fin n) W :=
  if h : ∃ H : CapacityGraph (Fin n) W, Feasible F H then h.choose else zeroCap

/-- **Two graphs consistent with one estimate approximate each other** (integrality). -/
theorem approx_of_feasible {F : Finset (Fin n) → ℝ} {G H : CapacityGraph (Fin n) W}
    (hG : Feasible F G) (hH : Feasible F H) : ApproximatesCuts G.toWeighted H.toWeighted := by
  intro S
  rw [CapacityGraph.toWeighted_cut, CapacityGraph.toWeighted_cut]
  have h1 := abs_le.mp (hG S)
  have h2 := abs_le.mp (hH S)
  have hg0 : (0 : ℝ) ≤ G.cut S := Nat.cast_nonneg _
  have hh0 : (0 : ℝ) ≤ H.cut S := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos (G.cut S) with hg | hg
  · have hh : H.cut S = 0 := by
      have : (H.cut S : ℝ) < 1 := by rw [hg] at h1; push_cast at h1; linarith
      exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast this)
    rw [hg, hh]; simp
  rcases Nat.eq_zero_or_pos (H.cut S) with hh | hh
  · have : (G.cut S : ℝ) < 1 := by rw [hh] at h2; push_cast at h2; linarith
    exact absurd (by exact_mod_cast this : G.cut S < 1) (by omega)
  have hg1 : (1 : ℝ) ≤ G.cut S := by exact_mod_cast hg
  have hh1 : (1 : ℝ) ≤ H.cut S := by exact_mod_cast hh
  constructor <;> linarith

theorem searchH_approx {F : Finset (Fin n) → ℝ} {G : CapacityGraph (Fin n) W}
    (hG : Feasible F G) : ApproximatesCuts G.toWeighted (searchH (W := W) F).toWeighted := by
  have hex : ∃ H : CapacityGraph (Fin n) W, Feasible F H := ⟨G, hG⟩
  have hs : searchH (W := W) F = hex.choose := by
    unfold searchH; rw [dite_eq_left hex]
  rw [hs]
  exact approx_of_feasible hG hex.choose_spec

/-- The weights of `G` as reals. -/
def capW (G : CapacityGraph (Fin n) W) (i j : Fin n) : ℝ := ((G.w i j : ℕ) : ℝ)

theorem capW_symm (G : CapacityGraph (Fin n) W) (i j : Fin n) : capW G i j = capW G j i := by
  simp [capW, G.symm i j]

theorem cut_eq_capW (G : CapacityGraph (Fin n) W) (S : Finset (Fin n)) :
    (G.cut S : ℝ) = ∑ u ∈ S, ∑ v ∈ Sᶜ, capW G u v := by
  simp [CapacityGraph.cut, capW]

/-- **Layer estimates within `(c_ℓ + 1)/1000` give a feasible rescaled estimate.** -/
theorem feasible_of_est {m : ℕ} (hm : 0 < m) (side : Fin m → Fin n → Bool)
    (hsep : ∀ u v, u ≠ v → 1000 * |2 * (sepCount side u v : ℤ) - m| ≤ m)
    (G : CapacityGraph (Fin n) W) (acc : Finset (Fin n) → ℝ)
    (hacc : ∀ X, |acc X - ∑ ℓ, layerCut (side ℓ) (capW G) X| ≤
      ∑ ℓ, (layerCut (side ℓ) (capW G) X + 1) / 1000) :
    Feasible (fun X => 2 / m * acc X) G := by
  intro S
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set L := ∑ ℓ, layerCut (side ℓ) (capW G) S with hL
  have hc := layers_approx hm side hsep (capW_symm G) (fun i j => Nat.cast_nonneg _) S
  rw [← cut_eq_capW] at hc
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun ℓ _ =>
    layerCut_nonneg _ (fun i j => Nat.cast_nonneg _) S
  have hc0 : (0 : ℝ) ≤ G.cut S := Nat.cast_nonneg _
  have hsum : ∑ ℓ : Fin m, (layerCut (side ℓ) (capW G) S + 1) / 1000 = (L + m) / 1000 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    simp [hL]
  have h1 := hacc S
  rw [hsum] at h1
  have h2 : |2 / (m : ℝ) * acc S - 2 / m * L| ≤ 2 / m * ((L + m) / 1000) := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : 2 / (m : ℝ) * ((L + m) / 1000) = (2 / m * L + 2) / 1000 := by
    field_simp
  rw [h3] at h2
  have h4 := abs_le.mp hc
  have h5 := abs_le.mp h2
  rw [abs_le]
  constructor <;> nlinarith

theorem layerCut_capW_split (side : Fin n → Bool) (G : CapacityGraph (Fin n) W)
    (H₀ : Fin n → Fin n → ℕ) (X : Finset (Fin n)) :
    layerCut side (capW G) X = layerCut side (fun i j => (H₀ i j : ℝ)) X + residCut side G H₀ X :=
  layerCut_split side G H₀ X

end Search

/-! ## The tree -/

section Tree

variable (n W : ℕ)

/-- Buckets per row: `⌊√n⌋ + 1`. -/
def apxK : ℕ := Nat.sqrt n + 1

/-- Hashes per pass: the hashing phase of one layer fails with probability `≤ 1/(200 m)`. -/
def apxT : ℕ := Nat.clog 2 (200 * layerCount n * hashPasses n W * n ^ 2) + 1

/-- Grid exponent: the spectral phase of one layer fails with probability `≤ 1/(200 m)`. -/
def apxKappa : ℕ := Nat.clog 2 (200 * layerCount n * n * spCols n (apxK n))

/-- The layer family of `exists_layers`. -/
def apxSide : Fin (layerCount n) → Fin n → Bool := (exists_layers n).choose

/-- Layer `i` (the empty bipartition beyond the family). -/
def layerSide (i : ℕ) : Fin n → Bool :=
  if h : i < layerCount n then apxSide n ⟨i, h⟩ else fun _ => false

/-- Products per layer. -/
abbrev layerBudget : ℕ :=
  hashPasses n W * (apxT n W * apxK n + 1) + specBudget n W (apxK n) (apxKappa n)

/-- **One layer**: the hashing phase, then the spectral phase on its output; the estimate of the
layer cut is the cut of `H₀` on `I × J` plus the spectral estimate of the residual cut. -/
def layerTree (i : ℕ) : PTree n W (Finset (Fin n) → ℝ) (layerBudget n W) :=
  (hashPhase n W (layerSide n i) (apxK n) (apxT n W)).bind fun H₀ =>
    (spectralPhase n W (layerSide n i) (apxK n) (apxKappa n) H₀).map fun f X =>
      layerCut (layerSide n i) (fun a b => (H₀ a b : ℝ)) X + f X

/-- One step of the accumulation: the next layer's estimate is added. -/
def apxStep (s : ℕ × (Finset (Fin n) → ℝ)) : PTree n W (ℕ × (Finset (Fin n) → ℝ)) (layerBudget n W) :=
  (layerTree n W s.1).map fun e => (s.1 + 1, fun X => s.2 X + e X)

/-- The budget of the approximation: `m` layers. -/
abbrev approxBudget : ℕ := layerCount n * layerBudget n W

/-- **The approximation tree**: all layers, the rescaled sum `(2/m) Σ_ℓ e_ℓ`, and the search for a
consistent capacity graph. -/
def approxTree : PTree n W (CapacityGraph (Fin n) W) (approxBudget n W) :=
  (RTree.iterate (apxStep n W) (layerCount n) (0, fun _ => 0)).map fun s =>
    searchH (fun X => 2 / layerCount n * s.2 X)

end Tree

/-! ## The analysis -/

section Analysis

variable {n W : ℕ}

theorem apxK_pos (n : ℕ) : 1 ≤ apxK n := by unfold apxK; omega

theorem apxT_pos (n W : ℕ) : 1 ≤ apxT n W := by unfold apxT; omega

theorem layerCount_pos (n : ℕ) : 0 < layerCount n := by rw [layerCount_eq]; positivity

/-- **One layer fails with probability at most the hashing plus the spectral failure.** -/
theorem layerTree_spec (i : ℕ) (G : CapacityGraph (Fin n) W) :
    mass ((layerTree n W i).eval (productRead G)) (fun e => ¬ ∀ X,
        |e X - layerCut (layerSide n i) (capW G) X| ≤ (layerCut (layerSide n i) (capW G) X + 1) / 1000) ≤
      (hashPasses n W : ℝ≥0∞) * (n ^ 2 : ℝ≥0∞) / 2 ^ apxT n W +
        (n * spCols n (apxK n) : ℝ≥0∞) / 2 ^ apxKappa n := by
  rw [layerTree, RTree.eval_bind]
  refine mass_bind_le_add _ _ (fun H₀ => ¬ Spread (layerSide n i) (apxK n) G H₀) _
    (hashPhase_spec n W (apxK n) (apxT n W) (layerSide n i) (apxK_pos n) (apxT_pos n W) G)
    (fun H₀ hS => ?_)
  have hS' : Spread (layerSide n i) (apxK n) G H₀ := not_not.mp hS
  rw [RTree.eval_map, mass_map]
  refine (mass_mono _ ?_).trans
    (spectralPhase_spec n W (apxK n) (apxKappa n) (layerSide n i) H₀ (apxK_pos n) G hS')
  intro f hf hgood
  apply hf
  intro X
  have hg := hgood X
  have hsplit := layerCut_capW_split (layerSide n i) G H₀ X
  have h0 : 0 ≤ layerCut (layerSide n i) (fun a b => (H₀ a b : ℝ)) X :=
    layerCut_nonneg _ (fun a b => Nat.cast_nonneg _) X
  rw [hsplit]
  have he : layerCut (layerSide n i) (fun a b => (H₀ a b : ℝ)) X + f X -
      (layerCut (layerSide n i) (fun a b => (H₀ a b : ℝ)) X + residCut (layerSide n i) G H₀ X) =
      f X - residCut (layerSide n i) G H₀ X := by ring
  rw [he]
  refine hg.trans ?_
  linarith

/-- The accumulation invariant with `N` layers to go. -/
def AccInv (G : CapacityGraph (Fin n) W) (N : ℕ) (s : ℕ × (Finset (Fin n) → ℝ)) : Prop :=
  s.1 + N = layerCount n ∧ ∀ X, |s.2 X - ∑ ℓ ∈ Finset.range s.1, layerCut (layerSide n ℓ) (capW G) X| ≤
    ∑ ℓ ∈ Finset.range s.1, (layerCut (layerSide n ℓ) (capW G) X + 1) / 1000

theorem apxStep_spec (G : CapacityGraph (Fin n) W) (N : ℕ) (s : ℕ × (Finset (Fin n) → ℝ))
    (hs : AccInv G (N + 1) s) :
    mass ((apxStep n W s).eval (productRead G)) (fun s' => ¬ AccInv G N s') ≤
      (hashPasses n W : ℝ≥0∞) * (n ^ 2 : ℝ≥0∞) / 2 ^ apxT n W +
        (n * spCols n (apxK n) : ℝ≥0∞) / 2 ^ apxKappa n := by
  rw [apxStep, RTree.eval_map, mass_map]
  refine (mass_mono _ ?_).trans (layerTree_spec s.1 G)
  intro e he hgood
  apply he
  refine ⟨by have := hs.1; simp only at this ⊢; omega, fun X => ?_⟩
  have h1 := hs.2 X
  have h2 := hgood X
  simp only
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have e : s.2 X + e X - (∑ ℓ ∈ Finset.range s.1, layerCut (layerSide n ℓ) (capW G) X +
      layerCut (layerSide n s.1) (capW G) X) =
      (s.2 X - ∑ ℓ ∈ Finset.range s.1, layerCut (layerSide n ℓ) (capW G) X) +
        (e X - layerCut (layerSide n s.1) (capW G) X) := by ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- `a / b ≤ 1/c` from `a c ≤ b`, in `ℝ≥0∞`. -/
theorem enn_frac_le {a b c : ℕ} (hc : 0 < c) (h : a * c ≤ b) :
    (a : ℝ≥0∞) / (b : ℝ≥0∞) ≤ (c : ℝ≥0∞)⁻¹ := by
  rcases Nat.eq_zero_or_pos b with hb | hb
  · have ha : a = 0 := by
      subst hb
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · exact h0
      · exact absurd h (by have := Nat.mul_pos h0 hc; omega)
    simp [ha]
  · rw [ENNReal.div_le_iff (by exact_mod_cast hb.ne') (ENNReal.natCast_ne_top b),
      ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hc.ne')) (Or.inl (ENNReal.natCast_ne_top c))]
    exact_mod_cast h

theorem two_pow_apxT (n W : ℕ) :
    200 * layerCount n * hashPasses n W * n ^ 2 ≤ 2 ^ apxT n W := by
  have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) (200 * layerCount n * hashPasses n W * n ^ 2)
  have h2 : 2 ^ apxT n W = 2 ^ Nat.clog 2 (200 * layerCount n * hashPasses n W * n ^ 2) * 2 := by
    rw [apxT, pow_succ]
  rw [h2]
  omega

theorem two_pow_apxKappa (n : ℕ) :
    200 * layerCount n * n * spCols n (apxK n) ≤ 2 ^ apxKappa n :=
  Nat.le_pow_clog (by norm_num : 1 < 2) _

theorem hash_fail_le (n W : ℕ) :
    (hashPasses n W : ℝ≥0∞) * (n ^ 2 : ℝ≥0∞) / 2 ^ apxT n W ≤ (200 * (layerCount n : ℝ≥0∞))⁻¹ := by
  have hc : 0 < 200 * layerCount n := Nat.mul_pos (by norm_num) (layerCount_pos n)
  have hle : hashPasses n W * n ^ 2 * (200 * layerCount n) ≤ 2 ^ apxT n W := by
    have := two_pow_apxT n W
    calc hashPasses n W * n ^ 2 * (200 * layerCount n) =
        200 * layerCount n * hashPasses n W * n ^ 2 := by ring
      _ ≤ _ := this
  have h := enn_frac_le hc hle
  push_cast at h
  exact h

theorem spec_fail_le (n : ℕ) :
    (n * spCols n (apxK n) : ℝ≥0∞) / 2 ^ apxKappa n ≤ (200 * (layerCount n : ℝ≥0∞))⁻¹ := by
  have hc : 0 < 200 * layerCount n := Nat.mul_pos (by norm_num) (layerCount_pos n)
  have hle : n * spCols n (apxK n) * (200 * layerCount n) ≤ 2 ^ apxKappa n := by
    have := two_pow_apxKappa n
    calc n * spCols n (apxK n) * (200 * layerCount n) =
        200 * layerCount n * n * spCols n (apxK n) := by ring
      _ ≤ _ := this
  have h := enn_frac_le hc hle
  push_cast at h
  exact h

theorem total_fail_le (n W : ℕ) :
    (layerCount n : ℝ≥0∞) * ((hashPasses n W : ℝ≥0∞) * (n ^ 2 : ℝ≥0∞) / 2 ^ apxT n W +
      (n * spCols n (apxK n) : ℝ≥0∞) / 2 ^ apxKappa n) ≤ 1 / 100 := by
  have hm := layerCount_pos n
  have hx : (layerCount n : ℝ≥0∞) * (200 * (layerCount n : ℝ≥0∞))⁻¹ = (200 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_comm (200 : ℝ≥0∞)⁻¹,
      ← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast hm.ne') (ENNReal.natCast_ne_top _),
      one_mul]
  calc (layerCount n : ℝ≥0∞) * ((hashPasses n W : ℝ≥0∞) * (n ^ 2 : ℝ≥0∞) / 2 ^ apxT n W +
        (n * spCols n (apxK n) : ℝ≥0∞) / 2 ^ apxKappa n)
      ≤ (layerCount n : ℝ≥0∞) * ((200 * (layerCount n : ℝ≥0∞))⁻¹ +
          (200 * (layerCount n : ℝ≥0∞))⁻¹) := by
        gcongr
        · exact hash_fail_le n W
        · exact spec_fail_le n
    _ = (200 : ℝ≥0∞)⁻¹ + (200 : ℝ≥0∞)⁻¹ := by rw [mul_add, hx]
    _ = 1 / 100 := by
        rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)]
        rw [ENNReal.toReal_add (by simp) (by simp)]
        norm_num

/-- **The approximation tree approximates every graph except with probability `1/100`.** For
every `G : CapacityGraph (Fin n) W`, with the honest product oracle, the probability over the
tree's own random choices that its output `H` fails `ApproximatesCuts G.toWeighted H.toWeighted`
is at most `1/100`. -/
theorem approxTree_spec (n W : ℕ) (G : CapacityGraph (Fin n) W) :
    mass ((approxTree n W).eval (productRead G))
      (fun H => ¬ ApproximatesCuts G.toWeighted H.toWeighted) ≤ 1 / 100 := by
  have hm := layerCount_pos n
  rw [approxTree, RTree.eval_map, mass_map]
  have hfin : ∀ s, AccInv G 0 s →
      ApproximatesCuts G.toWeighted (searchH (W := W) fun X => 2 / layerCount n * s.2 X).toWeighted := by
    intro s hs
    have h1 : s.1 = layerCount n := by have := hs.1; omega
    apply searchH_approx
    refine feasible_of_est hm (apxSide n) (exists_layers n).choose_spec G s.2 fun X => ?_
    have h := hs.2 X
    rw [h1] at h
    have hconv : ∀ f : (Fin n → Bool) → ℝ, ∑ ℓ ∈ Finset.range (layerCount n), f (layerSide n ℓ) =
        ∑ ℓ : Fin (layerCount n), f (apxSide n ℓ) := by
      intro f
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      simp [layerSide, ℓ.isLt]
    rw [hconv (fun sd => layerCut sd (capW G) X),
      hconv (fun sd => (layerCut sd (capW G) X + 1) / 1000)] at h
    exact h
  calc mass _ _ ≤ mass ((RTree.iterate (apxStep n W) (layerCount n) (0, fun _ => 0)).eval
        (productRead G)) (fun s => ¬ AccInv G 0 s) := mass_mono _ fun s hs h => hs (hfin s h)
    _ ≤ (layerCount n : ℝ≥0∞) * ((hashPasses n W : ℝ≥0∞) * (n ^ 2 : ℝ≥0∞) / 2 ^ apxT n W +
          (n * spCols n (apxK n) : ℝ≥0∞) / 2 ^ apxKappa n) :=
        RTree.iterate_failure_le (apxStep n W) (productRead G) (AccInv G) _
          (fun N s hs => apxStep_spec G N s hs) (layerCount n) (0, fun _ => 0)
          ⟨by simp, fun X => by simp⟩
    _ ≤ 1 / 100 := total_fail_le n W

end Analysis

end

end CutQueryComplexity.Quantum.WeightedGlobalMinCut
