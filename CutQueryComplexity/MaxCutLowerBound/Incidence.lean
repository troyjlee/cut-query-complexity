import CutQueryComplexity.Certificate.TreePattern.Costs
import CutQueryComplexity.Graph.Integral
import CutQueryComplexity.MaxCutLowerBound.QuadraticMoment

/-! # Edge coordinates

The unordered pairs of distinct vertices of `Fin n` are indexed by
`Edge n = Certificate.TreePattern.Pair n`, the pairs `(i, j)` with `i < j`; there are
`n (n - 1) / 2` of them (`two_mul_card_edge`). A shore `S` has the crossing vector
`cross S : Edge n → ℚ`, with entry `1` on the pairs with exactly one endpoint in `S` and `0`
elsewhere. A nonnegative rational weight vector `w` gives the graph `ofWeights w`, whose cut
is the real cast of `cross S ⬝ᵥ w`: each crossing pair is counted once (`cut_ofWeights`).
With `w = 1` this is the unit complete graph `unitComplete n`, whose cuts are
`|S| (n - |S|) ≤ n² / 4`.

For signs `z : Fin n → Bool` and the shore `U = {i | z i}`, the crossing pairs of `U` are
the pairs whose sign product is `-1`, and `4 |U| (n - |U|) = n² - (∑ᵢ σ(zᵢ))²`.
-/

set_option autoImplicit false

namespace CutQueryComplexity.MaxCutLowerBound

open Finset Matrix

/-- Unordered pairs of distinct vertices, as `(i, j)` with `i < j`. -/
abbrev Edge (n : ℕ) := Certificate.TreePattern.Pair n

/-- A sum over unordered pairs is the double sum over `u < v`. -/
theorem sum_edge {n : ℕ} (g : Fin n → Fin n → ℝ) :
    ∑ e : Edge n, g e.1.1 e.1.2 = ∑ u, ∑ v, if u < v then g u v else 0 := by
  have h := Finset.sum_subtype (univ.filter fun p : Fin n × Fin n => p.1 < p.2)
    (p := fun p : Fin n × Fin n => p.1 < p.2) (F := inferInstance) (fun x => by simp)
    (fun p => g p.1 p.2)
  rw [← h, sum_filter, Fintype.sum_prod_type]

/-- A double sum over ordered pairs splits into pairs `u < v`, both orders, and the
diagonal. -/
theorem sum_sum_split {n : ℕ} (f : Fin n → Fin n → ℝ) :
    ∑ u, ∑ v, f u v = ∑ u, ∑ v, (if u < v then f u v + f v u else 0) + ∑ u, f u u := by
  have hpt : ∀ u v, f u v = (if u < v then f u v else 0) + (if v < u then f u v else 0) +
      (if u = v then f u v else 0) := by
    intro u v
    rcases lt_trichotomy u v with h | h | h
    · simp [h, h.ne, not_lt_of_gt h]
    · subst h; simp
    · simp [h, h.ne', not_lt_of_gt h]
  have h1 : ∑ u, ∑ v, f u v = ∑ u, ∑ v, (if u < v then f u v else 0) +
      ∑ u, ∑ v, (if v < u then f u v else 0) + ∑ u, ∑ v, (if u = v then f u v else 0) := by
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => hpt u v
  have h2 : ∑ u, ∑ v, (if v < u then f u v else 0) = ∑ u, ∑ v, (if u < v then f v u else 0) :=
    sum_comm
  have h3 : ∑ u, ∑ v, (if u = v then f u v else 0) = ∑ u, f u u :=
    sum_congr rfl fun u _ => by simp
  rw [h1, h2, h3]
  congr 1
  simp only [← sum_add_distrib]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by split_ifs <;> ring

/-- `2 |Edge n| = n (n - 1)`. -/
theorem two_mul_card_edge (n : ℕ) : 2 * (Fintype.card (Edge n) : ℝ) = n * (n - 1) := by
  have hc : (Fintype.card (Edge n) : ℝ) = ∑ u : Fin n, ∑ v : Fin n, if u < v then 1 else 0 := by
    rw [Fintype.card_eq_sum_ones, Nat.cast_sum]
    push_cast
    exact sum_edge (fun _ _ => (1 : ℝ))
  have hs := sum_sum_split (fun (_ : Fin n) (_ : Fin n) => (1 : ℝ))
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
  have h2 : ∑ u : Fin n, ∑ v : Fin n, (if u < v then (1 : ℝ) + 1 else 0) =
      2 * ∑ u : Fin n, ∑ v : Fin n, (if u < v then (1 : ℝ) else 0) := by
    rw [mul_sum]; exact sum_congr rfl fun u _ => by
      rw [mul_sum]; exact sum_congr rfl fun v _ => by split_ifs <;> norm_num
  rw [h2] at hs
  rw [hc]
  linarith

theorem card_edge_le (n : ℕ) : (Fintype.card (Edge n) : ℝ) ≤ (n : ℝ) ^ 2 := by
  have h := two_mul_card_edge n
  have h0 : (0 : ℝ) ≤ Fintype.card (Edge n) := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  nlinarith

/-! ## Graphs from pair weights -/

/-- The symmetric extension of a weight vector on unordered pairs, zero on the diagonal. -/
def wt {n : ℕ} (w : Edge n → ℚ) (u v : Fin n) : ℚ :=
  if h : u < v then w ⟨(u, v), h⟩ else if h' : v < u then w ⟨(v, u), h'⟩ else 0

theorem wt_symm {n : ℕ} (w : Edge n → ℚ) (u v : Fin n) : wt w u v = wt w v u := by
  unfold wt
  rcases lt_trichotomy u v with h | h | h
  · simp [h, not_lt_of_gt h]
  · subst h; simp
  · simp [h, not_lt_of_gt h]

@[simp] theorem wt_self {n : ℕ} (w : Edge n → ℚ) (u : Fin n) : wt w u u = 0 := by
  simp [wt]

theorem wt_edge {n : ℕ} (w : Edge n → ℚ) (e : Edge n) : wt w e.1.1 e.1.2 = w e := by
  simp [wt, e.2]

theorem wt_nonneg {n : ℕ} {w : Edge n → ℚ} (hw : ∀ e, 0 ≤ w e) (u v : Fin n) :
    0 ≤ wt w u v := by
  unfold wt
  split_ifs
  · exact hw _
  · exact hw _
  · exact le_rfl

/-- The graph with weight `w e` on each unordered pair `e`. -/
def ofWeights {n : ℕ} (w : Edge n → ℚ) (hw : ∀ e, 0 ≤ w e) : WeightedGraph (Fin n) where
  w u v := (wt w u v : ℝ)
  symm u v := by rw [wt_symm]
  nonneg u v := by exact_mod_cast wt_nonneg hw u v
  diag v := by simp

@[simp] theorem ofWeights_w {n : ℕ} (w : Edge n → ℚ) (hw : ∀ e, 0 ≤ w e) (u v : Fin n) :
    (ofWeights w hw).w u v = (wt w u v : ℝ) := rfl

/-- The crossing indicator of the shore `S` on the pair `e`. -/
def cross {n : ℕ} (S : Finset (Fin n)) (e : Edge n) : ℚ :=
  if (e.1.1 ∈ S ↔ e.1.2 ∈ S) then 0 else 1

theorem cross_zero_or_one {n : ℕ} (S : Finset (Fin n)) (e : Edge n) :
    cross S e = 0 ∨ cross S e = 1 := by
  unfold cross; split_ifs <;> simp

/-- **Cut of a pair-weighted graph.** Each crossing pair is counted once. -/
theorem cut_ofWeights {n : ℕ} (w : Edge n → ℚ) (hw : ∀ e, 0 ≤ w e) (S : Finset (Fin n)) :
    (ofWeights w hw).cut S = ((cross S ⬝ᵥ w : ℚ) : ℝ) := by
  classical
  set c : Fin n → Fin n → ℝ := fun u v => if (u ∈ S ↔ v ∈ S) then 0 else 1
  have hR : ((cross S ⬝ᵥ w : ℚ) : ℝ) =
      ∑ u, ∑ v, if u < v then c u v * (wt w u v : ℝ) else 0 := by
    rw [dotProduct, Rat.cast_sum, ← sum_edge (fun u v => c u v * (wt w u v : ℝ))]
    refine sum_congr rfl fun e _ => ?_
    rw [wt_edge]
    simp only [cross, c]
    split_ifs <;> simp
  rw [hR, WeightedGraph.cut_eq_sum_ite]
  simp only [ofWeights_w]
  rw [sum_sum_split]
  have hdiag : ∑ u : Fin n, (if u ∈ S ∧ u ∉ S then (wt w u u : ℝ) else 0) = 0 :=
    sum_eq_zero fun u _ => by simp
  rw [hdiag, add_zero]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  by_cases huv : u < v
  · simp only [huv, ↓reduceIte]
    rw [wt_symm w v u]
    simp only [c]
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]
  · simp only [huv, ↓reduceIte]

/-! ## The unit complete graph -/

/-- The unit-weight complete graph on `Fin n`. -/
def unitComplete (n : ℕ) : WeightedGraph (Fin n) :=
  ofWeights (fun _ => 1) (fun _ => zero_le_one)

theorem unitComplete_w {n : ℕ} {u v : Fin n} (h : u ≠ v) : (unitComplete n).w u v = 1 := by
  simp only [unitComplete, ofWeights_w, wt]
  rcases lt_or_gt_of_ne h with h' | h'
  · simp [h']
  · simp [h', not_lt_of_gt h']

theorem unitComplete_cut {n : ℕ} (S : Finset (Fin n)) :
    (unitComplete n).cut S = (S.card : ℝ) * ((n : ℝ) - S.card) := by
  have h : (unitComplete n).cut S = ∑ u ∈ S, ∑ v ∈ Sᶜ, (1 : ℝ) := by
    unfold WeightedGraph.cut
    refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
    exact unitComplete_w (fun h => (mem_compl.mp hv) (h ▸ hu))
  rw [h]
  simp only [sum_const, card_compl, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [Nat.cast_sub (by simpa using card_le_univ S)]

theorem unitComplete_cut_le {n : ℕ} (S : Finset (Fin n)) :
    (unitComplete n).cut S ≤ (n : ℝ) ^ 2 / 4 := by
  rw [unitComplete_cut]
  nlinarith [sq_nonneg ((n : ℝ) - 2 * S.card)]

theorem unitComplete_cut_eq_dot {n : ℕ} (S : Finset (Fin n)) :
    (unitComplete n).cut S = ((cross S ⬝ᵥ (fun _ => (1 : ℚ)) : ℚ) : ℝ) :=
  cut_ofWeights _ _ S

/-! ## Sign vectors and their shores -/

/-- The rational sign of a bit. -/
def sgnQ (b : Bool) : ℚ := if b then 1 else -1

@[simp] theorem cast_sgnQ (b : Bool) : ((sgnQ b : ℚ) : ℝ) = sgn b := by
  cases b <;> simp [sgnQ, sgn]

/-- The shore of the positive signs. -/
def signShore {n : ℕ} (z : Fin n → Bool) : Finset (Fin n) := univ.filter fun i => z i = true

/-- A crossing pair of the sign shore has sign product `-1`, a non-crossing one `+1`. -/
theorem sgnQ_mul_of_cross {n : ℕ} (z : Fin n → Bool) (e : Edge n) :
    sgnQ (z e.1.1) * sgnQ (z e.1.2) = 1 - 2 * cross (signShore z) e := by
  simp only [cross, signShore, mem_filter, mem_univ, true_and]
  cases z e.1.1 <;> cases z e.1.2 <;> norm_num [sgnQ]

theorem sum_sgn_eq {n : ℕ} (z : Fin n → Bool) :
    ∑ i, sgn (z i) = 2 * ((signShore z).card : ℝ) - n := by
  have h : ∀ i, sgn (z i) = 2 * (if z i = true then (1 : ℝ) else 0) - 1 := fun i => by
    cases z i <;> norm_num [sgn]
  simp only [h, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, signShore]

/-- `4 |U| (n - |U|) = n² - (∑ σᵢ)²` for the sign shore `U`. -/
theorem four_mul_unitComplete_cut_signShore {n : ℕ} (z : Fin n → Bool) :
    4 * (unitComplete n).cut (signShore z) = (n : ℝ) ^ 2 - (∑ i, sgn (z i)) ^ 2 := by
  rw [unitComplete_cut, sum_sgn_eq]
  ring

end CutQueryComplexity.MaxCutLowerBound
