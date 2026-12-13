import CutQueryComplexity.UnitGlobalMinCut.Representatives
import CutQueryComplexity.Primitive.DyadicAggregate

/-! # Learning a weighted graph on the block labels (plan milestone 4)

**Measures.** For a block map `p`, a vertex of a nonsingleton block (`pinned p`) puts mass one on
its own label. A row (a vertex of a singleton block) with `2^(e v)` assigned neighbours spreads
mass uniformly over them and pushes it to their labels, adding masses that share a label. All
masses have the common denominator `2^m`; `routeNum` is the numerator (`routeMu = routeNum / 2^m`).

**Routing.** Every original unit edge `uv` is routed along `[u], a, z, [v]` with weight
`μ_u(a) μ_v(z)`. The outer edges `routeOuter` (each `u` contributes `d(u) μ_u(a)` to `[u]a`) are
known from the degrees and the assignments. The middle edge `{a, z}` has weight
`Q(a, z) = Σ_{u,v} G_uv μ_u(a) μ_v(z)` (`routeMiddle`; the ordered sum supplies both
orientations). `routedGraph` discards loops, symmetrizes a supplied middle table and truncates at
zero, so it is a weighted graph for every table.

**Quality** (`routed_quality`): for every label set `T`, the three-edge path inequalities give
`c_G(p⁻¹T) ≤ c_{F+Q}(T) ≤ c_G(p⁻¹T) + 2 c_F(T)`, and charging every chosen original edge at most
`2b` from each row endpoint gives `c_F ≤ 4 b c_G`, so the quality is `1 + 8b`.

**Queries** (`middleQuery`): each numerator has `m + 1` bits; every pair of bit sets is one
overlapping adjacency rectangle (six queries), so one middle weight costs `6 (m + 1)²` queries.
`routePass` runs the selection loop, then learns `Q` on all ordered pairs of the labels that can
carry mass, `(C ∪ pinned p).image p`, and returns the routed graph. `routePass_spec`: on a simple
graph of minimum degree at least `s`, with `1 ≤ s ≤ b`, the output has quality `1 + 8b` and the
cost is at most `selFuel (selCost + recCost) + recCost Σ_rows 2^(e v) +
(selFuel + #pinnedLabels p)² · 6 (m + 1)²`.
-/

set_option autoImplicit false

namespace CutQueryComplexity.UnitGlobalMinCut

open WeightedGraph Finset AllPairsAudit AllPairs Search Search.Comp Discovery GHReduction
  BoundedFlowMinCut
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Separation -/

omit [Fintype V] in
theorem separated_triangle (T : Finset V) (x y z : V) :
    separated T x z ≤ separated T x y + separated T y z := by
  unfold separated
  split_ifs <;> norm_num

omit [Fintype V] in
theorem separated_nonneg (T : Finset V) (x y : V) : 0 ≤ separated T x y := by
  unfold separated
  split_ifs <;> norm_num

omit [Fintype V] in
@[simp] theorem separated_self (T : Finset V) (x : V) : separated T x x = 0 := by
  unfold separated
  split_ifs <;> rfl

theorem separated_pull (p : V → V) (T : Finset V) (u v : V) :
    separated (pull p T) u v = separated T (p u) (p v) := by
  simp [separated, mem_pull]

/-! ## The routed graph -/

/-- Outer edges: every `u` contributes `deg u · μ_u(a)` to the edge `[u] a`. -/
def routeOuter (p : V → V) (deg : V → ℝ) (μ : V → V → ℝ) (x y : V) : ℝ :=
  ∑ u, deg u * ((if p u = x then μ u y else 0) + (if p u = y then μ u x else 0))

/-- Middle edges: `Q(a, z) = Σ_{u,v} G_uv μ_u(a) μ_v(z)`. -/
def routeMiddle (G : WeightedGraph V) (μ : V → V → ℝ) (a z : V) : ℝ :=
  ∑ u, ∑ v, G.w u v * μ u a * μ v z

theorem routeOuter_symm (p : V → V) (deg : V → ℝ) (μ : V → V → ℝ) (x y : V) :
    routeOuter p deg μ x y = routeOuter p deg μ y x := by
  unfold routeOuter
  refine sum_congr rfl fun u _ => ?_
  ring

omit [DecidableEq V] in
theorem routeMiddle_symm (G : WeightedGraph V) (μ : V → V → ℝ) (a z : V) :
    routeMiddle G μ a z = routeMiddle G μ z a := by
  unfold routeMiddle
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [G.symm]; ring

/-- The routed graph of a middle table: loops discarded, symmetrized, truncated at zero. -/
def routedGraph (p : V → V) (deg : V → ℝ) (μ : V → V → ℝ) (Q : V → V → ℝ) :
    WeightedGraph V where
  w x y := if x = y then 0 else max 0 (routeOuter p deg μ x y + (Q x y + Q y x) / 2)
  symm x y := by
    by_cases h : x = y
    · subst y; rfl
    · simp only [h, Ne.symm h, ↓reduceIte, routeOuter_symm, add_comm (Q y x)]
  nonneg x y := by
    split_ifs
    · exact le_rfl
    · exact le_max_left _ _
  diag x := by simp

/-! ## Quality of routing -/

/-- `D_u = Σ_a μ_u(a) sep(p u, a)`: the expected separation of `u`'s block from its route. -/
def routeSep (p : V → V) (μ : V → V → ℝ) (T : Finset V) (u : V) : ℝ :=
  ∑ a, μ u a * separated T (p u) a

/-- `M(u, v) = Σ_{a,z} μ_u(a) μ_v(z) sep(a, z)`. -/
def routeMid (μ : V → V → ℝ) (T : Finset V) (u v : V) : ℝ :=
  ∑ a, ∑ z, μ u a * μ v z * separated T a z

omit [DecidableEq V] in
theorem sum_sum_left (f g h : V → ℝ) :
    (∑ a, ∑ z, f a * g z * h a) = (∑ z, g z) * ∑ a, f a * h a := by
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_congr rfl (fun z _ => show f a * g z * h a = (f a * h a) * g z by ring), ← mul_sum]
  ring

omit [DecidableEq V] in
theorem sum_sum_right (f g k : V → ℝ) :
    (∑ a, ∑ z, f a * g z * k z) = (∑ a, f a) * ∑ z, g z * k z := by
  rw [sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun z _ => by ring

theorem routeMid_lower (p : V → V) (μ : V → V → ℝ) (hμ0 : ∀ v a, 0 ≤ μ v a)
    (hμ1 : ∀ v, ∑ a, μ v a = 1) (T : Finset V) (u v : V) :
    separated T (p u) (p v) ≤ routeSep p μ T u + routeMid μ T u v + routeSep p μ T v := by
  have h : ∀ a z, μ u a * μ v z * separated T (p u) (p v) ≤
      μ u a * μ v z * separated T (p u) a + μ u a * μ v z * separated T a z +
        μ u a * μ v z * separated T z (p v) := by
    intro a z
    have hm := mul_nonneg (hμ0 u a) (hμ0 v z)
    have t1 := separated_triangle T (p u) a (p v)
    have t2 := separated_triangle T a z (p v)
    nlinarith
  have hs := sum_le_sum fun a (_ : a ∈ univ) => sum_le_sum fun z (_ : z ∈ univ) => h a z
  simp only [sum_add_distrib] at hs
  have hl := sum_sum_right (μ u) (μ v) (fun _ => separated T (p u) (p v))
  have h1 := sum_sum_left (μ u) (μ v) (fun a => separated T (p u) a)
  have h3 := sum_sum_right (μ u) (μ v) (fun z => separated T z (p v))
  rw [hl, ← sum_mul, hμ1, hμ1, one_mul, one_mul] at hs
  rw [h1, h3, hμ1, hμ1, one_mul, one_mul] at hs
  have hD : (∑ z, μ v z * separated T z (p v)) = routeSep p μ T v := by
    unfold routeSep
    exact sum_congr rfl fun z _ => by rw [separated_symm]
  rw [hD] at hs
  unfold routeMid
  unfold routeSep at hs ⊢
  linarith

theorem routeMid_upper (p : V → V) (μ : V → V → ℝ) (hμ0 : ∀ v a, 0 ≤ μ v a)
    (hμ1 : ∀ v, ∑ a, μ v a = 1) (T : Finset V) (u v : V) :
    routeMid μ T u v ≤ routeSep p μ T u + separated T (p u) (p v) + routeSep p μ T v := by
  have h : ∀ a z, μ u a * μ v z * separated T a z ≤
      μ u a * μ v z * separated T (p u) a + μ u a * μ v z * separated T (p u) (p v) +
        μ u a * μ v z * separated T z (p v) := by
    intro a z
    have hm := mul_nonneg (hμ0 u a) (hμ0 v z)
    have t1 := separated_triangle T a (p u) z
    have t2 := separated_triangle T (p u) (p v) z
    rw [separated_symm T a (p u)] at t1
    rw [separated_symm T (p v) z] at t2
    nlinarith
  have hs := sum_le_sum fun a (_ : a ∈ univ) => sum_le_sum fun z (_ : z ∈ univ) => h a z
  simp only [sum_add_distrib] at hs
  have hl := sum_sum_right (μ u) (μ v) (fun _ => separated T (p u) (p v))
  have h1 := sum_sum_left (μ u) (μ v) (fun a => separated T (p u) a)
  have h3 := sum_sum_right (μ u) (μ v) (fun z => separated T z (p v))
  rw [hl, ← sum_mul, hμ1, hμ1, one_mul, one_mul] at hs
  rw [h1, h3, hμ1, hμ1, one_mul, one_mul] at hs
  have hD : (∑ z, μ v z * separated T z (p v)) = routeSep p μ T v := by
    unfold routeSep
    exact sum_congr rfl fun z _ => by rw [separated_symm]
  rw [hD] at hs
  unfold routeMid
  unfold routeSep at hs ⊢
  linarith

/-- The energy of the outer edges is `2 Σ_u d(u) D_u`. -/
theorem outer_energy (p : V → V) (deg : V → ℝ) (μ : V → V → ℝ) (T : Finset V) :
    (∑ x, ∑ y, routeOuter p deg μ x y * separated T x y) =
      2 * ∑ u, deg u * routeSep p μ T u := by
  have key : ∀ u, (∑ x, ∑ y, deg u * ((if p u = x then μ u y else 0) +
      (if p u = y then μ u x else 0)) * separated T x y) = 2 * (deg u * routeSep p μ T u) := by
    intro u
    simp only [mul_add, add_mul, sum_add_distrib]
    have e1 : (∑ x, ∑ y, deg u * (if p u = x then μ u y else 0) * separated T x y) =
        deg u * routeSep p μ T u := by
      rw [sum_eq_single (p u)]
      · simp [routeSep, mul_sum, mul_assoc]
      · intro x _ hx
        simp [Ne.symm hx]
      · simp
    have e2 : (∑ x, ∑ y, deg u * (if p u = y then μ u x else 0) * separated T x y) =
        deg u * routeSep p μ T u := by
      have hx : ∀ x, (∑ y, deg u * (if p u = y then μ u x else 0) * separated T x y) =
          deg u * (μ u x * separated T (p u) x) := by
        intro x
        rw [sum_eq_single (p u)]
        · simp [separated_symm T x (p u), mul_assoc]
        · intro y _ hy
          simp [Ne.symm hy]
        · simp
      simp only [hx, routeSep, mul_sum]
    rw [e1, e2]; ring
  calc (∑ x, ∑ y, routeOuter p deg μ x y * separated T x y)
      = ∑ x, ∑ y, ∑ u, deg u * ((if p u = x then μ u y else 0) +
          (if p u = y then μ u x else 0)) * separated T x y := by
        simp only [routeOuter, sum_mul]
    _ = ∑ x, ∑ u, ∑ y, deg u * ((if p u = x then μ u y else 0) +
          (if p u = y then μ u x else 0)) * separated T x y :=
        sum_congr rfl fun x _ => sum_comm
    _ = ∑ u, ∑ x, ∑ y, deg u * ((if p u = x then μ u y else 0) +
          (if p u = y then μ u x else 0)) * separated T x y := sum_comm
    _ = 2 * ∑ u, deg u * routeSep p μ T u := by
        rw [mul_sum]
        exact sum_congr rfl fun u _ => key u

theorem sum_comm4 {α β γ δ : Type} (s : Finset α) (t : Finset β) (u : Finset γ)
    (w : Finset δ) (f : α → β → γ → δ → ℝ) :
    (∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, ∑ d ∈ w, f a b c d) =
      ∑ c ∈ u, ∑ d ∈ w, ∑ a ∈ s, ∑ b ∈ t, f a b c d := by
  calc (∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, ∑ d ∈ w, f a b c d)
      = ∑ a ∈ s, ∑ c ∈ u, ∑ b ∈ t, ∑ d ∈ w, f a b c d := sum_congr rfl fun a _ => sum_comm
    _ = ∑ a ∈ s, ∑ c ∈ u, ∑ d ∈ w, ∑ b ∈ t, f a b c d :=
        sum_congr rfl fun a _ => sum_congr rfl fun c _ => sum_comm
    _ = ∑ c ∈ u, ∑ a ∈ s, ∑ d ∈ w, ∑ b ∈ t, f a b c d := sum_comm
    _ = ∑ c ∈ u, ∑ d ∈ w, ∑ a ∈ s, ∑ b ∈ t, f a b c d := sum_congr rfl fun c _ => sum_comm

/-- The energy of the middle edges is `Σ_{u,v} G_uv M(u, v)`. -/
theorem middle_energy (G : WeightedGraph V) (μ : V → V → ℝ) (T : Finset V) :
    (∑ a, ∑ z, routeMiddle G μ a z * separated T a z) =
      ∑ u, ∑ v, G.w u v * routeMid μ T u v := by
  unfold routeMiddle routeMid
  simp only [sum_mul, mul_sum]
  rw [sum_comm4]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun a _ =>
    sum_congr rfl fun z _ => by ring

omit [DecidableEq V] in
theorem degree_sum_sep (G : WeightedGraph V) (D : V → ℝ) :
    (∑ u, ∑ v, G.w u v * (D u + D v)) = 2 * ∑ u, G.degree u * D u := by
  simp only [mul_add, sum_add_distrib]
  have h1 : (∑ u, ∑ v, G.w u v * D u) = ∑ u, G.degree u * D u :=
    sum_congr rfl fun u _ => by rw [degree, sum_mul]
  have h2 : (∑ u, ∑ v, G.w u v * D v) = ∑ u, G.degree u * D u := by
    rw [sum_comm]
    exact sum_congr rfl fun v _ => by
      rw [degree, sum_mul]; exact sum_congr rfl fun u _ => by rw [G.symm]
  rw [h1, h2]; ring

/-- On the honest middle table, the routed graph is the sum of the outer and middle edges. -/
theorem routed_w (G : WeightedGraph V) (p : V → V) {deg : V → ℝ} (hdeg : ∀ v, 0 ≤ deg v)
    {μ : V → V → ℝ} (hμ0 : ∀ v a, 0 ≤ μ v a) {x y : V} (hxy : x ≠ y) :
    (routedGraph p deg μ (routeMiddle G μ)).w x y =
      routeOuter p deg μ x y + routeMiddle G μ x y := by
  have ho : 0 ≤ routeOuter p deg μ x y :=
    sum_nonneg fun u _ => mul_nonneg (hdeg u) (add_nonneg (ite_nonneg (hμ0 _ _) le_rfl)
      (ite_nonneg (hμ0 _ _) le_rfl))
  have hm : 0 ≤ routeMiddle G μ x y :=
    sum_nonneg fun u _ => sum_nonneg fun v _ =>
      mul_nonneg (mul_nonneg (G.nonneg u v) (hμ0 u x)) (hμ0 v y)
  change (if x = y then 0 else max 0 (routeOuter p deg μ x y +
    (routeMiddle G μ x y + routeMiddle G μ y x) / 2)) = _
  rw [ite_eq_right_iff.mpr (fun h => (hxy h).elim), routeMiddle_symm G μ y x, max_eq_right (by linarith)]
  ring

/-- **Quality of routing.** If every measure is a probability vector and every vertex charges its
route at most `2b` per crossing original edge, the routed graph has quality `1 + 8b`. -/
theorem routed_quality (G : WeightedGraph V) (p : V → V) (μ : V → V → ℝ) {b : ℝ}
    (hμ0 : ∀ v a, 0 ≤ μ v a) (hμ1 : ∀ v, ∑ a, μ v a = 1)
    (hcharge : ∀ v (T : Finset V), G.degree v * routeSep p μ T v ≤
      2 * b * ∑ w, G.w v w * separated T (p v) (p w)) :
    Quality G p (routedGraph p G.degree μ (routeMiddle G μ)) (1 + 8 * b) := by
  intro T
  set H := routedGraph p G.degree μ (routeMiddle G μ)
  have hEG := two_cut_eq_energy G (pull p T)
  simp only [separated_pull] at hEG
  have hEH : 2 * H.cut T = 2 * (∑ u, G.degree u * routeSep p μ T u) +
      ∑ u, ∑ v, G.w u v * routeMid μ T u v := by
    rw [two_cut_eq_energy H T, ← outer_energy, ← middle_energy, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases hxy : x = y
    · subst y; simp
    · rw [routed_w G p (fun v => AllPairsAudit.degree_nonneg G v) hμ0 hxy]; ring
  have hlow : (∑ u, ∑ v, G.w u v * separated T (p u) (p v)) ≤
      ∑ u, ∑ v, G.w u v * (routeSep p μ T u + routeSep p μ T v) +
        ∑ u, ∑ v, G.w u v * routeMid μ T u v := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    have := routeMid_lower p μ hμ0 hμ1 T u v
    have := G.nonneg u v
    nlinarith
  have hup : (∑ u, ∑ v, G.w u v * routeMid μ T u v) ≤
      ∑ u, ∑ v, G.w u v * (routeSep p μ T u + routeSep p μ T v) +
        ∑ u, ∑ v, G.w u v * separated T (p u) (p v) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    have := routeMid_upper p μ hμ0 hμ1 T u v
    have := G.nonneg u v
    nlinarith
  have hchg : (∑ u, G.degree u * routeSep p μ T u) ≤
      2 * b * ∑ u, ∑ v, G.w u v * separated T (p u) (p v) := by
    rw [mul_sum]
    exact sum_le_sum fun u _ => hcharge u T
  rw [degree_sum_sep] at hlow hup
  rw [← hEG] at hlow hup hchg
  constructor <;> nlinarith

/-! ## Measures from assignments -/

/-- The numerator of the routing measure over the common denominator `2^m`. -/
def routeNum (p : V → V) (rows : Finset V) (e : V → ℕ) (m : ℕ) (N : V → Finset V) (v a : V) :
    ℕ :=
  if v ∈ rows then ((N v).filter fun w => p w = a).card * 2 ^ (m - e v)
  else if p v = a then 2 ^ m else 0

/-- The routing measure. -/
def routeMu (p : V → V) (rows : Finset V) (e : V → ℕ) (m : ℕ) (N : V → Finset V) (v a : V) :
    ℝ :=
  (routeNum p rows e m N v a : ℝ) / 2 ^ m

omit [Fintype V] in
theorem routeMu_nonneg (p : V → V) (rows : Finset V) (e : V → ℕ) (m : ℕ) (N : V → Finset V)
    (v a : V) : 0 ≤ routeMu p rows e m N v a := by
  unfold routeMu; positivity

omit [Fintype V] in
theorem routeMu_row {p : V → V} {rows : Finset V} {e : V → ℕ} {m : ℕ} {N : V → Finset V}
    {v : V} (hv : v ∈ rows) (he : e v ≤ m) (a : V) :
    routeMu p rows e m N v a = ((N v).filter fun w => p w = a).card / 2 ^ e v := by
  unfold routeMu routeNum
  simp only [hv, ↓reduceIte]
  have h : (2 : ℝ) ^ m = 2 ^ e v * 2 ^ (m - e v) := by
    rw [← pow_add, Nat.add_sub_cancel' he]
  push_cast
  rw [h, mul_div_mul_right _ _ (by positivity)]

omit [Fintype V] in
theorem routeMu_pin {p : V → V} {rows : Finset V} {e : V → ℕ} {m : ℕ} {N : V → Finset V}
    {v : V} (hv : v ∉ rows) (a : V) :
    routeMu p rows e m N v a = if p v = a then 1 else 0 := by
  unfold routeMu routeNum
  simp only [hv, ↓reduceIte]
  split_ifs <;> simp

omit [Fintype V] in
theorem routeNum_lt {p : V → V} {rows : Finset V} {e : V → ℕ} {m : ℕ} {N : V → Finset V}
    (hN : ∀ v ∈ rows, (N v).card = 2 ^ e v) (he : ∀ v ∈ rows, e v ≤ m) (v a : V) :
    routeNum p rows e m N v a < 2 ^ (m + 1) := by
  have hle : routeNum p rows e m N v a ≤ 2 ^ m := by
    unfold routeNum
    split_ifs with hv hpa
    · calc ((N v).filter fun w => p w = a).card * 2 ^ (m - e v)
          ≤ (N v).card * 2 ^ (m - e v) := Nat.mul_le_mul_right _ (card_filter_le _ _)
        _ = 2 ^ m := by rw [hN v hv, ← pow_add, Nat.add_sub_cancel' (he v hv)]
    · exact le_rfl
    · exact Nat.zero_le _
  calc routeNum p rows e m N v a ≤ 2 ^ m := hle
    _ < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem routeMu_sum {p : V → V} {rows : Finset V} {e : V → ℕ} {m : ℕ} {N : V → Finset V}
    (hN : ∀ v ∈ rows, (N v).card = 2 ^ e v) (he : ∀ v ∈ rows, e v ≤ m) (v : V) :
    ∑ a, routeMu p rows e m N v a = 1 := by
  by_cases hv : v ∈ rows
  · simp only [routeMu_row hv (he v hv), ← sum_div]
    rw [div_eq_one_iff_eq (by positivity)]
    have h := card_eq_sum_card_fiberwise (s := N v) (t := univ) (f := p) (fun _ _ => mem_univ _)
    rw [hN v hv] at h
    exact_mod_cast h.symm
  · simp [routeMu_pin hv]

theorem routeSep_row {p : V → V} {rows : Finset V} {e : V → ℕ} {m : ℕ} {N : V → Finset V}
    {v : V} (hv : v ∈ rows) (he : e v ≤ m) (T : Finset V) :
    routeSep p (routeMu p rows e m N) T v =
      (∑ w ∈ N v, separated T (p v) (p w)) / 2 ^ e v := by
  unfold routeSep
  simp only [routeMu_row hv he]
  rw [← sum_fiberwise (N v) p (fun w => separated T (p v) (p w)), sum_div]
  refine sum_congr rfl fun a _ => ?_
  have hc : (∑ w ∈ (N v).filter (fun w => p w = a), separated T (p v) (p w)) =
      ((N v).filter fun w => p w = a).card * separated T (p v) a := by
    rw [sum_congr rfl (fun w hw => by rw [(mem_filter.mp hw).2]), sum_const, nsmul_eq_mul]
  rw [hc, div_mul_eq_mul_div]

theorem routeSep_pin {p : V → V} {rows : Finset V} {e : V → ℕ} {m : ℕ} {N : V → Finset V}
    {v : V} (hv : v ∉ rows) (T : Finset V) : routeSep p (routeMu p rows e m N) T v = 0 := by
  unfold routeSep
  simp [routeMu_pin hv]

/-- **Charging.** On a simple graph, a row whose `2^(e v)` assigned vertices are neighbours and
whose degree is at most `2b 2^(e v)` charges each crossing original edge at most `2b`; a pinned
vertex charges nothing. -/
theorem routeMu_charge {G : WeightedGraph V} (hG : Unweighted G) {p : V → V} {rows : Finset V}
    {e : V → ℕ} {m : ℕ} {N : V → Finset V} {b : ℝ} (hb : 0 ≤ b) (hNsub : ∀ v ∈ rows, N v ⊆ nbrs G v)
    (he : ∀ v ∈ rows, e v ≤ m) (hdeg : ∀ v ∈ rows, G.degree v ≤ 2 * b * 2 ^ e v)
    (v : V) (T : Finset V) :
    G.degree v * routeSep p (routeMu p rows e m N) T v ≤
      2 * b * ∑ w, G.w v w * separated T (p v) (p w) := by
  have hR : 0 ≤ ∑ w, G.w v w * separated T (p v) (p w) :=
    sum_nonneg fun w _ => mul_nonneg (G.nonneg v w) (separated_nonneg T _ _)
  by_cases hv : v ∈ rows
  · rw [routeSep_row hv (he v hv)]
    set X := ∑ w ∈ N v, separated T (p v) (p w)
    have hX0 : 0 ≤ X := sum_nonneg fun w _ => separated_nonneg T _ _
    have hXle : X ≤ ∑ w, G.w v w * separated T (p v) (p w) := by
      calc X = ∑ w ∈ N v, G.w v w * separated T (p v) (p w) := by
            refine sum_congr rfl fun w hw => ?_
            have hpos := (mem_nbrs G v w).mp (hNsub v hv hw)
            have h1 : G.w v w = 1 := by
              rcases hG v w with h | h
              · rw [h] at hpos; exact (lt_irrefl _ hpos).elim
              · exact h
            rw [h1, one_mul]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
            (fun w _ _ => mul_nonneg (G.nonneg v w) (separated_nonneg T _ _))
    have hpow : (0 : ℝ) < 2 ^ e v := by positivity
    calc G.degree v * (X / 2 ^ e v) ≤ (2 * b * 2 ^ e v) * (X / 2 ^ e v) :=
          mul_le_mul_of_nonneg_right (hdeg v hv) (div_nonneg hX0 hpow.le)
      _ = 2 * b * X := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hXle (by positivity)
  · rw [routeSep_pin hv, mul_zero]
    exact mul_nonneg (by positivity) hR

/-! ## Middle weights from bit rectangles -/

/-- The vertices whose numerator at label `a` has bit `i`. -/
def bitSet (num : V → V → ℕ) (a : V) (i : ℕ) : Finset V :=
  univ.filter fun u => (num u a).testBit i

/-- One middle weight from `(m + 1)²` bit rectangles. -/
def middleQuery (deg : V → ℝ) (num : V → V → ℕ) (m : ℕ) (a z : V) : Comp (Finset V) ℝ ℝ :=
  sumList (fun ij : ℕ × ℕ => (rect deg (bitSet num a ij.1) (bitSet num z ij.2)).map
      fun x => x * ((2 : ℝ) ^ ij.1 * 2 ^ ij.2 / (2 ^ m * 2 ^ m)))
    (range (m + 1) ×ˢ range (m + 1)).toList

theorem middleQuery_spec (G : WeightedGraph V) {deg : V → ℝ} (hdeg : ∀ v, deg v = G.degree v)
    {num : V → V → ℕ} {m : ℕ} (hnum : ∀ u a, num u a < 2 ^ (m + 1)) (a z : V) :
    (middleQuery deg num m a z).eval G.cut =
        ∑ u, ∑ v, G.w u v * ((num u a : ℝ) / 2 ^ m) * ((num v z : ℝ) / 2 ^ m) ∧
      (middleQuery deg num m a z).cost G.cut = 6 * (m + 1) ^ 2 := by
  constructor
  · simp only [middleQuery, sumList_eval, eval_map, (rect_spec G hdeg _ _).1]
    rw [sum_map_toList, sum_product]
    simp only [cross_eq_sum_ite, sum_mul]
    rw [sum_comm4]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    have hterm : ∀ i j, (if u ∈ bitSet num a i ∧ v ∈ bitSet num z j then G.w u v else 0) *
        ((2 : ℝ) ^ i * 2 ^ j / (2 ^ m * 2 ^ m)) =
        G.w u v / (2 ^ m * 2 ^ m) * ((if (num u a).testBit i then (2 : ℝ) ^ i else 0) *
          (if (num v z).testBit j then (2 : ℝ) ^ j else 0)) := by
      intro i j
      simp only [bitSet, mem_filter, mem_univ, true_and]
      split_ifs <;> simp_all
      all_goals ring
    simp_rw [hterm, ← mul_sum, ← sum_mul, ← nat_eq_sum_testBit _ _ (hnum u a),
      ← nat_eq_sum_testBit _ _ (hnum v z)]
    ring
  · simp only [middleQuery, sumList_cost, cost_map, (rect_spec G hdeg _ _).2]
    rw [sum_map_toList, sum_const, card_product, card_range, smul_eq_mul]
    ring

/-! ## The routing pass -/

/-- The rows: vertices of singleton blocks. -/
def rowsOf (p : V → V) : Finset V := univ.filter fun v => v ∉ pinned p

/-- The labels that can carry mass: the labels of the selected vertices and of the pinned
vertices. -/
def routeLabels (p : V → V) (C : Finset V) : Finset V := (C ∪ pinned p).image p

/-- **The routing pass.** Select representatives (fuel `selFuel n s L`), then learn the middle
weights on all ordered pairs of possible labels, and return the routed graph. -/
def routePass (p : V → V) (b s : ℕ) (degN : V → ℕ) : Prog (Finset V) ℝ (WeightedGraph V) :=
  (selLoop (fun v => (degN v : ℝ)) (rowsOf p) (fun v => quotaExp b (degN v)) (searchDepth V)
      (selFuel (Fintype.card V) s (Nat.clog 2 (2 * Fintype.card V))) selInit).bind fun st =>
    (Search.Comp.toProg (tabulate (fun az : V × V =>
        middleQuery (fun v => (degN v : ℝ))
          (routeNum p (rowsOf p) (fun v => quotaExp b (degN v)) (searchDepth V) st.asg)
          (searchDepth V) az.1 az.2)
      (routeLabels p st.C ×ˢ routeLabels p st.C).toList)).map fun tab =>
      routedGraph p (fun v => (degN v : ℝ))
        (routeMu p (rowsOf p) (fun v => quotaExp b (degN v)) (searchDepth V) st.asg)
        (fun x y => (tab (x, y)).getD 0)

theorem routeMu_support {p : V → V} {e : V → ℕ} {m : ℕ} {N : V → Finset V} {C : Finset V}
    (he : ∀ v ∈ rowsOf p, e v ≤ m) (hNC : ∀ v ∈ rowsOf p, N v ⊆ C) {v x : V}
    (hx : x ∉ routeLabels p C) : routeMu p (rowsOf p) e m N v x = 0 := by
  by_cases hv : v ∈ rowsOf p
  · rw [routeMu_row hv (he v hv)]
    have : ((N v).filter fun w => p w = x) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨hwN, hpw⟩ := mem_filter.mp hw
      exact hx (mem_image.mpr ⟨w, mem_union_left _ (hNC v hv hwN), hpw⟩)
    simp [this]
  · rw [routeMu_pin hv]
    have hvp : v ∈ pinned p := by simpa [rowsOf] using hv
    have : p v ≠ x := fun h => hx (mem_image.mpr ⟨v, mem_union_right _ hvp, h⟩)
    simp [this]

theorem card_routeLabels_le (p : V → V) (C : Finset V) :
    (routeLabels p C).card ≤ C.card + (pinnedLabels p).card := by
  unfold routeLabels pinnedLabels
  rw [image_union]
  exact (card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)

/-- **The routing pass on a simple graph.** If every degree is at least `s`, with
`1 ≤ s ≤ b` and `s ≤ n`, the pass returns a graph of quality `1 + 8b` on the labels of `p`. -/
theorem routePass_spec {G : WeightedGraph V} (hG : Unweighted G) {p : V → V} {b s : ℕ}
    (hs : 1 ≤ s) (hsb : s ≤ b) (hsn : s ≤ Fintype.card V) (hdeg : ∀ v, s ≤ natDegree G v) :
    Quality G p ((routePass p b s (natDegree G)).eval G.cut) (1 + 8 * b) ∧
      (routePass p b s (natDegree G)).cost G.cut ≤
        selFuel (Fintype.card V) s (Nat.clog 2 (2 * Fintype.card V)) *
            (selCost V + recCost V) +
          recCost V * ∑ v ∈ rowsOf p, 2 ^ quotaExp b (natDegree G v) +
          (selFuel (Fintype.card V) s (Nat.clog 2 (2 * Fintype.card V)) +
            (pinnedLabels p).card) ^ 2 * (6 * (searchDepth V + 1) ^ 2) := by
  set m := searchDepth V
  set T := selFuel (Fintype.card V) s (Nat.clog 2 (2 * Fintype.card V))
  set e : V → ℕ := fun v => quotaExp b (natDegree G v)
  set rows := rowsOf p
  have hb1 : 1 ≤ b := le_trans hs hsb
  have hdegR : (fun v => (natDegree G v : ℝ)) = G.degree :=
    funext fun v => (degree_eq_natDegree hG v).symm
  have he : ∀ v ∈ rows, e v ≤ m := by
    intro v _
    apply quotaExp_le
    have h1 : natDegree G v / b ≤ 2 ^ m := by
      calc natDegree G v / b ≤ natDegree G v := Nat.div_le_self _ _
        _ ≤ Fintype.card V - 1 := natDegree_le G v
        _ ≤ Fintype.card V := Nat.sub_le _ _
        _ ≤ 2 ^ m := Nat.le_pow_clog (by norm_num) _
    have h2 : max 1 (natDegree G v / b) ≤ 2 ^ m := max_le Nat.one_le_two_pow h1
    calc max 1 (natDegree G v / b) ≤ 2 ^ m := h2
      _ < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hquota : ∀ v ∈ rows, s * 2 ^ e v ≤ natDegree G v :=
    fun v _ => quota_lower hsb (hdeg v)
  obtain ⟨hsel, hC, hselcost⟩ := select_spec (rows := rows) (e := e) hG
    (deg := fun v => (natDegree G v : ℝ)) (fun v => (degree_eq_natDegree hG v).symm) he hs hsn hquota
  set st := (selLoop (fun v => (natDegree G v : ℝ)) rows e m T selInit).eval G.cut with hst
  set μ := routeMu p rows e m st.asg
  have hN : ∀ v ∈ rows, (st.asg v).card = 2 ^ e v := fun v hv => (hsel v hv).2
  have hNsub : ∀ v ∈ rows, st.asg v ⊆ nbrs G v := fun v hv =>
    (hsel v hv).1.trans inter_subset_right
  have hNC : ∀ v ∈ rows, st.asg v ⊆ st.C := fun v hv => (hsel v hv).1.trans inter_subset_left
  have hμ0 : ∀ v a, 0 ≤ μ v a := routeMu_nonneg p rows e m st.asg
  have hμ1 : ∀ v, ∑ a, μ v a = 1 := routeMu_sum hN he
  have hcharge : ∀ v (T : Finset V), G.degree v * routeSep p μ T v ≤
      2 * (b : ℝ) * ∑ w, G.w v w * separated T (p v) (p w) := by
    intro v T
    refine routeMu_charge hG (by positivity) hNsub he (fun v _ => ?_) v T
    rw [degree_eq_natDegree hG]
    have := quota_upper (d := natDegree G v) hb1
    have h' : ((natDegree G v : ℕ) : ℝ) ≤ 2 * (b : ℝ) * 2 ^ (quotaExp b (natDegree G v)) := by
      exact_mod_cast this.le
    exact h'
  have hnum : ∀ u a, routeNum p rows e m st.asg u a < 2 ^ (m + 1) := routeNum_lt hN he
  have htab : (fun x y => ((tabulate (fun az : V × V =>
      middleQuery (fun v => (natDegree G v : ℝ)) (routeNum p rows e m st.asg) m az.1 az.2)
      (routeLabels p st.C ×ˢ routeLabels p st.C).toList).eval G.cut (x, y)).getD 0) =
      routeMiddle G μ := by
    funext x y
    rw [eval_tabulate]
    by_cases hxy : (x, y) ∈ (routeLabels p st.C ×ˢ routeLabels p st.C).toList
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hxy), Option.getD_some,
        (middleQuery_spec G (fun v => (degree_eq_natDegree hG v).symm) hnum x y).1]
      rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hxy), Option.getD_none]
      rw [mem_toList, mem_product, not_and_or] at hxy
      unfold routeMiddle
      symm
      refine sum_eq_zero fun u _ => sum_eq_zero fun v _ => ?_
      rcases hxy with h | h
      · rw [show μ u x = 0 from routeMu_support he hNC h]; ring
      · rw [show μ v y = 0 from routeMu_support he hNC h]; ring
  have heval : (routePass p b s (natDegree G)).eval G.cut =
      routedGraph p G.degree μ (routeMiddle G μ) := by
    simp only [routePass, Prog.eval_bind, Prog.eval_map, Search.Comp.eval_toProg]
    rw [← hst, htab, hdegR]
  refine ⟨?_, ?_⟩
  · rw [heval]
    have h := routed_quality G p μ hμ0 hμ1 hcharge
    exact h
  · have htc := cost_tabulate_le G.cut (fun az : V × V =>
      middleQuery (fun v => (natDegree G v : ℝ)) (routeNum p rows e m st.asg) m az.1 az.2)
      (routeLabels p st.C ×ˢ routeLabels p st.C).toList (c := 6 * (m + 1) ^ 2)
      (fun az _ => (middleQuery_spec G (fun v => (degree_eq_natDegree hG v).symm) hnum
        az.1 az.2).2.le)
    rw [length_toList, card_product] at htc
    have key : (routePass p b s (natDegree G)).cost G.cut ≤
        (T * (selCost V + recCost V) + recCost V * ∑ v ∈ rows, 2 ^ e v) +
          6 * (m + 1) ^ 2 * ((routeLabels p st.C).card * (routeLabels p st.C).card) := by
      simp only [routePass, Prog.cost_bind, Prog.cost_map, Search.Comp.cost_toProg]
      exact Nat.add_le_add hselcost htc
    have hL := card_routeLabels_le p st.C
    have hL' : (routeLabels p st.C).card ≤ T + (pinnedLabels p).card := by omega
    have hsq : 6 * (m + 1) ^ 2 * ((routeLabels p st.C).card * (routeLabels p st.C).card) ≤
        (T + (pinnedLabels p).card) ^ 2 * (6 * (m + 1) ^ 2) := by
      have h2 : (routeLabels p st.C).card * (routeLabels p st.C).card ≤
          (T + (pinnedLabels p).card) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul hL' hL'
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ h2
    exact key.trans (Nat.add_le_add_left hsq _)

end

end CutQueryComplexity.UnitGlobalMinCut
