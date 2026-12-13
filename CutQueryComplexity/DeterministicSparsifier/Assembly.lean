import CutQueryComplexity.DeterministicSparsifier.Middle
import CutQueryComplexity.DeterministicSparsifier.Energy

/-! # Assembling the routed graph (det-sparsifier.tex, Section 4.4, Lemma 12)

Every residual edge `uv ∈ R_ij` is routed along the paths `u, a, b, v` with weights
`w(u,v) p_u(a) p_v(b)`. For a real potential `ξ` on `V` write
`S_x = Σ_a p_x(a) (ξ_x − ξ_a)²` (`outerSq`) and `M(u,v) = Σ_{a,b} p_u(a) p_v(b) (ξ_a − ξ_b)²`
(`midSq`). Then

* `quad_outer : E_{F_ij}(ξ) = Σ_x d_x^{ij} S_x = ½ Σ_{u,v} R_ij(u,v) (S_u + S_v)`;
* `quad_midDiag`, `quad_midOff : E_{Q_ij}(ξ') = ½ Σ_{u,v} R_ij(u,v) M(u,v)`, where `ξ' = ξ` for
  `i = j` and `ξ' = Sum.elim ξ ξ` (equal on the two copies) for `i < j`;
* `path_lower`, `path_upper`: Lemma 5 (`three_edge_path`) applied to every path `u, a, b, v`
  (endpoint difference `Δ = ξ_u − ξ_v`, outer differences `ξ_u − ξ_a` and `ξ_b − ξ_v`) and summed
  with the weights `p_u(a) p_v(b)`:
  `(ξ_u − ξ_v)² ≤ 3 (S_u + M(u,v) + S_v)` and `M(u,v) ≤ 3 (ξ_u − ξ_v)² + 3 (S_u + S_v)`.

Summing over the edges gives `E_{R_ij} ≤ 3 (E_{F_ij} + E_{Q_ij})` (`routed_lower`) and
`E_{Q_ij} ≤ 3 E_{R_ij} + 3 E_{F_ij}` (`routed_upper`). The load bound `eq:load` gives
`E_{F_ij} ≤ 2 max(ℓ_i, ℓ_j) E_G` (`quad_outer_le`): an input edge is charged from both of its
endpoints, and attachments are charged to `G` even when the edge lies in `K`. Finally
`G = K + Σ_{1 ≤ i ≤ j ≤ h} R_ij` (`w_eq_K_add_pairs`, `quad_decomp`).

**Lemma 12** (`lem:assembly`, `assembly`): for all explicit graphs `Q̂_ii` on `V` and `Q̂_ij`
(`i < j`) on `V ⊕ V` with `Q_ij ⪯ Q̂_ij ⪯ B_ij Q_ij` and `B_ij ≥ 1`, the graph
`J = K + 3 Σ_{1 ≤ i ≤ j ≤ h} (F_ij + Q̂_ij)` (`routedJ`, the copies of `Q̂_ij`, `i < j`, identified
by `proj`) satisfies `G ⪯ J ⪯ (1 + Σ_{i ≤ j} B_ij (9 + 24 max(ℓ_i, ℓ_j))) G` (`eq:routing`).

Deviation from the paper's statement: the hypothesis `0 ≤ ℓ_i` for `1 ≤ i ≤ h` is explicit
(the paper's loads `eq:load` are positive by definition; without it the bound can fail).
-/

set_option autoImplicit false

namespace CutQueryComplexity.DeterministicSparsifier.Routing

open Finset

noncomputable section

/-! ## Quadratic forms of weight tables -/

section QuadForm

variable {V : Type} [Fintype V]

/-- The quadratic form `½ Σ_{u,v} f(u,v) (ξ_u − ξ_v)²` of a weight table; `quad H = qform H.w`. -/
def qform (f : V → V → ℝ) (ξ : V → ℝ) : ℝ := (∑ u, ∑ v, f u v * (ξ u - ξ v) ^ 2) / 2

theorem quad_eq_qform (H : WeightedGraph V) (ξ : V → ℝ) : quad H ξ = qform H.w ξ := rfl

theorem qform_add (f g : V → V → ℝ) (ξ : V → ℝ) :
    qform (fun u v => f u v + g u v) ξ = qform f ξ + qform g ξ := by
  unfold qform
  rw [← add_div, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun v _ => by ring

theorem qform_smul (c : ℝ) (f : V → V → ℝ) (ξ : V → ℝ) :
    qform (fun u v => c * f u v) ξ = c * qform f ξ := by
  unfold qform
  rw [mul_div_assoc', mul_sum]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun v _ => by ring

theorem qform_sum {ι : Type} (s : Finset ι) (f : ι → V → V → ℝ) (ξ : V → ℝ) :
    qform (fun u v => ∑ k ∈ s, f k u v) ξ = ∑ k ∈ s, qform (f k) ξ := by
  unfold qform
  rw [← sum_div]
  congr 1
  simp only [sum_mul]
  calc ∑ u, ∑ v, ∑ k ∈ s, f k u v * (ξ u - ξ v) ^ 2
      = ∑ u, ∑ k ∈ s, ∑ v, f k u v * (ξ u - ξ v) ^ 2 := sum_congr rfl fun u _ => sum_comm
    _ = ∑ k ∈ s, ∑ u, ∑ v, f k u v * (ξ u - ξ v) ^ 2 := sum_comm

theorem quad_nonneg_aux (H : WeightedGraph V) (ξ : V → ℝ) : 0 ≤ quad H ξ :=
  div_nonneg (sum_nonneg fun u _ => sum_nonneg fun v _ =>
    mul_nonneg (H.nonneg u v) (sq_nonneg _)) (by norm_num)

theorem quad_le_of_w_le {H H' : WeightedGraph V} (h : ∀ u v, H.w u v ≤ H'.w u v) (ξ : V → ℝ) :
    quad H ξ ≤ quad H' ξ :=
  div_le_div_of_nonneg_right (sum_le_sum fun u _ => sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_right (h u v) (sq_nonneg _)) (by norm_num)

/-- Loops do not contribute to the quadratic form. -/
theorem quad_eq_of_offdiag [DecidableEq V] (H : WeightedGraph V) (f : V → V → ℝ)
    (h : ∀ u v, u ≠ v → H.w u v = f u v) (ξ : V → ℝ) : quad H ξ = qform f ξ := by
  unfold quad qform
  congr 1
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  by_cases huv : u = v
  · subst huv
    simp
  · rw [h u v huv]

end QuadForm

/-! ## The pairs of types and the assembled graph -/

section Assemble

variable {V : Type}

/-- The pairs of types `1 ≤ i ≤ j ≤ h`. -/
def pairs (h : ℕ) : Finset (ℕ × ℕ) := (Icc 1 h ×ˢ Icc 1 h).filter fun p => p.1 ≤ p.2

theorem mem_pairs {h : ℕ} {p : ℕ × ℕ} : p ∈ pairs h ↔ 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ h := by
  simp only [pairs, mem_filter, mem_product, mem_Icc]
  omega

/-- `K + 3 Σ_{1 ≤ i ≤ j ≤ h} (F_ij + M_ij)` for families `F`, `M` of graphs on `V`. -/
def assemble (K : WeightedGraph V) (h : ℕ) (F M : ℕ → ℕ → WeightedGraph V) :
    WeightedGraph V where
  w u v := K.w u v + 3 * ∑ p ∈ pairs h, ((F p.1 p.2).w u v + (M p.1 p.2).w u v)
  symm u v := by
    rw [K.symm u v]
    congr 2
    exact sum_congr rfl fun p _ => by rw [(F p.1 p.2).symm u v, (M p.1 p.2).symm u v]
  nonneg u v := add_nonneg (K.nonneg u v) (mul_nonneg (by norm_num)
    (sum_nonneg fun p _ => add_nonneg ((F p.1 p.2).nonneg u v) ((M p.1 p.2).nonneg u v)))
  diag v := by simp [WeightedGraph.diag]

/-- The assembled graph depends only on the members of the families at the pairs
`1 ≤ i ≤ j ≤ h`. -/
theorem assemble_congr (K : WeightedGraph V) (h : ℕ) {F F' M M' : ℕ → ℕ → WeightedGraph V}
    (hF : ∀ p ∈ pairs h, F p.1 p.2 = F' p.1 p.2) (hM : ∀ p ∈ pairs h, M p.1 p.2 = M' p.1 p.2) :
    assemble K h F M = assemble K h F' M' := by
  ext u v
  change K.w u v + 3 * ∑ p ∈ pairs h, ((F p.1 p.2).w u v + (M p.1 p.2).w u v) =
    K.w u v + 3 * ∑ p ∈ pairs h, ((F' p.1 p.2).w u v + (M' p.1 p.2).w u v)
  congr 2
  exact sum_congr rfl fun p hp => by rw [hF p hp, hM p hp]

theorem quad_assemble [Fintype V] (K : WeightedGraph V) (h : ℕ) (F M : ℕ → ℕ → WeightedGraph V)
    (ξ : V → ℝ) :
    quad (assemble K h F M) ξ =
      quad K ξ + 3 * ∑ p ∈ pairs h, (quad (F p.1 p.2) ξ + quad (M p.1 p.2) ξ) := by
  rw [quad_eq_qform]
  change qform (fun u v => K.w u v +
    3 * ∑ p ∈ pairs h, ((F p.1 p.2).w u v + (M p.1 p.2).w u v)) ξ = _
  rw [qform_add, qform_smul, qform_sum]
  simp only [qform_add, quad_eq_qform]

variable [DecidableEq V]

/-- The middle graph of the pair `(i, j)` as a graph on `V`: `Q̂_ii` itself for `i = j`, and
`Q̂_ij` with its two copies identified with the original labels (`proj`) for `i ≠ j`. -/
def midOnV (Qd : ℕ → WeightedGraph V) (Qo : ℕ → ℕ → WeightedGraph (V ⊕ V)) (i j : ℕ) :
    WeightedGraph V :=
  if i = j then Qd i else proj (Qo i j)

variable [Fintype V]

/-- The graph `J = K + 3 Σ_{1 ≤ i ≤ j ≤ h} (F_ij + Q̂_ij)` of Lemma 12, for explicit graphs
`Q̂_ii = Qd i` on `V` and `Q̂_ij = Qo i j` on `V ⊕ V` (`i < j`). -/
def routedJ (G : WeightedGraph V) (D : RouteData V) (Qd : ℕ → WeightedGraph V)
    (Qo : ℕ → ℕ → WeightedGraph (V ⊕ V)) : WeightedGraph V :=
  assemble D.K D.h (outer G D) (midOnV Qd Qo)

end Assemble

/-! ## Energies of the routed paths -/

section Energy

variable {V : Type} [Fintype V] [DecidableEq V] {G : WeightedGraph V} {D : RouteData V}
  {ℓ : ℕ → ℝ}

/-- `S_x = Σ_a p_x(a) (ξ_x − ξ_a)²`: the outer energy of `x` per unit of degree. -/
def outerSq (D : RouteData V) (ξ : V → ℝ) (x : V) : ℝ := ∑ a, D.p x a * (ξ x - ξ a) ^ 2

/-- `M(u, v) = Σ_{a, b} p_u(a) p_v(b) (ξ_a − ξ_b)²`: the middle energy of the edge `uv` per unit
of weight. -/
def midSq (D : RouteData V) (ξ : V → ℝ) (u v : V) : ℝ :=
  ∑ a, ∑ b, D.p u a * D.p v b * (ξ a - ξ b) ^ 2

omit [DecidableEq V] in
theorem midSq_symm (D : RouteData V) (ξ : V → ℝ) (u v : V) : midSq D ξ u v = midSq D ξ v u := by
  unfold midSq
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

omit [DecidableEq V] in
/-- Lemma 5 (`lem:path`, lower bound) summed over the paths `u, a, b, v` of one edge with the
weights `p_u(a) p_v(b)`: `(ξ_u − ξ_v)² ≤ 3 (S_u + M(u,v) + S_v)`. -/
theorem path_lower (hD : D.Valid G ℓ) {u v : V} (hu : 1 ≤ D.type u) (hv : 1 ≤ D.type v)
    (ξ : V → ℝ) : (ξ u - ξ v) ^ 2 ≤ 3 * (outerSq D ξ u + midSq D ξ u v + outerSq D ξ v) := by
  have key : ∀ a b, D.p u a * D.p v b * ((ξ u - ξ v) ^ 2 / 3) ≤
      D.p u a * D.p v b * (ξ u - ξ a) ^ 2 + D.p u a * D.p v b * (ξ a - ξ b) ^ 2 +
        D.p u a * D.p v b * (ξ b - ξ v) ^ 2 := by
    intro a b
    have h := three_edge_path_lower (ξ u - ξ v) (ξ u - ξ a) (ξ b - ξ v)
    have he : ξ u - ξ v - (ξ u - ξ a) - (ξ b - ξ v) = ξ a - ξ b := by ring
    rw [he] at h
    have hm := mul_le_mul_of_nonneg_left h (mul_nonneg (hD.p_nonneg u a) (hD.p_nonneg v b))
    linarith
  have hs := sum_le_sum fun a (_ : a ∈ univ) => sum_le_sum fun b (_ : b ∈ univ) => key a b
  simp only [sum_add_distrib] at hs
  have hc := UnitGlobalMinCut.sum_sum_right (D.p u) (D.p v) (fun _ => (ξ u - ξ v) ^ 2 / 3)
  have h1 := UnitGlobalMinCut.sum_sum_left (D.p u) (D.p v) (fun a => (ξ u - ξ a) ^ 2)
  have h3 := UnitGlobalMinCut.sum_sum_right (D.p u) (D.p v) (fun b => (ξ b - ξ v) ^ 2)
  rw [← sum_mul, hD.p_sum u hu, hD.p_sum v hv] at hc
  rw [hD.p_sum v hv] at h1
  rw [hD.p_sum u hu] at h3
  have h3' : ∑ b, D.p v b * (ξ b - ξ v) ^ 2 = outerSq D ξ v :=
    sum_congr rfl fun b _ => by ring
  rw [hc, h1, h3, h3'] at hs
  unfold outerSq midSq
  unfold outerSq at hs
  linarith

omit [DecidableEq V] in
/-- Lemma 5 (`lem:path`, upper bound on the middle edge) summed over the paths of one edge:
`M(u,v) ≤ 3 (ξ_u − ξ_v)² + 3 (S_u + S_v)`. -/
theorem path_upper (hD : D.Valid G ℓ) {u v : V} (hu : 1 ≤ D.type u) (hv : 1 ≤ D.type v)
    (ξ : V → ℝ) : midSq D ξ u v ≤ 3 * (ξ u - ξ v) ^ 2 + 3 * (outerSq D ξ u + outerSq D ξ v) := by
  have key : ∀ a b, D.p u a * D.p v b * (ξ a - ξ b) ^ 2 ≤
      D.p u a * D.p v b * (3 * (ξ u - ξ v) ^ 2) + 3 * (D.p u a * D.p v b * (ξ u - ξ a) ^ 2) +
        3 * (D.p u a * D.p v b * (ξ b - ξ v) ^ 2) := by
    intro a b
    have h := three_edge_path_upper (ξ u - ξ v) (ξ u - ξ a) (ξ b - ξ v)
    have he : ξ u - ξ v - (ξ u - ξ a) - (ξ b - ξ v) = ξ a - ξ b := by ring
    rw [he] at h
    have hm := mul_le_mul_of_nonneg_left h (mul_nonneg (hD.p_nonneg u a) (hD.p_nonneg v b))
    nlinarith [mul_nonneg (mul_nonneg (hD.p_nonneg u a) (hD.p_nonneg v b)) (sq_nonneg (ξ u - ξ a)),
      mul_nonneg (mul_nonneg (hD.p_nonneg u a) (hD.p_nonneg v b)) (sq_nonneg (ξ b - ξ v))]
  have hs := sum_le_sum fun a (_ : a ∈ univ) => sum_le_sum fun b (_ : b ∈ univ) => key a b
  simp only [sum_add_distrib, ← mul_sum] at hs
  have hc := UnitGlobalMinCut.sum_sum_right (D.p u) (D.p v) (fun _ => 3 * (ξ u - ξ v) ^ 2)
  have h1 := UnitGlobalMinCut.sum_sum_left (D.p u) (D.p v) (fun a => (ξ u - ξ a) ^ 2)
  have h3 := UnitGlobalMinCut.sum_sum_right (D.p u) (D.p v) (fun b => (ξ b - ξ v) ^ 2)
  rw [← sum_mul, hD.p_sum u hu, hD.p_sum v hv] at hc
  rw [hD.p_sum v hv] at h1
  rw [hD.p_sum u hu] at h3
  have h3' : ∑ b, D.p v b * (ξ b - ξ v) ^ 2 = outerSq D ξ v :=
    sum_congr rfl fun b _ => by ring
  rw [hc, h1, h3, h3'] at hs
  unfold outerSq midSq
  unfold outerSq at hs
  linarith

/-- The energy of the outer graph of a nonnegative degree table:
`E_F(ξ) = Σ_x d_x Σ_a p_x(a) (ξ_x − ξ_a)²`. -/
theorem quad_outerOf (hD : D.Valid G ℓ) {d : V → ℝ} (hd : ∀ v, 0 ≤ d v) (ξ : V → ℝ) :
    quad (outerOf D d) ξ = ∑ x, d x * outerSq D ξ x := by
  rw [quad_eq_of_offdiag (outerOf D d) (fun x y => d x * D.p x y + d y * D.p y x)
    (fun x y hxy => outerOf_w hD hd hxy)]
  unfold qform
  have h1 : ∑ x, ∑ y, d x * D.p x y * (ξ x - ξ y) ^ 2 = ∑ x, d x * outerSq D ξ x := by
    refine sum_congr rfl fun x _ => ?_
    rw [outerSq, mul_sum]
    exact sum_congr rfl fun y _ => by ring
  have h2 : ∑ x, ∑ y, d y * D.p y x * (ξ x - ξ y) ^ 2 = ∑ x, d x * outerSq D ξ x := by
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [outerSq, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  simp only [add_mul, sum_add_distrib, h1, h2]
  ring

/-- `E_{F_ij}(ξ) = Σ_x d_x^{ij} S_x = ½ Σ_{u,v} R_ij(u,v) (S_u + S_v)`. -/
theorem quad_outer (hD : D.Valid G ℓ) (i j : ℕ) (ξ : V → ℝ) :
    quad (outer G D i j) ξ =
      (∑ u, ∑ v, (pairGraph G D i j).w u v * (outerSq D ξ u + outerSq D ξ v)) / 2 := by
  rw [outer, quad_outerOf hD (pairDeg_nonneg i j), UnitGlobalMinCut.degree_sum_sep]
  unfold pairDeg
  ring

/-- `E_{Q_ii}(ξ) = ½ Σ_{u,v} R_ii(u,v) M(u,v)`. -/
theorem quad_midDiag (hD : D.Valid G ℓ) (i : ℕ) (ξ : V → ℝ) :
    quad (midDiag G D i) ξ = (∑ u, ∑ v, (pairGraph G D i i).w u v * midSq D ξ u v) / 2 := by
  rw [quad_eq_of_offdiag (midDiag G D i) (midWeight G D i i) (fun a b hab => midDiag_w hD i hab)]
  unfold qform
  congr 1
  rw [sum_pairGraph_diag]
  unfold midWeight midSq
  simp only [sum_mul, mul_sum]
  rw [UnitGlobalMinCut.sum_comm4]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun a _ =>
    sum_congr rfl fun b _ => by ring

omit [DecidableEq V] in
/-- The middle energy of the edges between `V_i` and `V_j`:
`Σ_{a,b} W(a,b) (ξ_a − ξ_b)² = Σ_{u ∈ V_i} Σ_{v ∈ V_j} R(u,v) M(u,v)`. -/
theorem sum_midWeight_sq (i j : ℕ) (ξ : V → ℝ) :
    ∑ a, ∑ b, midWeight G D i j a b * (ξ a - ξ b) ^ 2 =
      ∑ u ∈ typeSet D i, ∑ v ∈ typeSet D j, (G.subtract D.K).w u v * midSq D ξ u v := by
  unfold midWeight midSq
  simp only [sum_mul, mul_sum]
  rw [UnitGlobalMinCut.sum_comm4]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun a _ =>
    sum_congr rfl fun b _ => by ring

omit [DecidableEq V] in
/-- `E_{Q_ij}(ξ') = ½ Σ_{u,v} R_ij(u,v) M(u,v)` for `i ≠ j`, at the potential `ξ'` equal to `ξ`
on both copies. -/
theorem quad_midOff (hD : D.Valid G ℓ) {i j : ℕ} (hij : i ≠ j) (ξ : V → ℝ) :
    quad (midOff G D i j) (Sum.elim ξ ξ) =
      (∑ u, ∑ v, (pairGraph G D i j).w u v * midSq D ξ u v) / 2 := by
  unfold quad
  congr 1
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, midOff_w_inl_inl,
    midOff_w_inr_inr, midOff_w_inl_inr hD, midOff_w_inr_inl hD, zero_mul, sum_const_zero,
    zero_add, add_zero]
  rw [sum_pairGraph_off hij, sum_midWeight_sq]
  congr 1
  have hsq : ∑ y, ∑ x, midWeight G D i j y x * (ξ x - ξ y) ^ 2 =
      ∑ y, ∑ x, midWeight G D i j y x * (ξ y - ξ x) ^ 2 :=
    sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring
  rw [sum_comm, hsq, sum_midWeight_sq, sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by
    rw [(G.subtract D.K).symm, midSq_symm]

omit [DecidableEq V] in
theorem midSq_nonneg (hD : D.Valid G ℓ) (ξ : V → ℝ) (u v : V) : 0 ≤ midSq D ξ u v :=
  sum_nonneg fun a _ => sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hD.p_nonneg u a) (hD.p_nonneg v b)) (sq_nonneg _)

omit [Fintype V] [DecidableEq V] in
theorem pairGraph_ne_zero {i j : ℕ} {u v : V} (h : (pairGraph G D i j).w u v ≠ 0) :
    (G.subtract D.K).w u v ≠ 0 := by
  intro h0
  apply h
  change (if TypePair D i j u v then (G.subtract D.K).w u v else 0) = 0
  split_ifs
  · exact h0
  · rfl

/-- The middle energy `½ Σ_{u,v} R_ij(u,v) M(u,v)` of the pair `(i, j)`: the energy of `Q_ij`
(`quad_midDiag`, `quad_midOff`). -/
def midEnergy (G : WeightedGraph V) (D : RouteData V) (i j : ℕ) (ξ : V → ℝ) : ℝ :=
  (∑ u, ∑ v, (pairGraph G D i j).w u v * midSq D ξ u v) / 2

omit [DecidableEq V] in
theorem midEnergy_nonneg (hD : D.Valid G ℓ) (i j : ℕ) (ξ : V → ℝ) :
    0 ≤ midEnergy G D i j ξ :=
  div_nonneg (sum_nonneg fun u _ => sum_nonneg fun v _ =>
    mul_nonneg ((pairGraph G D i j).nonneg u v) (midSq_nonneg hD ξ u v)) (by norm_num)

/-- The lower bound of Lemma 5 summed over all routed paths of `R_ij`:
`E_{R_ij} ≤ 3 (E_{F_ij} + E_{Q_ij})`. -/
theorem routed_lower (hD : D.Valid G ℓ) (i j : ℕ) (ξ : V → ℝ) :
    quad (pairGraph G D i j) ξ ≤ 3 * (quad (outer G D i j) ξ + midEnergy G D i j ξ) := by
  rw [quad_outer hD, midEnergy]
  unfold quad
  have hterm : ∀ u v, (pairGraph G D i j).w u v * (ξ u - ξ v) ^ 2 ≤
      3 * ((pairGraph G D i j).w u v * (outerSq D ξ u + outerSq D ξ v)) +
        3 * ((pairGraph G D i j).w u v * midSq D ξ u v) := by
    intro u v
    by_cases h : (pairGraph G D i j).w u v = 0
    · rw [h]
      simp
    · have hR := pairGraph_ne_zero h
      have hl := path_lower hD (one_le_type_left hD hR) (one_le_type_right hD hR) ξ
      have := mul_le_mul_of_nonneg_left hl ((pairGraph G D i j).nonneg u v)
      linarith
  have hs := sum_le_sum fun u (_ : u ∈ univ) => sum_le_sum fun v (_ : v ∈ univ) => hterm u v
  simp only [sum_add_distrib, ← mul_sum] at hs
  linarith

/-- The upper bound of Lemma 5 summed over all routed paths of `R_ij`:
`E_{Q_ij} ≤ 3 E_{R_ij} + 3 E_{F_ij}`. -/
theorem routed_upper (hD : D.Valid G ℓ) (i j : ℕ) (ξ : V → ℝ) :
    midEnergy G D i j ξ ≤ 3 * quad (pairGraph G D i j) ξ + 3 * quad (outer G D i j) ξ := by
  rw [quad_outer hD, midEnergy]
  unfold quad
  have hterm : ∀ u v, (pairGraph G D i j).w u v * midSq D ξ u v ≤
      3 * ((pairGraph G D i j).w u v * (ξ u - ξ v) ^ 2) +
        3 * ((pairGraph G D i j).w u v * (outerSq D ξ u + outerSq D ξ v)) := by
    intro u v
    by_cases h : (pairGraph G D i j).w u v = 0
    · rw [h]
      simp
    · have hR := pairGraph_ne_zero h
      have hl := path_upper hD (one_le_type_left hD hR) (one_le_type_right hD hR) ξ
      have := mul_le_mul_of_nonneg_left hl ((pairGraph G D i j).nonneg u v)
      linarith
  have hs := sum_le_sum fun u (_ : u ∈ univ) => sum_le_sum fun v (_ : v ∈ univ) => hterm u v
  simp only [sum_add_distrib, ← mul_sum] at hs
  linarith

/-- The load bound gives `F_ij ⪯ 2 max(ℓ_i, ℓ_j) G`: the outer edge `va` carries
`d_v^{ij} p_v(a) ≤ d^R_v p_v(a) ≤ ℓ_{type v} w_G(v,a)` (`eq:load`), charged to `G` even when `va`
lies in `K`; an input edge is charged from both of its endpoints, whence the factor `2`. -/
theorem quad_outer_le (hD : D.Valid G ℓ) {i j : ℕ} (hℓ : 0 ≤ max (ℓ i) (ℓ j)) (ξ : V → ℝ) :
    quad (outer G D i j) ξ ≤ 2 * max (ℓ i) (ℓ j) * quad G ξ := by
  rw [outer, quad_outerOf hD (pairDeg_nonneg i j)]
  have hterm : ∀ x a, pairDeg G D i j x * D.p x a ≤ max (ℓ i) (ℓ j) * G.w x a := by
    intro x a
    by_cases hx : pairDeg G D i j x = 0
    · rw [hx, zero_mul]
      exact mul_nonneg hℓ (G.nonneg x a)
    · have htype := type_of_pairDeg_ne hx
      have hpos : 0 < (G.subtract D.K).degree x :=
        lt_of_lt_of_le (lt_of_le_of_ne (pairDeg_nonneg i j x) (Ne.symm hx)) (pairDeg_le i j x)
      have hℓx : ℓ (D.type x) ≤ max (ℓ i) (ℓ j) := by
        rcases htype with h | h
        · rw [h]; exact le_max_left _ _
        · rw [h]; exact le_max_right _ _
      calc pairDeg G D i j x * D.p x a ≤ (G.subtract D.K).degree x * D.p x a :=
            mul_le_mul_of_nonneg_right (pairDeg_le i j x) (hD.p_nonneg x a)
        _ ≤ ℓ (D.type x) * G.w x a := hD.load x a (hD.typed x hpos)
        _ ≤ max (ℓ i) (ℓ j) * G.w x a := mul_le_mul_of_nonneg_right hℓx (G.nonneg x a)
  calc ∑ x, pairDeg G D i j x * outerSq D ξ x
      = ∑ x, ∑ a, pairDeg G D i j x * D.p x a * (ξ x - ξ a) ^ 2 := by
        refine sum_congr rfl fun x _ => ?_
        rw [outerSq, mul_sum]
        exact sum_congr rfl fun a _ => by ring
    _ ≤ ∑ x, ∑ a, max (ℓ i) (ℓ j) * G.w x a * (ξ x - ξ a) ^ 2 :=
        sum_le_sum fun x _ => sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_right (hterm x a) (sq_nonneg _)
    _ = 2 * max (ℓ i) (ℓ j) * quad G ξ := by
        unfold quad
        simp only [mul_assoc, ← mul_sum]
        ring

omit [DecidableEq V] in
/-- `G = K + Σ_{1 ≤ i ≤ j ≤ h} R_ij` entrywise: `K ≤ G`, and every residual edge has endpoint
types in `[1, h]`, so it lies in exactly one `R_ij`. -/
theorem w_eq_K_add_pairs (hD : D.Valid G ℓ) (u v : V) :
    G.w u v = D.K.w u v + ∑ p ∈ pairs D.h, (pairGraph G D p.1 p.2).w u v := by
  have hR : (G.subtract D.K).w u v = ∑ p ∈ pairs D.h, (pairGraph G D p.1 p.2).w u v := by
    by_cases h : (G.subtract D.K).w u v = 0
    · rw [h]
      symm
      refine sum_eq_zero fun p _ => ?_
      change (if TypePair D p.1 p.2 u v then (G.subtract D.K).w u v else 0) = 0
      split_ifs
      · exact h
      · rfl
    · have hu := one_le_type_left hD h
      have hv := one_le_type_right hD h
      have hu' := hD.type_le u
      have hv' := hD.type_le v
      rw [sum_eq_single (min (D.type u) (D.type v), max (D.type u) (D.type v))]
      · change _ = if TypePair D _ _ u v then (G.subtract D.K).w u v else 0
        rw [ite_eq_left]
        unfold TypePair
        omega
      · intro p hp hne
        change (if TypePair D p.1 p.2 u v then (G.subtract D.K).w u v else 0) = 0
        rw [ite_eq_right]
        intro hT
        apply hne
        rw [mem_pairs] at hp
        unfold TypePair at hT
        refine Prod.ext ?_ ?_ <;> simp only <;> omega
      · intro hnot
        exfalso
        apply hnot
        rw [mem_pairs]
        simp only
        omega
  rw [← hR, subtract_w_eq hD]
  ring

omit [DecidableEq V] in
/-- `E_G = E_K + Σ_{1 ≤ i ≤ j ≤ h} E_{R_ij}`. -/
theorem quad_decomp (hD : D.Valid G ℓ) (ξ : V → ℝ) :
    quad G ξ = quad D.K ξ + ∑ p ∈ pairs D.h, quad (pairGraph G D p.1 p.2) ξ := by
  have hw : G.w = fun u v => D.K.w u v + ∑ p ∈ pairs D.h, (pairGraph G D p.1 p.2).w u v :=
    funext fun u => funext fun v => w_eq_K_add_pairs hD u v
  rw [quad_eq_qform, hw, qform_add, qform_sum]
  rfl

end Energy

/-! ## Lemma 12 -/

section Lemma12

variable {V : Type} [Fintype V] [DecidableEq V] {G : WeightedGraph V} {D : RouteData V}
  {ℓ : ℕ → ℝ}

/-- The middle graph of the pair `(i, j)` and its approximation `Q̂_ij`, both seen at the
potential `ξ` (equal on the two copies for `i < j`): `E_{Q_ij} ≤ E_{Q̂_ij} ≤ B_ij E_{Q_ij}`. -/
theorem midOnV_bounds (hD : D.Valid G ℓ) (Qd : ℕ → WeightedGraph V)
    (Qo : ℕ → ℕ → WeightedGraph (V ⊕ V)) (B : ℕ → ℕ → ℝ)
    (hQd : ∀ i, 1 ≤ i → i ≤ D.h → SpectralApprox (midDiag G D i) (Qd i) (B i i))
    (hQo : ∀ i j, 1 ≤ i → i < j → j ≤ D.h → SpectralApprox (midOff G D i j) (Qo i j) (B i j))
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hjh : j ≤ D.h) (ξ : V → ℝ) :
    midEnergy G D i j ξ ≤ quad (midOnV Qd Qo i j) ξ ∧
      quad (midOnV Qd Qo i j) ξ ≤ B i j * midEnergy G D i j ξ := by
  by_cases hd : i = j
  · subst hd
    rw [midOnV, ite_eq_left rfl, midEnergy, ← quad_midDiag hD]
    exact hQd i hi hjh ξ
  · rw [midOnV, ite_eq_right hd, quad_proj, midEnergy, ← quad_midOff hD hd]
    exact hQo i j hi (lt_of_le_of_ne hij hd) hjh (Sum.elim ξ ξ)

/-- **Lemma 12** (`lem:assembly`, `eq:routing`). Let `D` be valid routing data for `G` with
nonnegative loads `ℓ_i` (`eq:load`). Suppose that for every pair `1 ≤ i ≤ j ≤ h` an explicit graph
`Q̂_ij` on the vertex type of `Q_ij` (`Qd i` on `V` for `i = j`, `Qo i j` on `V ⊕ V` for `i < j`)
satisfies `Q_ij ⪯ Q̂_ij ⪯ B_ij Q_ij` with `B_ij ≥ 1`. Then
`J = K + 3 Σ_{1 ≤ i ≤ j ≤ h} (F_ij + Q̂_ij)` (the copies of `Q̂_ij`, `i < j`, identified) satisfies
`G ⪯ J ⪯ (1 + Σ_{1 ≤ i ≤ j ≤ h} B_ij (9 + 24 max(ℓ_i, ℓ_j))) G`. -/
theorem assembly (hD : D.Valid G ℓ) (hℓ : ∀ i, 1 ≤ i → i ≤ D.h → 0 ≤ ℓ i)
    (Qd : ℕ → WeightedGraph V) (Qo : ℕ → ℕ → WeightedGraph (V ⊕ V)) (B : ℕ → ℕ → ℝ)
    (hB : ∀ i j, 1 ≤ i → i ≤ j → j ≤ D.h → 1 ≤ B i j)
    (hQd : ∀ i, 1 ≤ i → i ≤ D.h → SpectralApprox (midDiag G D i) (Qd i) (B i i))
    (hQo : ∀ i j, 1 ≤ i → i < j → j ≤ D.h → SpectralApprox (midOff G D i j) (Qo i j) (B i j)) :
    SpectralApprox G (routedJ G D Qd Qo)
      (1 + ∑ p ∈ pairs D.h, B p.1 p.2 * (9 + 24 * max (ℓ p.1) (ℓ p.2))) := by
  intro ξ
  have hpair : ∀ p ∈ pairs D.h,
      quad (pairGraph G D p.1 p.2) ξ ≤
          3 * (quad (outer G D p.1 p.2) ξ + quad (midOnV Qd Qo p.1 p.2) ξ) ∧
        3 * (quad (outer G D p.1 p.2) ξ + quad (midOnV Qd Qo p.1 p.2) ξ) ≤
          B p.1 p.2 * (9 + 24 * max (ℓ p.1) (ℓ p.2)) * quad G ξ := by
    intro p hp
    obtain ⟨hi, hij, hjh⟩ := mem_pairs.mp hp
    obtain ⟨hm1, hm2⟩ := midOnV_bounds hD Qd Qo B hQd hQo hi hij hjh ξ
    have hlow := routed_lower hD p.1 p.2 ξ
    have hup := routed_upper hD p.1 p.2 ξ
    have hL : 0 ≤ max (ℓ p.1) (ℓ p.2) :=
      le_trans (hℓ p.2 (by omega) hjh) (le_max_right _ _)
    have hF := quad_outer_le hD hL ξ
    have hRG : quad (pairGraph G D p.1 p.2) ξ ≤ quad G ξ :=
      quad_le_of_w_le (fun u v => (pairGraph_w_le _ _ u v).trans (subtract_w_le hD u v)) ξ
    have hB1 := hB p.1 p.2 hi hij hjh
    have hF0 := quad_nonneg_aux (outer G D p.1 p.2) ξ
    have hG0 := quad_nonneg_aux G ξ
    refine ⟨by linarith, ?_⟩
    have h1 : B p.1 p.2 * midEnergy G D p.1 p.2 ξ ≤
        B p.1 p.2 * (3 * quad (pairGraph G D p.1 p.2) ξ + 3 * quad (outer G D p.1 p.2) ξ) :=
      mul_le_mul_of_nonneg_left hup (by linarith)
    have h2 : B p.1 p.2 * quad (pairGraph G D p.1 p.2) ξ ≤ B p.1 p.2 * quad G ξ :=
      mul_le_mul_of_nonneg_left hRG (by linarith)
    have h3 : B p.1 p.2 * quad (outer G D p.1 p.2) ξ ≤
        B p.1 p.2 * (2 * max (ℓ p.1) (ℓ p.2) * quad G ξ) :=
      mul_le_mul_of_nonneg_left hF (by linarith)
    have h4 : quad (outer G D p.1 p.2) ξ ≤ B p.1 p.2 * quad (outer G D p.1 p.2) ξ := by
      nlinarith
    nlinarith
  have hJ : quad (routedJ G D Qd Qo) ξ = quad D.K ξ +
      ∑ p ∈ pairs D.h, 3 * (quad (outer G D p.1 p.2) ξ + quad (midOnV Qd Qo p.1 p.2) ξ) := by
    rw [routedJ, quad_assemble, mul_sum]
  have hK : quad D.K ξ ≤ quad G ξ := quad_le_of_w_le hD.K_le ξ
  constructor
  · rw [quad_decomp hD ξ, hJ]
    have := sum_le_sum fun p hp => (hpair p hp).1
    linarith
  · rw [hJ, add_mul, one_mul, sum_mul]
    have := sum_le_sum fun p hp => (hpair p hp).2
    linarith

/-- The graph assembled from the degrees learned by `degreesQuery` on the honest oracle is the
graph `J` of Lemma 12. -/
theorem assemble_learned (hD : D.Valid G ℓ) (Qd : ℕ → WeightedGraph V)
    (Qo : ℕ → ℕ → WeightedGraph (V ⊕ V)) :
    assemble D.K D.h (fun i j => outerOf D ((degreesQuery D).eval G.cut i j)) (midOnV Qd Qo) =
      routedJ G D Qd Qo := by
  unfold routedJ
  refine assemble_congr _ _ (fun p hp => ?_) (fun p _ => rfl)
  obtain ⟨hi, hij, hjh⟩ := mem_pairs.mp hp
  change outerOf D _ = outerOf D (pairDeg G D p.1 p.2)
  congr 1
  funext v
  exact degreesQuery_eval hD hi (by omega) (by omega) hjh v

end Lemma12

end

end CutQueryComplexity.DeterministicSparsifier.Routing
