import CutQueryComplexity.Rigidity.Factor

/-! # The transform and its diagonal action on quadratic products -/

set_option autoImplicit false
noncomputable section
namespace CutQueryComplexity.Rigidity.Wave
open Finset
variable {G : Type} [Fintype G] [AddCommGroup G] {n : ℕ} (W : Wave G)

def orient (x : Sites G n) (e : Pair n) : ℝ :=
  if 0 ≤ W.slope (x e.1.1) * W.slope (x e.1.2) then 1 else -1

theorem abs_orient (x : Sites G n) (e : Pair n) : |W.orient x e| = 1 := by
  unfold orient; split <;> norm_num

theorem orient_mul (x : Sites G n) (e : Pair n) :
    W.orient x e * (W.slope (x e.1.1) * W.slope (x e.1.2)) =
      |W.slope (x e.1.1)| * |W.slope (x e.1.2)| := by
  rw [← abs_mul]
  unfold orient
  split_ifs with h
  · rw [abs_of_nonneg h, one_mul]
  · rw [abs_of_neg (not_le.mp h), neg_one_mul]

def test (x : Sites G n) : (Sites G n → ℝ) →ₗ[ℝ] (Pair n → ℝ) where
  toFun f e := W.orient x e * diff (W.axis e.1.1)
    (diff (W.axis e.1.2) (solve W.axis W.δpos f)) x
  map_add' f g := by
    funext e
    simp only [map_add, diff, Pi.add_apply]
    ring
  map_smul' c f := by
    funext e
    simp only [map_smul, diff, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

def T (x : Sites G n) := (W.test x).comp (W.lift n)

theorem test_apply (x : Sites G n) (f : Sites G n → ℝ) (e : Pair n) :
    W.test x f e = W.orient x e * diff (W.axis e.1.1)
      (diff (W.axis e.1.2) (solve W.axis W.δpos f)) x := rfl

theorem T_const (x : Sites G n) (b : ℝ) : W.T x (fun _ => b) = 0 := by
  have hc : solve W.axis W.δpos (fun _ : Sites G n => b) = fun _ => b / W.δ := by
    apply op_inj (W.axis (n := n)) W.δpos
    rw [op_solve]
    funext y
    rw [op_apply]
    have hz (i : Fin n) : lap (W.axis i) (fun _ => b/W.δ) y = 0 := by unfold lap; ring
    simp only [hz, sum_const_zero, add_zero]
    field_simp [W.δpos.ne']
  funext e
  simp [T, W.lift_const, W.test_apply, hc, diff]

theorem T_on (x : Sites G n) (e : Pair n) :
    W.T x ((products n).col e) e =
      |W.slope (x e.1.1)| * |W.slope (x e.1.2)| / W.scale := by
  simp only [T, LinearMap.comp_apply, test_apply, solve_pair, ← orient_mul]
  have hn := e.property.ne
  simp [diff, axis, slope, hn, hn.symm, div_eq_mul_inv]
  ring

theorem T_off (x : Sites G n) (e f : Pair n) (h : e ≠ f) :
    W.T x ((products n).col f) e = 0 := by
  have hc : (f.1.1 ≠ e.1.1 ∧ f.1.2 ≠ e.1.1) ∨
      (f.1.1 ≠ e.1.2 ∧ f.1.2 ≠ e.1.2) := by
    by_contra! k
    apply h
    have he := e.property
    have hf := f.property
    apply Subtype.ext
    apply Prod.ext <;> omega
  simp only [T, LinearMap.comp_apply, test_apply, solve_pair, diff]
  rcases hc with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> simp [axis, h1, h2]

theorem T_cap (x : Sites G n) (e : Pair n) : |W.T x ((products n).col e) e| ≤ 1/2 := by
  rw [W.T_on, abs_of_nonneg (div_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    W.scale_pos.le), div_le_iff₀ W.scale_pos]
  have hi : |W.slope (x e.1.1)|^2 ≤ W.l := by rw [sq_abs]; exact W.grad _
  have hj : |W.slope (x e.1.2)|^2 ≤ W.l := by rw [sq_abs]; exact W.grad _
  unfold scale
  nlinarith [W.δpos, sq_nonneg (|W.slope (x e.1.1)| - |W.slope (x e.1.2)|)]

def gamma := ((∑ y, |W.slope y|) / Fintype.card G)^2 / W.scale

theorem gamma_lower : 19/100 ≤ W.gamma := by
  rw [gamma, le_div_iff₀ W.scale_pos]
  have h : W.scale = 201/100*W.l := by unfold scale δ; ring
  rw [h]
  exact W.variation

theorem pair_sum (e : Pair n) (b : G → ℝ) :
    (∑ x : Sites G n, b (x e.1.1) * b (x e.1.2)) =
      (Fintype.card (Sites G n) : ℝ) * ((∑ y, b y) / Fintype.card G)^2 := by
  let c (i : Fin n) (y : G) := (if i = e.1.1 then b y else 1) *
      (if i = e.1.2 then b y else 1)
  have hc (x : Sites G n) : b (x e.1.1)*b (x e.1.2) = ∏ i, c i (x i) := by
    simp only [c, prod_mul_distrib]
    simp
  let r := (∑ y, b y) / Fintype.card G
  have hg : (Fintype.card G : ℝ) ≠ 0 := by positivity
  have hs (i : Fin n) : ∑ y, c i y = (Fintype.card G : ℝ) *
      ((if i = e.1.1 then r else 1)*(if i = e.1.2 then r else 1)) := by
    by_cases hi : i = e.1.1
    · subst i; simp [c, r, e.property.ne]; field_simp
    by_cases hj : i = e.1.2
    · subst i; simp [c, r, e.property.ne.symm]; field_simp
    · simp [c, hi, hj]
  simp_rw [hc]
  rw [← Fintype.prod_sum c]
  simp only [hs, prod_mul_distrib]
  simp [r, Sites, sq]

theorem T_sum (e : Pair n) : ∑ x, W.T x ((products n).col e) e =
    (Fintype.card (Sites G n) : ℝ) * W.gamma := by
  simp only [W.T_on, div_eq_mul_inv, ← sum_mul]
  rw [pair_sum e (fun y => |W.slope y|)]
  unfold gamma
  ring

end CutQueryComplexity.Rigidity.Wave
