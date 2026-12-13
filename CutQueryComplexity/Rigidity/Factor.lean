import CutQueryComplexity.Rigidity.Wave

/-! # Factoring a pair of eigenfunctions through the resolvent -/

set_option autoImplicit false
noncomputable section
namespace CutQueryComplexity.Rigidity.Wave
open Finset
variable {G : Type} [Fintype G] [AddCommGroup G] {n : ℕ} (W : Wave G)

theorem solve_translate (a : Fin n → Sites G n) {d : ℝ} (hd : 0 < d)
    (f : Sites G n → ℝ) (s : Sites G n) :
    solve a hd (fun y => f (y + s)) = fun y => solve a hd f (y + s) := by
  apply op_inj a hd
  funext x
  rw [op_solve, op_translate, op_solve]

theorem factor (i j : Fin n) (hij : i ≠ j) (b : G → ℝ)
    (he : ∀ t, lap W.s b t = W.l * b t)
    (p : Sites G n → ℝ)
    (hi : ∀ x, p (x + W.axis i) = p x) (hj : ∀ x, p (x + W.axis j) = p x) :
    solve W.axis W.δpos (fun x => b (x i) * b (x j) * p x) =
      fun x => b (x i) * b (x j) * solve W.axis W.scale_pos p x := by
  let v := solve W.axis W.scale_pos p
  have plus (k : Fin n) (hk : ∀ x, p (x + W.axis k) = p x) (x : Sites G n) :
      v (x + W.axis k) = v x := by
    unfold v
    have hz := solve_translate W.axis W.scale_pos p (W.axis k)
    rw [show (fun y => p (y + W.axis k)) = p from funext hk] at hz
    exact (congrFun hz x).symm
  have minus (k : Fin n) (hk : ∀ x, p (x + W.axis k) = p x) (x : Sites G n) :
      v (x - W.axis k) = v x := by simpa using (plus k hk (x - W.axis k)).symm
  apply op_inj W.axis W.δpos
  rw [op_solve]
  funext x
  let B := b (x i)*b (x j)
  have hterm (k : Fin n) :
      lap (W.axis k) (fun y => b (y i)*b (y j)*v y) x =
      B * lap (W.axis k) v x +
      (if k = i then W.l*B*v x else 0) + (if k = j then W.l*B*v x else 0) := by
    by_cases hki : k = i
    · subst k
      have h := he (x i)
      unfold lap at h ⊢
      simp only [plus i hi, minus i hi]
      simp [axis, hij, hij.symm, B]
      linear_combination b (x j) * v x * h
    by_cases hkj : k = j
    · subst k
      have h := he (x j)
      unfold lap at h ⊢
      simp only [plus j hj, minus j hj]
      simp [axis, hij, hij.symm, B]
      linear_combination b (x i) * v x * h
    · simp [lap, B, axis, hki, hkj, Ne.symm hki, Ne.symm hkj]; ring
  change B * p x = op W.axis W.δ (fun y => b (y i) * b (y j) * v y) x
  rw [op_apply]
  simp only [hterm, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, ↓reduceIte]
  have hv : W.scale * v x + ∑ k, lap (W.axis k) v x = p x :=
    congrFun (op_solve W.axis W.scale_pos p) x
  rw [← hv]
  unfold scale B
  ring

theorem slope_eig (x : G) : lap W.s W.slope x = W.l * W.slope x := by
  have h := W.eig (x + W.s)
  have g := W.eig x
  simp only [slope, diff, lap, add_sub_cancel_right, sub_add_cancel] at h g ⊢
  linarith

theorem solve_pair (e : Pair n) :
    solve W.axis W.δpos (W.lift n ((products n).col e)) =
      fun x => W.y (x e.1.1) * W.y (x e.1.2) * (1 / W.scale) := by
  have hc : solve W.axis W.scale_pos (fun _ : Sites G n => 1) =
      fun _ => 1 / W.scale := by
    apply op_inj (W.axis (n := n)) W.scale_pos
    rw [op_solve]
    funext x
    rw [op_apply]
    have hz (i : Fin n) : lap (W.axis i) (fun _ => 1/W.scale) x = 0 := by
      unfold lap; ring
    simp only [hz, sum_const_zero, add_zero]
    simp [W.scale_pos.ne']
  have h := W.factor _ _ e.property.ne W.y W.eig (fun _ => 1) (fun _ => rfl) (fun _ => rfl)
  rw [hc] at h
  simp only [mul_one] at h
  rw [show W.lift n ((products n).col e) = _ from funext (W.lift_products e)]
  exact h

def rest (z : Cube n) (e : Pair n) (x : Sites G n) : ℝ :=
  ∏ k ∈ (univ.erase e.1.1).erase e.1.2, (1 + sign (z k)*W.y (x k))

theorem rest_nonneg (z : Cube n) (e : Pair n) : 0 ≤ W.rest z e :=
  fun x => prod_nonneg fun k _ => le_trans (by norm_num) (W.atom_factor z x k)

theorem rest_shift (z : Cube n) (e : Pair n) {i : Fin n}
    (hi : i = e.1.1 ∨ i = e.1.2) (x : Sites G n) :
    W.rest z e (x + W.axis i) = W.rest z e x := by
  apply prod_congr rfl
  intro k hk
  have hn : k ≠ i := by
    rcases hi with h | h
    · exact h ▸ (mem_erase.mp (mem_erase.mp hk).2).1
    · exact h ▸ (mem_erase.mp hk).1
  simp [axis, hn]

theorem atom_pair (z : Cube n) (e : Pair n) (x : Sites G n) :
    W.atom z x = (1 + sign (z e.1.1)*W.y (x e.1.1)) *
      ((1 + sign (z e.1.2)*W.y (x e.1.2)) * W.rest z e x) := by
  unfold atom rest
  rw [← mul_prod_erase _ _ (mem_univ e.1.1), ← mul_prod_erase _ _
    (mem_erase.mpr ⟨e.property.ne.symm, mem_univ e.1.2⟩)]

theorem diff_atom (z : Cube n) (e : Pair n) :
    diff (W.axis e.1.1) (diff (W.axis e.1.2) (W.atom z)) =
    (products n z e) • (fun x => W.slope (x e.1.1) * W.slope (x e.1.2) * W.rest z e x) := by
  funext x
  have hn := e.property.ne
  simp only [diff, W.atom_pair z e, W.rest_shift z e (Or.inl rfl),
    W.rest_shift z e (Or.inr rfl), Pi.smul_apply, smul_eq_mul]
  simp [axis, hn, hn.symm, products, slope, diff]
  ring

theorem mixed_atom (z : Cube n) (e : Pair n) (x : Sites G n) :
    diff (W.axis e.1.1) (diff (W.axis e.1.2) (solve W.axis W.δpos (W.atom z))) x =
    products n z e * (W.slope (x e.1.1) * W.slope (x e.1.2) *
      solve W.axis W.scale_pos (W.rest z e) x) := by
  have h (f : Sites G n → ℝ) (s : Sites G n) :
      diff s (solve W.axis W.δpos f) = solve W.axis W.δpos (diff s f) := by
    apply op_inj (W.axis (n := n)) W.δpos
    rw [op_diff, op_solve, op_solve]
  rw [h, h, W.diff_atom, map_smul, W.factor _ _ e.property.ne W.slope W.slope_eig
    (W.rest z e) (W.rest_shift z e (Or.inl rfl)) (W.rest_shift z e (Or.inr rfl))]
  rfl

end CutQueryComplexity.Rigidity.Wave
