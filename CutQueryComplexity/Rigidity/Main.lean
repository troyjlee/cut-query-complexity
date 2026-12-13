import CutQueryComplexity.Rigidity.Restriction

/-! # Average L1 rigidity of Rademacher products and one-sided cut rank

We use a cyclic grid with 200,000 sites per coordinate. Its dimension is
arbitrary. Neither estimate contains the size of the grid. -/

set_option autoImplicit false
noncomputable section
namespace CutQueryComplexity.Rigidity
open Finset Matrix

variable {n : ℕ}

/-- A rank bound for approximation to the pair products. The shift is
free since the mixed differences kill constants. -/
theorem average_rigidity (A : Matrix (Cube n) (Pair n) ℝ) (b : Pair n → ℝ)
    {ε : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1)
    (hD : ∑ j, mass ((products n).col j - A.col j) ≤
      (Fintype.card (Pair n) : ℝ)*(1-ε)) :
    (Fintype.card (Pair n) : ℝ)*ε^3/600 ≤
      ((Matrix.of fun z e => A z e - b e).rank : ℝ) := by
  exact average_rigidity_pairs (Function.Embedding.refl _) A b hε h1 hD

def cuts (n : ℕ) : Matrix (Cube n) (Pair n) ℝ :=
  Matrix.of fun z e => (1 - products n z e)/2

theorem sum_products (e : Pair n) : ∑ z, products n z e = 0 := by
  let f (z : Cube n) (i : Fin n) := if i = e.1.1 then !(z i) else z i
  have hi : Function.Involutive f := by
    intro z
    funext i
    simp only [f]
    split <;> simp
  have h : ∑ z, products n z e = ∑ z, -(products n z e) := by
    apply Fintype.sum_equiv (hi.toPerm)
    intro z
    change products n z e = -products n (f z) e
    cases he : z e.1.1 <;> cases hd : z e.1.2 <;>
      simp [products, f, e.property.ne.symm, he, hd, sign]
  rw [sum_neg_distrib] at h
  linarith

variable {E : Type} [Fintype E]

omit [Fintype E] in
theorem one_sided_error (p : E ↪ Pair n) (X : Matrix (Cube n) E ℝ) (hx : ∀ z e, cuts n z (p e) ≤ X z e)
    (e : E) :
    mass ((products n).col (p e) - (Matrix.of fun z i => 1 - 2*X z i).col e) =
      2*(∑ z, X z e) / Fintype.card (Cube n) - 1 := by
  let A : Matrix (Cube n) E ℝ := Matrix.of fun z i => 1-2*X z i
  have h (z : Cube n) : |((products n).col (p e) - A.col e) z| =
      products n z (p e) - 1 + 2 * X z e := by
    have hn : (1 - products n z (p e)) / 2 ≤ X z e := hx z e
    change |products n z (p e) - (1 - 2 * X z e)| = _
    rw [abs_of_nonneg (by linarith)]
    ring
  change mass ((products n).col (p e) - A.col e) = _
  unfold mass
  simp only [h, sum_add_distrib, sum_sub_distrib, sum_products, sum_const,
    card_univ, nsmul_eq_mul, ← mul_sum]
  have hz : (0:ℝ) < Fintype.card (Cube n) := by positivity
  field_simp
  ring

/-- Even an *average* budget of (1-δ)m forces rank at least δ³m/75. -/
theorem one_sided_rank_pairs (p : E ↪ Pair n) (X : Matrix (Cube n) E ℝ) (hx : ∀ z e, cuts n z (p e) ≤ X z e)
    {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1/2)
    (hbudget : (∑ z, ∑ e, X z e) ≤
      Fintype.card (Cube n) * ((1-δ) * (Fintype.card E : ℝ))) :
    (Fintype.card E : ℝ) * δ^3 / 75 ≤ (X.rank : ℝ) := by
  let A : Matrix (Cube n) E ℝ := Matrix.of fun z i => 1-2*X z i
  have herr : ∑ e, mass ((products n).col (p e) - A.col e) ≤
      (Fintype.card E : ℝ)*(1-2*δ) := by
    unfold A
    simp only [one_sided_error p X hx, sum_sub_distrib, sum_const, card_univ,
      nsmul_eq_mul, mul_one, div_eq_mul_inv, ← sum_mul, ← mul_sum]
    rw [sum_comm (f := fun e z => X z e)]
    have hz : (0 : ℝ) < Fintype.card (Cube n) := by positivity
    field_simp
    linarith
  have hr := average_rigidity_pairs p A (fun _ => 1) (by linarith : 0 < 2*δ) (by linarith) herr
  have he : (Matrix.of fun z e => A z e - 1) = (-2 : ℝ) • X := by
    ext i j
    simp [A]
  rw [he, rank_smul_of_mem_nonZeroDivisors X
    (mem_nonZeroDivisors_of_ne_zero (by norm_num : (-2 : ℝ) ≠ 0))] at hr
  linarith

/-- Average budget on an arbitrary family of distinct pairs. -/
theorem rank_of_average_budget (p : E ↪ Pair n) (X : Matrix (Cube n) E ℝ)
    (hx : ∀ z e, cuts n z (p e) ≤ X z e)
    {B : ℝ} (hb : B < Fintype.card E)
    (hbudget : (∑ z, ∑ e, X z e) ≤ (Fintype.card (Cube n) : ℝ) * B) :
    (Fintype.card E : ℝ) * (1-B/Fintype.card E)^3/75 ≤ (X.rank : ℝ) := by
  let m : ℝ := Fintype.card E
  let N : ℝ := Fintype.card (Cube n)
  have hN : 0 < N := by unfold N; positivity
  have hu : (∑ z, ∑ e, X z e) ≤ N * B := hbudget
  have hl : N*(m/2) ≤ ∑ z, ∑ e, X z e := by
    rw [sum_comm (f := fun z e => X z e)]
    have h (e : E) : N/2 ≤ ∑ z, X z e := by
      have ht := sum_le_sum (s := univ) fun z _ =>
        (show (1-products n z (p e))/2 ≤ X z e from hx z e)
      simp only [div_eq_mul_inv, ← sum_mul, sum_sub_distrib, sum_products, sum_const,
        card_univ, nsmul_eq_mul] at ht
      unfold N; linarith
    have hh := sum_le_sum (s := univ) fun e _ => h e
    rw [sum_const, card_univ, nsmul_eq_mul] at hh
    unfold m; linarith
  have hb2 := le_of_mul_le_mul_left (hl.trans hu) hN
  change B < m at hb
  have hm : 0 < m := by linarith
  refine one_sided_rank_pairs p X hx (sub_pos.mpr ((div_lt_one hm).mpr hb)) ?_ ?_
  · have : 1/2 ≤ B/m := (le_div_iff₀ hm).mpr (by linarith)
    linarith
  · rw [sub_sub_cancel, div_mul_cancel₀ _ hm.ne']
    exact hu

theorem one_sided_rank (X : Matrix (Cube n) (Pair n) ℝ) (hx : ∀ z e, cuts n z e ≤ X z e)
    {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1/2)
    (hbudget : (∑ z, ∑ e, X z e) ≤
      Fintype.card (Cube n) * ((1-δ) * (Fintype.card (Pair n) : ℝ))) :
    (Fintype.card (Pair n) : ℝ) * δ^3 / 75 ≤ (X.rank : ℝ) :=
  one_sided_rank_pairs (Function.Embedding.refl _) X hx hδ hhalf hbudget

/-- Threshold formulation with the row sum B. -/
theorem rank_of_budget (X : Matrix (Cube n) (Pair n) ℝ) (hx : ∀ z e, cuts n z e ≤ X z e)
    {B : ℝ} (hb : B < Fintype.card (Pair n)) (hbudget : ∀ z, ∑ e, X z e ≤ B) :
    (Fintype.card (Pair n) : ℝ) * (1-B/Fintype.card (Pair n))^3/75 ≤ (X.rank : ℝ) := by
  apply rank_of_average_budget (Function.Embedding.refl _) X hx hb
  simpa using (sum_le_sum (s := univ) fun z _ => hbudget z)

end CutQueryComplexity.Rigidity
