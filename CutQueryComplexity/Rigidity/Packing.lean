import CutQueryComplexity.Rigidity.Trace
import CutQueryComplexity.Rigidity.Grid

/-! # From localized linear transforms to average rigidity

Every error column chooses its own retained sites. At a fixed site the
retained matrix is a left image followed by a diagonal right product.
Neither operation raises the original rank. -/

set_option autoImplicit false
noncomputable section
namespace CutQueryComplexity.Rigidity
open Finset Matrix
variable {Z E G : Type} [Fintype Z] [Fintype E] [Fintype G]

def mass (f : Z → ℝ) : ℝ := (∑ z, |f z|) / Fintype.card Z

structure Transform (S : Matrix Z E ℝ) (G : Type) [Fintype G] where
  T : G → (Z → ℝ) →ₗ[ℝ] (E → ℝ)
  gamma : ℝ
  gamma_le : 19/100 ≤ gamma
  const : ∀ x b, T x (fun _ => b) = 0
  signal : ∀ x e, |T x (S.col e) e| ≤ 1/2
  signalSum : ∀ e, ∑ x, T x (S.col e) e = Fintype.card G * gamma
  off : ∀ x i j, i ≠ j → T x (S.col j) i = 0
  diag : ∀ e f, ∑ x, |T x f e| ≤ Fintype.card G * gamma * mass f
  localize : ∀ f t, 0 < t → ∃ k : G → ℝ, (∀ x, k x = 0 ∨ k x = 1) ∧
    t * (∑ x, (1 - k x)) ≤ 101/100 * Fintype.card G * mass f ∧
    (∑ x, ∑ i, (T x f i * k x)^2) ≤ t / 2 * Fintype.card G * mass f

namespace Transform
variable {S : Matrix Z E ℝ} (L : Transform S G)

private theorem diag_column (e : E) (f : Z → ℝ) (k : G → ℝ)
    (hk : ∀ x, k x = 0 ∨ k x = 1) {t : ℝ} (ht : 0 < t)
    (hb : t * ∑ x, (1-k x) ≤ 101/100 * Fintype.card G * mass f) :
    Fintype.card G * L.gamma * (1 - mass f) - 3/(5*t) * Fintype.card G * mass f ≤
      ∑ x, ((L.T x (S.col e) e - L.T x f e) * k x) := by
  have hpt (x : G) : L.T x (S.col e) e - |L.T x f e| - (1-k x)/2 ≤
      (L.T x (S.col e) e - L.T x f e) * k x := by
    rcases hk x with h|h <;> rw [h]
    · linarith [(le_abs_self _).trans (L.signal x e), abs_nonneg (L.T x f e)]
    · linarith [le_abs_self (L.T x f e)]
  have ha := sum_le_sum (s := univ) (fun x _ => hpt x)
  rw [sum_sub_distrib, sum_sub_distrib, L.signalSum] at ha
  simp only [div_eq_mul_inv, ← sum_mul] at ha
  rw [← div_eq_mul_inv] at ha
  have he : (∑ x, (1-k x))/2 ≤ 3/(5*t) * Fintype.card G * mass f := by
    have hm : 0 ≤ (Fintype.card G : ℝ) * mass f := by
      unfold mass
      positivity
    field_simp
    linarith
  linarith [L.diag e f]

private theorem energy_column (e : E) (f : Z → ℝ) (k : G → ℝ)
    (hk : ∀ x, k x = 0 ∨ k x = 1) (t : ℝ)
    (he : (∑ x, ∑ i, (L.T x f i * k x)^2) ≤ t / 2 * Fintype.card G * mass f) :
    (∑ x, ∑ i, ((L.T x (S.col e) i - L.T x f i) * k x)^2) ≤
      5/4 * Fintype.card G + (5*t/8) * Fintype.card G * mass f := by
  classical
  have hpt (x : G) (i : E) :
      ((L.T x (S.col e) i - L.T x f i) * k x)^2 ≤
      (if i = e then 5/4 else 0) + (5/4)*(L.T x f i * k x)^2 := by
    split_ifs with h
    · subst i
      have hl := abs_le.mp (L.signal x e)
      rcases hk x with h|h <;> rw [h] <;> simp only [mul_zero, mul_one]
      · norm_num
      · nlinarith [sq_nonneg (4*L.T x (S.col e) e + L.T x f e),
          mul_nonneg (sub_nonneg.mpr hl.2) (sub_nonneg.mpr hl.1)]
    · rw [L.off x i e h, zero_sub, neg_mul, neg_sq]
      linarith [sq_nonneg (L.T x f i * k x)]
  have ha := sum_le_sum (s := univ) fun x _ =>
    sum_le_sum (s := univ) fun i _ => hpt x i
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, ← mul_sum,
    sum_const, card_univ, nsmul_eq_mul] at ha
  linarith

private theorem masked_rank (A : Matrix Z E ℝ) (x : G) (b : E → ℝ) (k : E → ℝ) :
    (Matrix.of fun i j => (L.T x (A.col j) i) * k j).rank ≤
      (Matrix.of fun z e => A z e - b e).rank := by
  classical
  let B : Matrix Z E ℝ := Matrix.of fun z e => A z e - b e
  let U := LinearMap.toMatrix' (L.T x)
  have h : (Matrix.of fun i j => (L.T x (A.col j) i) * k j) =
      (U * B) * Matrix.diagonal k := by
    ext i j
    rw [Matrix.of_apply, Matrix.mul_diagonal]
    have hc : B.col j = A.col j - fun _ => b j := rfl
    have hh : (U * B) i j = L.T x (A.col j) i := by
      change (LinearMap.toMatrix' (L.T x) *ᵥ B.col j) i = _
      rw [LinearMap.toMatrix'_mulVec, hc, map_sub, L.const, sub_zero]
    rw [hh]
  rw [h]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)


private theorem numeric {m N ε γ D r y w : ℝ} (hm : 0 ≤ m) (hN : 0 < N)
    (hε : 0 < ε) (h1 : ε ≤ 1) (hg : 19/100 ≤ γ)
    (hD : D ≤ m*(1-ε))
    (hy : N * γ * (m-D) - 3/(5*(10/ε))*N*D ≤ y)
    (hw : w ≤ 5/4*N*m + (5*(10/ε)/8)*N*D)
    (hz : 2*(ε^2/64)*y - (ε^2/64)^2*w ≤ N*r) :
    m*ε^3/600 ≤ r := by
  have hmD : D ≤ m := by nlinarith
  have hsig : 19/100 * (ε*m) ≤ γ*(m-D) := by
    have he : ε*m ≤ m-D := by linarith
    exact mul_le_mul hg he (by positivity) (by linarith)
  have htr : 13/100 * N*m*ε ≤ y := by
    have hk : 3/(5*(10/ε)) = 3/50 * ε := by field_simp; ring
    rw [hk] at hy
    linarith only [hy, mul_le_mul_of_nonneg_left hsig hN.le,
      mul_le_mul_of_nonneg_left hmD (show 0 ≤ ε*N by positivity)]
  have hen : ε*w ≤ 8*N*m := by
    have h := mul_le_mul_of_nonneg_left hw hε.le
    field_simp at h
    linarith only [h, mul_le_mul_of_nonneg_left hmD hN.le,
      mul_le_mul_of_nonneg_left h1 (show 0 ≤ N*m by positivity),
      show 0 ≤ N*m by positivity]
  apply le_of_mul_le_mul_left _ hN
  linarith only [hz, mul_le_mul_of_nonneg_left htr (sq_nonneg ε),
    mul_le_mul_of_nonneg_left hen (show 0 ≤ ε^3 by positivity),
    show 0 ≤ N*m*ε^3 by positivity]

include L in
/-- Average rigidity, with arbitrary subtractions of constants in the rank term. -/
theorem rigidity [Nonempty G] (A : Matrix Z E ℝ) (b : E → ℝ)
    {ε : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1)
    (hD : ∑ j, mass (S.col j - A.col j) ≤ (Fintype.card E : ℝ)*(1-ε)) :
    (Fintype.card E : ℝ)*ε^3/600 ≤
      ((Matrix.of fun z e => A z e - b e).rank : ℝ) := by
  classical
  let f (j : E) := S.col j - A.col j
  let t := 10/ε
  have ht : 0 < t := by unfold t; positivity
  choose k hk hb he using fun j => L.localize (f j) t ht
  let M (x : G) := Matrix.of fun i j => L.T x (A.col j) i * k j x
  let B := Matrix.of fun z e => A z e - b e
  let c := ε^2/64
  have hid (x : G) (i j : E) :
      L.T x (S.col j) i - L.T x (f j) i = L.T x (A.col j) i := by
    simp [f, map_sub]
  have htr := sum_le_sum (s := univ) fun j _ =>
    L.diag_column j (f j) (k j) (hk j) ht (hb j)
  have hen := sum_le_sum (s := univ) fun j _ =>
    L.energy_column j (f j) (k j) (hk j) t (he j)
  simp_rw [hid] at htr hen
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    nsmul_eq_mul, mul_one] at htr hen
  let Y := ∑ x, ∑ j, M x j j
  let W := ∑ x, ∑ i, ∑ j, (M x i j)^2
  have hl : 2*c*Y - c^2*W ≤ (Fintype.card G : ℝ)*B.rank := by
    have hs := sum_le_sum (s := univ) fun x _ =>
      (trace_bound (M x) c).trans (Nat.cast_le.mpr (L.masked_rank A x b (fun j => k j x)))
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at hs
    exact hs
  refine numeric (Nat.cast_nonneg _) (by exact_mod_cast Fintype.card_pos (α := G))
    hε h1 L.gamma_le hD ?_ ?_ hl
  · unfold Y
    rw [sum_comm]
    exact htr
  · unfold W
    conv_lhs =>
      arg 2; ext x; rw [sum_comm]
    rw [sum_comm]
    apply le_trans hen
    unfold t f
    exact le_of_eq (by ring)

end Transform
end CutQueryComplexity.Rigidity
