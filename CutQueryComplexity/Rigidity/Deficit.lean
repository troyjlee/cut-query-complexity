import CutQueryComplexity.Rigidity.ProjectedEnergy

/-! # Average error controls the rank deficit -/

set_option autoImplicit false
noncomputable section
namespace CutQueryComplexity.Rigidity.Transform
open Finset Matrix
variable {Z E G : Type} [Fintype Z] [Fintype E] [Fintype G]
variable {S : Matrix Z E ℝ} (L : Transform S G)

private theorem lower [DecidableEq E] (Q : Matrix E E ℝ)
    (h2 : ∀ e, (Fintype.card G : ℝ) * (593/10000) ≤
      ∑ x, (L.T x (S.col e) e)^2) :
    (Fintype.card G : ℝ) * (593/10000) * sqEnergy Q ≤
      ∑ x, sqEnergy (diagonal (fun i => L.T x (S.col i) i) * Q) := by
  simp only [sqEnergy, diagonal_mul, mul_pow, mul_sum]
  rw [sum_comm (f := fun x i => ∑ j, (L.T x (S.col i) i)^2 * Q i j ^ 2)]
  apply sum_le_sum
  intro i _
  rw [sum_comm (f := fun x j => (L.T x (S.col i) i)^2 * Q i j ^ 2)]
  simp only [← sum_mul]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h2 i) (sq_nonneg _)

private theorem projected_eq [DecidableEq E] (A : Matrix Z E ℝ) (b : E → ℝ)
    (Q : Matrix E E ℝ) (hq : (Matrix.of fun z i => A z i - b i) * Q = 0) (x : G) :
    diagonal (fun i => L.T x (S.col i) i) * Q =
      (Matrix.of fun i j => L.T x (S.col j - A.col j) i) * Q := by
  classical
  let B := Matrix.of fun z i => A z i - b i
  let U := LinearMap.toMatrix' (L.T x)
  have hh : (Matrix.of fun i j => L.T x (S.col j - A.col j) i) =
      diagonal (fun i => L.T x (S.col i) i) - U * B := by
    ext i j
    have ht : (U * B) i j = L.T x (A.col j) i := by
      change (LinearMap.toMatrix' (L.T x) *ᵥ B.col j) i = _
      rw [LinearMap.toMatrix'_mulVec, show B.col j = A.col j - fun _ => b j from rfl,
        map_sub, L.const, sub_zero]
    rw [Matrix.of_apply, map_sub, Pi.sub_apply, Matrix.sub_apply, ht]
    by_cases h : i = j
    · subst j; simp
    · simp [h, L.off x i j h]
  rw [hh, Matrix.sub_mul, Matrix.mul_assoc, show B * Q = 0 from hq, Matrix.mul_zero, sub_zero]

/-- The lower bound close to full rank. The total absolute error is
averaged over rows and summed over columns. -/
theorem deficit [Nonempty G]
    (h2 : ∀ e, (Fintype.card G : ℝ) * (593/10000) ≤
      ∑ x, (L.T x (S.col e) e)^2)
    (A : Matrix Z E ℝ) (b : E → ℝ) :
    (Fintype.card E : ℝ) - (Matrix.of fun z i => A z i - b i).rank ≤
      12 * ∑ i, mass (S.col i - A.col i) := by
  classical
  let B := Matrix.of fun z i => A z i - b i
  obtain ⟨P,hs,hp,hb,ht⟩ := row_projection B
  let Q := 1 - P
  obtain ⟨hq,hi⟩ := complement_projection hs hp
  have hzero : B * Q = 0 := by rw [show Q = 1-P from rfl, Matrix.mul_sub, Matrix.mul_one, hb, sub_self]
  have hnorm : sqEnergy Q = (Fintype.card E : ℝ) - B.rank := by
    rw [sqEnergy_trace, show Qᵀ = Q from hq, show Q * Q = Q from hi]
    rw [show Q = 1-P from rfl, trace_sub, trace_one, ht]
  let f (i : E) := S.col i - A.col i
  let H (x : G) := Matrix.of fun i j => L.T x (f j) i
  choose k hk hcost henergy using fun i => L.localize (f i) (7/10) (by norm_num)
  let K (x : G) := diagonal (fun i => k i x)
  have hx (x : G) := projected_energy (fun i => L.T x (S.col i) i) (L.signal x)
    (H x) Q hq hi (L.projected_eq A b Q hzero x) (fun i => k i x) (fun i => hk i x)
  have hu := (L.lower Q h2).trans (sum_le_sum (s := univ) fun x _ => hx x)
  rw [sum_add_distrib, ← mul_sum, hnorm] at hu
  let N : ℝ := Fintype.card G
  let D := ∑ i, mass (f i)
  have hcost' : 7/10 * (∑ x, ∑ i, (1-k i x)) ≤ 101/100 * N * D := by
    rw [sum_comm, mul_sum]
    unfold D
    rw [mul_sum]
    exact sum_le_sum fun i _ => hcost i
  have henergy' : (∑ x, sqEnergy (H x * K x)) ≤ (7/10)/2*N*D := by
    simp only [sqEnergy, K, mul_diagonal, H, of_apply]
    conv_lhs => arg 2; ext x; rw [sum_comm]
    rw [sum_comm]
    unfold D
    rw [mul_sum]
    exact sum_le_sum fun i _ => henergy i
  have hN : 0 < N := by unfold N; positivity
  have hD : 0 ≤ D := by unfold D mass; positivity
  change (Fintype.card E : ℝ) - B.rank ≤ 12 * D
  change N * (593/10000) * (_ - (B.rank:ℝ)) ≤
    (∑ x, sqEnergy (H x * K x)) + 1/4 * ∑ x, ∑ i, (1-k i x) at hu
  apply le_of_mul_le_mul_left _ hN
  linarith only [hu, hcost', henergy', mul_nonneg hN.le hD]

end CutQueryComplexity.Rigidity.Transform
