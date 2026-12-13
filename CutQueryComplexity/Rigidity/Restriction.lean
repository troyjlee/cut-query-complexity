import CutQueryComplexity.Rigidity.Deficit
import CutQueryComplexity.Rigidity.SecondMoment

/-! # Rigidity for any family of distinct unordered pairs -/

set_option autoImplicit false
noncomputable section
namespace CutQueryComplexity.Rigidity
open Finset Matrix
variable {Z E F G : Type} [Fintype Z] [Fintype E] [Fintype F] [Fintype G]
variable {S : Matrix Z E ℝ} {n : ℕ}

/-- Restrict the input columns and output coordinates together. -/
def Transform.restrict (L : Transform S G) (e : F ↪ E) :
    Transform (S.submatrix id e) G where
  T x := LinearMap.pi fun j => (LinearMap.proj (e j)).comp (L.T x)
  gamma := L.gamma
  gamma_le := L.gamma_le
  const x b := by funext j; exact congrFun (L.const x b) (e j)
  signal x i := L.signal x (e i)
  signalSum i := L.signalSum (e i)
  off x i j hij := L.off x _ _ (e.injective.ne hij)
  diag i := L.diag (e i)
  localize f t ht := by
    classical
    obtain ⟨k,hk,hb,he⟩ := L.localize f t ht
    refine ⟨k,hk,hb,le_trans ?_ he⟩
    apply sum_le_sum
    intro x _
    let g (i : E) := (L.T x f i * k x)^2
    change (∑ i : F, g (e i)) ≤ ∑ i, g i
    rw [← sum_map univ e g]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

theorem average_rigidity_pairs (e : E ↪ Pair n) (A : Matrix (Cube n) E ℝ) (b : E → ℝ)
    {ε : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1)
    (hD : ∑ j, mass ((products n).col (e j) - A.col j) ≤ (Fintype.card E : ℝ)*(1-ε)) :
    (Fintype.card E : ℝ)*ε^3/600 ≤ ((Matrix.of fun z i => A z i - b i).rank : ℝ) := by
  let W := Cycle.wave 100000 (le_refl _)
  exact ((W.transform n).restrict e).rigidity A b hε h1 hD

theorem rank_deficit (e : E ↪ Pair n) (A : Matrix (Cube n) E ℝ) (b : E → ℝ) :
    (Fintype.card E : ℝ) - (Matrix.of fun z i => A z i - b i).rank ≤
      12 * ∑ j, mass ((products n).col (e j) - A.col j) := by
  let W := Cycle.wave 100000 (le_refl _)
  exact ((W.transform n).restrict e).deficit
    (fun i => Cycle.signal_square 100000 (le_refl _) 50000 rfl (e i)) A b

/-- Both normalized inequalities, including the case where the error exceeds one. -/
theorem product_rigidity [Nonempty E] (e : E ↪ Pair n)
    (A : Matrix (Cube n) E ℝ) (b : E → ℝ) :
    let m : ℝ := Fintype.card E
    let d := (∑ j, mass ((products n).col (e j) - A.col j)) / m
    let r : ℝ := (Matrix.of fun z i => A z i - b i).rank
    m * max (1-d) 0 ^ 3 / 600 ≤ r ∧ 1/12 * (1-r/m) ≤ d := by
  intro m d r
  have hm : 0 < m := by unfold m; positivity
  have hd : 0 ≤ d := by unfold d mass; positivity
  constructor
  · by_cases h : 0 < 1-d
    · rw [max_eq_left h.le]
      apply average_rigidity_pairs e A b h (by linarith)
      rw [sub_sub_cancel, show (Fintype.card E : ℝ) = m from rfl]
      unfold d
      rw [mul_div_cancel₀ _ hm.ne']
    · rw [max_eq_right (le_of_not_gt h)]
      norm_num
      exact Nat.cast_nonneg _
  · have h := rank_deficit e A b
    unfold d
    field_simp
    unfold r m
    linarith

end CutQueryComplexity.Rigidity
