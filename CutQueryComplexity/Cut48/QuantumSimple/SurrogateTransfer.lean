import CutQueryComplexity.Cut48.QuantumSimple.CandidateFilter
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.FieldSimp

/-!
# Turning a matrix-form approximation into local-gain control

A two-sided domination of the quadratic error by a symmetric form implies
a scaled bilinear estimate. This transfers diagonal guarantees at shore
indicators and single vertices to the local-gain guarantee required by
the common candidate filter. The approximation algorithm is not assumed.
-/

set_option autoImplicit false

namespace CutQueryComplexity.Cut48.QuantumSimple

open scoped Classical

noncomputable section

section Polarize
variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- Scaled polarization, useful when a shore indicator has much larger
energy than a one-vertex flip. No positive-definiteness is required. -/
theorem scaled_bilinear_error_le (E B : LinearMap.BilinForm ℝ M)
    (hEs : E.IsSymm) (hBs : B.IsSymm) (hdom : ∀ x, |E x x| ≤ B x x)
    (x y : M) (r : ℝ) (hr : 0 < r) :
    2 * |E x y| ≤ B x x / r + r * B y y := by
  have he : E (x + r • y) (x + r • y) - E (x - r • y) (x - r • y) =
      4 * r * E x y := by
    simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
      LinearMap.BilinForm.sub_left, LinearMap.BilinForm.sub_right,
      LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
    rw [hEs.eq y x]
    ring
  have hb : B (x + r • y) (x + r • y) + B (x - r • y) (x - r • y) =
      2 * (B x x + r ^ 2 * B y y) := by
    simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
      LinearMap.BilinForm.sub_left, LinearMap.BilinForm.sub_right,
      LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
    rw [hBs.eq y x]
    ring
  have hbig : 4 * r * |E x y| ≤ 2 * (B x x + r ^ 2 * B y y) := calc
    _ = |4 * r * E x y| := by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * r)]
    _ = |E (x + r • y) (x + r • y) - E (x - r • y) (x - r • y)| := by rw [he]
    _ ≤ |E (x + r • y) (x + r • y)| + |E (x - r • y) (x - r • y)| := abs_sub _ _
    _ ≤ _ := hb ▸ add_le_add (hdom _) (hdom _)
  have hdiv : 2 * |E x y| ≤ (B x x + r ^ 2 * B y y) / r :=
    (le_div_iff₀ hr).mpr (by linarith)
  calc
    _ ≤ _ := hdiv
    _ = _ := by field_simp

private theorem gain_error_add_le (E : LinearMap.BilinForm ℝ M) (hEs : E.IsSymm) (x y : M) :
    |E x x - E (x + y) (x + y)| ≤ 2 * |E x y| + |E y y| := by
  have h : E x x - E (x + y) (x + y) = -(2 * E x y + E y y) := by
    simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right]
    rw [hEs.eq y x]
    ring
  rw [h, abs_neg]
  exact (abs_add_le ..).trans_eq (by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)])

private theorem gain_error_sub_le (E : LinearMap.BilinForm ℝ M) (hEs : E.IsSymm) (x y : M) :
    |E x x - E (x - y) (x - y)| ≤ 2 * |E x y| + |E y y| := by
  simpa only [sub_eq_add_neg, LinearMap.BilinForm.neg_right, LinearMap.BilinForm.neg_left,
    neg_neg, abs_neg] using gain_error_add_le E hEs x (-y)

end Polarize

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Indicator vector of a public shore. -/
def shoreVec (S : Finset V) : V → ℝ := fun v => if v ∈ S then 1 else 0

omit [Fintype V] in
private theorem shoreVec_erase (S : Finset V) (v : V) (hv : v ∈ S) :
    shoreVec (S.erase v) = shoreVec S - shoreVec {v} := by
  funext u
  by_cases h : u = v
  · subst u
    simp [shoreVec, hv]
  · by_cases hs : u ∈ S <;> simp [shoreVec, h, hs]

omit [Fintype V] in
private theorem shoreVec_insert (S : Finset V) (v : V) (hv : v ∉ S) :
    shoreVec (insert v S) = shoreVec S + shoreVec {v} := by
  funext u
  by_cases h : u = v
  · subst u
    simp [shoreVec, hv]
  · by_cases hs : u ∈ S <;> simp [shoreVec, h, hs]

/-- A matrix-form domination suffices for the candidate filter. Its two
scalar margin premises are expressed on diagonal energies, not on
differences of surrogate cut values. -/
theorem stableSurrogate_of_dominated_form
    (G : WeightedGraph V) (Q : Finset V → ℝ) (E B : LinearMap.BilinForm ℝ (V → ℝ))
    (hEs : E.IsSymm) (hBs : B.IsSymm) (hdom : ∀ x, |E x x| ≤ B x x)
    (hE : ∀ S, Q S - G.cut S = E (shoreVec S) (shoreVec S))
    (r : ℝ) (hr : 0 < r)
    (hcut : ∀ S, B (shoreVec S) (shoreVec S) ≤ G.cut S / 16 + Fintype.card V / 32)
    (hlocal : ∀ S, G.cut S ≤ 2 * (Fintype.card V : ℝ) → ∀ v,
      (∀ x, E x (shoreVec {v}) = 0) ∨
      B (shoreVec S) (shoreVec S) / r + (r + 1) * B (shoreVec {v}) (shoreVec {v})
        ≤ G.degree v / 32) :
    IsStableSurrogate G Q := by
  constructor
  · intro S
    rw [hE]
    exact (hdom _).trans (hcut S)
  · intro S hc v
    have hrewrite :
        (Q S - Q (flipVertex S v)) - (G.cut S - G.cut (flipVertex S v)) =
          E (shoreVec S) (shoreVec S) -
            E (shoreVec (flipVertex S v)) (shoreVec (flipVertex S v)) := by
      rw [← hE, ← hE]
      ring
    rw [hrewrite]
    have hflip : |E (shoreVec S) (shoreVec S) -
        E (shoreVec (flipVertex S v)) (shoreVec (flipVertex S v))| ≤
        2 * |E (shoreVec S) (shoreVec {v})| + |E (shoreVec {v}) (shoreVec {v})| := by
      by_cases hv : v ∈ S
      · rw [flipVertex, ite_eq_left hv, shoreVec_erase S v hv]
        exact gain_error_sub_le E hEs _ _
      · rw [flipVertex, ite_eq_right hv, shoreVec_insert S v hv]
        exact gain_error_add_le E hEs _ _
    apply hflip.trans
    rcases hlocal S hc v with hzero | hm
    · rw [hzero, hzero, abs_zero, mul_zero, add_zero]
      exact div_nonneg (Finset.sum_nonneg (fun u _ => G.nonneg _ u)) (by norm_num)
    · have hb := scaled_bilinear_error_le E B hEs hBs hdom (shoreVec S) (shoreVec {v}) r hr
      linarith [hdom (shoreVec {v})]

end

end CutQueryComplexity.Cut48.QuantumSimple
