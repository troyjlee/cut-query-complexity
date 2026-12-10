import QuantumQueryComplexity.Quantum.FiniteHilbert
import Mathlib.Analysis.Convex.Topology
import Mathlib.Algebra.Order.Chebyshev

set_option autoImplicit false

/-! # A hybrid argument from the diameter of the diagonal phases

The abstract quantum step of the lower bound (the plan's "batch hybrid from diagonal diameter", in
the sequential case). The state lives on `𝕋 × X` for a finite abelian group `𝕋`. Between arbitrary
unitary gates on `X`, a query with label `l = lab p` translates the `𝕋` coordinate by `shift l` and
multiplies by the unit phase `base l` and, for the mark `i`, by the further unit phase `mark l i`.

For a starting set `G ⊆ 𝕋`, `reach G k η` is the set of mark-phase vectors `z ∈ ℂ^ι` of the length-`k`
histories compatible with `η`. Let `c_k(η)` be the minimum-norm point of its convex hull. Appending
a label maps the hull at `η` into the hull at `η + shift l`, and the variational inequality of the
minimum-norm point bounds the movement of `c_k` by the drop of `‖c_k‖²`. Summed against the
**unmarked** state's squared amplitudes, the drops telescope, so that interference between
histories on one fiber costs nothing.

`convex_hybrid`: if all phase vectors reaching one point at time `T` have squared diameter at most
`K`, then `Σ_i ‖Ψ^{(i)}_T - c_T(·)_i Ψ_T‖² ≤ T K ‖ψ₀‖²`, for any amplitude `ψ₀` supported on `G`
(neither normalized nor legal).
-/

open scoped Matrix
open QuantumQueryComplexity

namespace CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower

noncomputable section
open scoped Classical

/-! ### The minimum-norm point of a finite convex hull -/

section Geometry

variable {ι : Type} [Fintype ι]

theorem qNormSq_nonneg' {H : Type} [Fintype H] (x : H → ℂ) : 0 ≤ qNormSq x :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem qNormSq_add_expand (x y : ι → ℂ) :
    qNormSq (x + y) = qNormSq x + 2 * ∑ i, (x i * star (y i)).re + qNormSq y := by
  simp only [qNormSq, Pi.add_apply, Complex.normSq_add, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Complex.star_def]
  ring

theorem qNormSq_sub_expand (x y : ι → ℂ) :
    qNormSq (x - y) = qNormSq x - 2 * ∑ i, (x i * star (y i)).re + qNormSq y := by
  have h := qNormSq_add_expand x (-y)
  have hneg : qNormSq (-y) = qNormSq y := by simp [qNormSq]
  have hsum : ∑ i, (x i * star ((-y) i)).re = -∑ i, (x i * star (y i)).re := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  rw [sub_eq_add_neg, h, hneg, hsum]
  ring

theorem qNormSq_add_smul (c d : ι → ℂ) (t : ℝ) :
    qNormSq (c + t • d) = qNormSq c + 2 * t * ∑ i, (c i * star (d i)).re + t ^ 2 * qNormSq d := by
  rw [qNormSq_add_expand]
  have h₁ : ∑ i, (c i * star ((t • d) i)).re = t * ∑ i, (c i * star (d i)).re := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
    ring
  have h₂ : qNormSq (t • d) = t ^ 2 * qNormSq d := by
    simp only [qNormSq, Pi.smul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.real_smul, Complex.normSq_mul, Complex.normSq_ofReal]
    ring
  rw [h₁, h₂]
  ring

/-- **The minimum-norm point** of the convex hull of a finite nonempty set, with its variational
inequality. -/
theorem exists_minPoint {D : Set (ι → ℂ)} (hfin : D.Finite) (hne : D.Nonempty) :
    ∃ c ∈ convexHull ℝ D, ∀ u ∈ convexHull ℝ D, qNormSq (u - c) ≤ qNormSq u - qNormSq c := by
  have hcomp := hfin.isCompact_convexHull ℝ
  have hcont : Continuous (fun x : ι → ℂ => qNormSq x) := by
    unfold qNormSq
    exact continuous_finsetSum _ fun i _ => Complex.continuous_normSq.comp (continuous_apply i)
  obtain ⟨c, hc, hmin⟩ := hcomp.exists_isMinOn (hne.convexHull) hcont.continuousOn
  refine ⟨c, hc, fun u hu => ?_⟩
  set d := u - c with hd
  set A := ∑ i, (c i * star (d i)).re with hA
  have hd0 : 0 ≤ qNormSq d := qNormSq_nonneg' d
  have hApos : 0 ≤ A := by
    by_contra hneg
    push Not at hneg
    set t : ℝ := min 1 (-A / (qNormSq d + 1)) with ht
    have hfrac : 0 < -A / (qNormSq d + 1) := div_pos (by linarith) (by linarith)
    have ht0 : 0 < t := lt_min one_pos hfrac
    have ht1 : t ≤ 1 := min_le_left _ _
    have ht2 : t * qNormSq d ≤ -A := by
      have h₁ : t ≤ -A / (qNormSq d + 1) := min_le_right _ _
      have h₂ : t * (qNormSq d + 1) ≤ -A := by
        rwa [le_div_iff₀ (by linarith)] at h₁
      nlinarith
    have hmem : c + t • d ∈ convexHull ℝ D :=
      (convex_convexHull ℝ D).add_smul_sub_mem hc hu ⟨ht0.le, ht1⟩
    have hle : qNormSq c ≤ qNormSq (c + t • d) := hmin hmem
    rw [qNormSq_add_smul] at hle
    have : t * (2 * A + t * qNormSq d) < 0 :=
      mul_neg_of_pos_of_neg ht0 (by nlinarith)
    nlinarith
  have hu' : u = c + d := by simp [hd]
  have hexp : qNormSq u = qNormSq c + 2 * A + qNormSq d := by
    rw [hu', qNormSq_add_expand]
  linarith

omit [Fintype ι] in
theorem hull_coord_le {D : Set (ι → ℂ)} (h : ∀ z ∈ D, ∀ i, ‖z i‖ = 1) {c : ι → ℂ}
    (hc : c ∈ convexHull ℝ D) (i : ι) : ‖c i‖ ≤ 1 := by
  have hconv : Convex ℝ {x : ι → ℂ | ‖x i‖ ≤ 1} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply] at hx hy ⊢
    calc ‖a • x i + b • y i‖ ≤ ‖a • x i‖ + ‖b • y i‖ := norm_add_le _ _
      _ = a * ‖x i‖ + b * ‖y i‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by gcongr
      _ = 1 := by linarith
  exact convexHull_min (fun z hz => (h z hz i).le) hconv hc

theorem normSq_combo (p q : ℂ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Complex.normSq (a • p + b • q) ≤ a * Complex.normSq p + b * Complex.normSq q := by
  have hb' : b = 1 - a := by linarith
  subst hb'
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    add_zero]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p.re - q.re)),
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p.im - q.im))]

/-- Points of the hull have squared norm at least `|ι| - K` when the unit-coordinate generators
have squared diameter at most `K`. -/
theorem hull_normSq_ge {D : Set (ι → ℂ)} (hnorm : ∀ z ∈ D, ∀ i, ‖z i‖ = 1) {K : ℝ}
    (hK : ∀ z ∈ D, ∀ z' ∈ D, qNormSq (z - z') ≤ K) {c : ι → ℂ} (hc : c ∈ convexHull ℝ D) :
    (Fintype.card ι : ℝ) - K ≤ qNormSq c := by
  have hunit : ∀ z ∈ D, qNormSq z = Fintype.card ι := by
    intro z hz
    simp only [qNormSq]
    have : ∀ i, Complex.normSq (z i) = 1 := fun i => by
      rw [Complex.normSq_eq_norm_sq, hnorm z hz i]
      norm_num
    simp [this, Finset.card_univ]
  -- every generator is within `K` of every point of the hull
  have hball : ∀ z ∈ D, qNormSq (z - c) ≤ K := by
    intro z hz
    have hconv : Convex ℝ {x : ι → ℂ | qNormSq (z - x) ≤ K} := by
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      have hpt : ∀ i, Complex.normSq ((z - (a • x + b • y)) i) ≤
          a * Complex.normSq ((z - x) i) + b * Complex.normSq ((z - y) i) := by
        intro i
        have e : (z - (a • x + b • y)) i = a • (z - x) i + b • (z - y) i := by
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
          have : (b : ℂ) = 1 - a := by
            rw [eq_sub_iff_add_eq, add_comm]
            exact_mod_cast hab
          rw [this]
          ring
        rw [e]
        exact normSq_combo _ _ ha hb hab
      calc qNormSq (z - (a • x + b • y))
          ≤ ∑ i, (a * Complex.normSq ((z - x) i) + b * Complex.normSq ((z - y) i)) :=
            Finset.sum_le_sum fun i _ => hpt i
        _ = a * qNormSq (z - x) + b * qNormSq (z - y) := by
            simp only [qNormSq, Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ a * K + b * K := by gcongr
        _ = K := by rw [← add_mul, hab, one_mul]
    exact convexHull_min (fun x hx => hK z hz x hx) hconv hc
  -- so every generator lies in a half-space, which then contains `c`
  set β : ℝ := ((Fintype.card ι : ℝ) + qNormSq c - K) / 2 with hβ
  have hhalf : Convex ℝ {x : ι → ℂ | β ≤ ∑ i, (x i * star (c i)).re} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    have e : ∑ i, ((a • x + b • y) i * star (c i)).re =
        a * ∑ i, (x i * star (c i)).re + b * ∑ i, (y i * star (c i)).re := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, add_mul, Complex.add_re,
        mul_assoc, Complex.re_ofReal_mul]
    rw [e]
    calc β = a * β + b * β := by rw [← add_mul, hab, one_mul]
      _ ≤ _ := by gcongr
  have hgen : ∀ z ∈ D, β ≤ ∑ i, (z i * star (c i)).re := by
    intro z hz
    have h := hball z hz
    rw [qNormSq_sub_expand, hunit z hz] at h
    simp only [hβ]
    linarith
  have hcin : β ≤ ∑ i, (c i * star (c i)).re :=
    convexHull_min (fun z hz => hgen z hz) hhalf hc
  have hself : ∑ i, (c i * star (c i)).re = qNormSq c := by
    simp only [qNormSq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.mul_conj]
    exact Complex.ofReal_re _
  rw [hself] at hcin
  simp only [hβ] at hcin
  linarith

end Geometry

/-! ### The phase model -/

/-- The data of the queries: for each label a translation of `𝕋`, a common unit phase, and a unit
phase for each mark. -/
structure PhaseModel (𝕋 Lab ι : Type) [AddCommGroup 𝕋] where
  /-- The translation of a label. -/
  shift : Lab → 𝕋
  /-- The phase common to all marks. -/
  base : Lab → ℂ
  /-- The further phase of a mark. -/
  mark : Lab → ι → ℂ
  norm_base : ∀ l, ‖base l‖ = 1
  norm_mark : ∀ l i, ‖mark l i‖ = 1

namespace PhaseModel

variable {𝕋 Lab ι X : Type} [AddCommGroup 𝕋] [Fintype 𝕋] [Fintype Lab] [Fintype ι]
  [Fintype X] [DecidableEq X] (D : PhaseModel 𝕋 Lab ι)

/-- The phase of a label for the unmarked input (`none`) or a mark (`some i`). -/
def phase (l : Lab) : Option ι → ℂ
  | none => D.base l
  | some i => D.base l * D.mark l i

omit [Fintype 𝕋] [Fintype Lab] [Fintype ι] in
theorem normSq_phase (l : Lab) (c : Option ι) : Complex.normSq (D.phase l c) = 1 := by
  rw [Complex.normSq_eq_norm_sq]
  cases c with
  | none => simp [phase, D.norm_base]
  | some i => simp [phase, D.norm_base, D.norm_mark]

/-- One query: translate by the label's shift and multiply by its phase. -/
def query (lab : X → Lab) (c : Option ι) (ψ : 𝕋 → X → ℂ) : 𝕋 → X → ℂ :=
  fun η p => D.phase (lab p) c * ψ (η - D.shift (lab p)) p

/-- The state after `k` queries, each followed by a gate on `X`. -/
def run (gate : ℕ → Matrix X X ℂ) (lab : ℕ → X → Lab) (c : Option ι) (ψ₀ : 𝕋 → X → ℂ) :
    ℕ → 𝕋 → X → ℂ
  | 0 => ψ₀
  | k + 1 => fun η => gate k *ᵥ D.query (lab k) c (run gate lab c ψ₀ k) η

/-- The mark-phase vectors of the length-`k` histories compatible with `η`: those whose start
`η - Σ shift` lies in `G`. -/
def reach (G : Set 𝕋) : ℕ → 𝕋 → Set (ι → ℂ)
  | 0, η => {z | η ∈ G ∧ z = 1}
  | k + 1, η => ⋃ l, (fun z i => D.mark l i * z i) '' reach G k (η - D.shift l)

omit [Fintype 𝕋] [Fintype ι] in
theorem reach_finite (G : Set 𝕋) (k : ℕ) (η : 𝕋) : (D.reach G k η).Finite := by
  induction k generalizing η with
  | zero => exact (Set.finite_singleton (1 : ι → ℂ)).subset fun z hz => hz.2
  | succ k ih => exact Set.finite_iUnion fun l => (ih _).image _

omit [Fintype 𝕋] [Fintype Lab] [Fintype ι] in
theorem reach_norm (G : Set 𝕋) (k : ℕ) (η : 𝕋) : ∀ z ∈ D.reach G k η, ∀ i, ‖z i‖ = 1 := by
  induction k generalizing η with
  | zero =>
      rintro z ⟨-, rfl⟩ i
      simp
  | succ k ih =>
      intro z hz i
      obtain ⟨l, z₀, hz₀, rfl⟩ := Set.mem_iUnion.mp hz
      simp [D.norm_mark, ih _ z₀ hz₀ i]

/-- The minimum-norm point of the hull of `reach G k η` (zero if it is empty). -/
def pt (G : Set 𝕋) (k : ℕ) (η : 𝕋) : ι → ℂ :=
  if h : (D.reach G k η).Nonempty then (exists_minPoint (D.reach_finite G k η) h).choose else 0

omit [Fintype 𝕋] in
theorem pt_mem {G : Set 𝕋} {k : ℕ} {η : 𝕋} (h : (D.reach G k η).Nonempty) :
    D.pt G k η ∈ convexHull ℝ (D.reach G k η) := by
  simp only [pt, h, ↓reduceDIte]
  exact (exists_minPoint (D.reach_finite G k η) h).choose_spec.1

omit [Fintype 𝕋] in
theorem pt_var {G : Set 𝕋} {k : ℕ} {η : 𝕋} (h : (D.reach G k η).Nonempty) {u : ι → ℂ}
    (hu : u ∈ convexHull ℝ (D.reach G k η)) :
    qNormSq (u - D.pt G k η) ≤ qNormSq u - qNormSq (D.pt G k η) := by
  simp only [pt, h, ↓reduceDIte]
  exact (exists_minPoint (D.reach_finite G k η) h).choose_spec.2 u hu

omit [Fintype 𝕋] in
theorem pt_coord_le (G : Set 𝕋) (k : ℕ) (η : 𝕋) (i : ι) : ‖D.pt G k η i‖ ≤ 1 := by
  by_cases h : (D.reach G k η).Nonempty
  · exact hull_coord_le (D.reach_norm G k η) (D.pt_mem h) i
  · simp [pt, h]

omit [Fintype 𝕋] in
/-- **Appending a label** maps the hull at `η` into the hull at `η + shift l`. -/
theorem mark_mul_pt_mem {G : Set 𝕋} {k : ℕ} {η : 𝕋} (h : (D.reach G k η).Nonempty) (l : Lab) :
    (fun i => D.mark l i * D.pt G k η i) ∈
      convexHull ℝ (D.reach G (k + 1) (η + D.shift l)) := by
  have hlin : IsLinearMap ℝ (fun (z : ι → ℂ) (i : ι) => D.mark l i * z i) :=
    ⟨fun x y => by funext i; simp [mul_add],
     fun a x => by funext i; simp [mul_left_comm]⟩
  have hconv := (convex_convexHull ℝ (D.reach G (k + 1) (η + D.shift l))).is_linear_preimage hlin
  refine convexHull_min (fun z hz => ?_) hconv (D.pt_mem h)
  refine subset_convexHull ℝ _ (Set.mem_iUnion.mpr ⟨l, z, ?_, rfl⟩)
  simpa using hz

omit [Fintype 𝕋] [Fintype Lab] in
theorem qNormSq_mark_mul (l : Lab) (z : ι → ℂ) :
    qNormSq (fun i => D.mark l i * z i) = qNormSq z := by
  simp only [qNormSq, Complex.normSq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.normSq_eq_norm_sq (D.mark l i), D.norm_mark]
  ring

omit [Fintype 𝕋] in
/-- **The movement of the center is paid by the drop of its squared norm.** -/
theorem pt_step {G : Set 𝕋} {k : ℕ} {η : 𝕋} (h : (D.reach G k η).Nonempty) (l : Lab) :
    qNormSq ((fun i => D.mark l i * D.pt G k η i) - D.pt G (k + 1) (η + D.shift l)) ≤
      qNormSq (D.pt G k η) - qNormSq (D.pt G (k + 1) (η + D.shift l)) := by
  have hne : (D.reach G (k + 1) (η + D.shift l)).Nonempty := by
    obtain ⟨z, hz⟩ := h
    refine ⟨fun i => D.mark l i * z i, Set.mem_iUnion.mpr ⟨l, z, ?_, rfl⟩⟩
    simpa using hz
  have := D.pt_var hne (D.mark_mul_pt_mem h l)
  rwa [D.qNormSq_mark_mul] at this

omit [Fintype Lab] [Fintype ι] [DecidableEq X] in
/-- Translating the first coordinate does not change a double sum. -/
theorem sum_sum_shift (s : X → 𝕋) (N : 𝕋 → X → ℝ) :
    ∑ η, ∑ p, N (η - s p) p = ∑ η, ∑ p, N η p := by
  rw [Finset.sum_comm, Finset.sum_comm (f := N)]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact Equiv.sum_comp (Equiv.subRight (s p)) (fun η => N η p)

variable (gate : ℕ → Matrix X X ℂ) (lab : ℕ → X → Lab)

omit [Fintype Lab] [Fintype ι] [DecidableEq X] in
/-- A weighted squared norm after one query. -/
theorem sum_weight_query (h : 𝕋 → ℝ) (l : X → Lab) (c : Option ι) (ψ : 𝕋 → X → ℂ) :
    ∑ η, h η * qNormSq (D.query l c ψ η) =
      ∑ η, ∑ p, h (η + D.shift (l p)) * Complex.normSq (ψ η p) := by
  have e : ∀ η, h η * qNormSq (D.query l c ψ η) =
      ∑ p, (fun (ξ : 𝕋) (p : X) => h (ξ + D.shift (l p)) * Complex.normSq (ψ ξ p))
        (η - D.shift (l p)) p := by
    intro η
    simp only [qNormSq, query, Complex.normSq_mul, normSq_phase, one_mul, Finset.mul_sum,
      sub_add_cancel]
  simp only [e]
  exact sum_sum_shift (fun p => D.shift (l p))
    (fun (ξ : 𝕋) (p : X) => h (ξ + D.shift (l p)) * Complex.normSq (ψ ξ p))

omit [Fintype Lab] [Fintype ι] in
/-- **Queries and gates preserve the squared norm.** -/
theorem sum_qNormSq_run (hgate : ∀ k, gate k ∈ Matrix.unitaryGroup X ℂ) (c : Option ι)
    (ψ₀ : 𝕋 → X → ℂ) (k : ℕ) :
    ∑ η, qNormSq (D.run gate lab c ψ₀ k η) = ∑ η, qNormSq (ψ₀ η) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [← ih]
      have h := D.sum_weight_query (fun _ => 1) (lab k) c (D.run gate lab c ψ₀ k)
      simp only [one_mul] at h
      calc ∑ η, qNormSq (D.run gate lab c ψ₀ (k + 1) η)
          = ∑ η, qNormSq (D.query (lab k) c (D.run gate lab c ψ₀ k) η) :=
            Finset.sum_congr rfl fun η _ => qNormSq_mulVec (hgate k) _
        _ = ∑ η, qNormSq (D.run gate lab c ψ₀ k η) := by
            rw [h]
            rfl

omit [Fintype 𝕋] [Fintype Lab] [Fintype ι] [DecidableEq X] in
/-- The unmarked state vanishes where no history is compatible. -/
theorem run_none_eq_zero {G : Set 𝕋} {ψ₀ : 𝕋 → X → ℂ} (hψ₀ : ∀ η, η ∉ G → ψ₀ η = 0) (k : ℕ)
    (η : 𝕋) (h : ¬ (D.reach G k η).Nonempty) : D.run gate lab none ψ₀ k η = 0 := by
  induction k generalizing η with
  | zero =>
      refine hψ₀ η fun hη => h ⟨1, hη, rfl⟩
  | succ k ih =>
      have hq : D.query (lab k) none (D.run gate lab none ψ₀ k) η = 0 := by
        funext p
        have hempty : ¬ (D.reach G k (η - D.shift (lab k p))).Nonempty := by
          rintro ⟨z, hz⟩
          exact h ⟨_, Set.mem_iUnion.mpr ⟨lab k p, z, hz, rfl⟩⟩
        simp [query, ih _ hempty]
      simp only [run, hq, Matrix.mulVec_zero]

variable (G : Set 𝕋) (ψ₀ : 𝕋 → X → ℂ)

/-- The potential `Φ_k = Σ_η ‖c_k(η)‖² ‖Ψ_k(η)‖²` of the unmarked state. -/
def potential (k : ℕ) : ℝ :=
  ∑ η, qNormSq (D.pt G k η) * qNormSq (D.run gate lab none ψ₀ k η)

/-- The error of the marked states against `c_k` times the unmarked one, as one vector. -/
def errVec (k : ℕ) : ι × 𝕋 × X → ℂ := fun x =>
  D.run gate lab (some x.1) ψ₀ k x.2.1 x.2.2 -
    D.pt G k x.2.1 x.1 * D.run gate lab none ψ₀ k x.2.1 x.2.2

omit [AddCommGroup 𝕋] [Fintype Lab] [DecidableEq X] in
theorem qNormSq_prod3 (F : ι × 𝕋 × X → ℂ) :
    qNormSq F = ∑ i, ∑ η, qNormSq (fun p => F (i, η, p)) := by
  simp only [qNormSq, Fintype.sum_prod_type]

/-- **One step of the hybrid.** The potential does not increase, and its drop pays for the growth
of the error. -/
theorem errVec_step (hgate : ∀ k, gate k ∈ Matrix.unitaryGroup X ℂ)
    (hψ₀ : ∀ η, η ∉ G → ψ₀ η = 0) (k : ℕ) :
    0 ≤ D.potential gate lab G ψ₀ k - D.potential gate lab G ψ₀ (k + 1) ∧
    Real.sqrt (qNormSq (D.errVec gate lab G ψ₀ (k + 1))) ≤
      Real.sqrt (qNormSq (D.errVec gate lab G ψ₀ k)) +
        Real.sqrt (D.potential gate lab G ψ₀ k - D.potential gate lab G ψ₀ (k + 1)) := by
  set Ψ := D.run gate lab none ψ₀ k with hΨ
  set s : X → 𝕋 := fun p => D.shift (lab k p) with hs
  -- before the gate
  set A : ι × 𝕋 × X → ℂ := fun x =>
    D.query (lab k) (some x.1) (D.run gate lab (some x.1) ψ₀ k) x.2.1 x.2.2 -
      D.pt G (k + 1) x.2.1 x.1 * D.query (lab k) none Ψ x.2.1 x.2.2 with hA
  have hEA : qNormSq (D.errVec gate lab G ψ₀ (k + 1)) = qNormSq A := by
    rw [qNormSq_prod3, qNormSq_prod3]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun η _ => ?_
    have e : (fun p => D.errVec gate lab G ψ₀ (k + 1) (i, η, p)) =
        gate k *ᵥ (fun p => A (i, η, p)) := by
      have hsplit : (fun p => A (i, η, p)) =
          D.query (lab k) (some i) (D.run gate lab (some i) ψ₀ k) η -
            D.pt G (k + 1) η i • D.query (lab k) none Ψ η := by
        funext p
        simp [hA]
      rw [hsplit, Matrix.mulVec_sub, Matrix.mulVec_smul]
      funext p
      simp [errVec, run, hΨ]
    rw [e]
    exact qNormSq_mulVec (hgate k) _
  -- the two parts
  set B : ι × 𝕋 × X → ℂ := fun x =>
    D.phase (lab k x.2.2) (some x.1) * D.errVec gate lab G ψ₀ k (x.1, x.2.1 - s x.2.2, x.2.2)
    with hB
  set R : ι × 𝕋 × X → ℂ := fun x =>
    D.base (lab k x.2.2) *
      (D.mark (lab k x.2.2) x.1 * D.pt G k (x.2.1 - s x.2.2) x.1 - D.pt G (k + 1) x.2.1 x.1) *
        Ψ (x.2.1 - s x.2.2) x.2.2 with hR
  have hAB : A = B + R := by
    funext x
    simp only [hA, hB, hR, Pi.add_apply, query, phase, errVec, hs, hΨ]
    ring
  have hBnorm : qNormSq B = qNormSq (D.errVec gate lab G ψ₀ k) := by
    rw [qNormSq_prod3, qNormSq_prod3]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [qNormSq, hB, Complex.normSq_mul, normSq_phase, one_mul]
    exact sum_sum_shift s (fun η p => Complex.normSq (D.errVec gate lab G ψ₀ k (i, η, p)))
  -- the potential before and after
  have hΦk : D.potential gate lab G ψ₀ k =
      ∑ η, ∑ p, qNormSq (D.pt G k η) * Complex.normSq (Ψ η p) := by
    simp only [potential, qNormSq, Finset.mul_sum, hΨ]
  have hΦk1 : D.potential gate lab G ψ₀ (k + 1) =
      ∑ η, ∑ p, qNormSq (D.pt G (k + 1) (η + s p)) * Complex.normSq (Ψ η p) := by
    have h := D.sum_weight_query (fun η => qNormSq (D.pt G (k + 1) η)) (lab k) none Ψ
    rw [← h]
    refine Finset.sum_congr rfl fun η _ => ?_
    congr 1
    exact qNormSq_mulVec (hgate k) _
  have hRle : qNormSq R ≤
      D.potential gate lab G ψ₀ k - D.potential gate lab G ψ₀ (k + 1) := by
    set N : 𝕋 → X → ℝ := fun ξ p => Complex.normSq (Ψ ξ p) *
      qNormSq ((fun i => D.mark (lab k p) i * D.pt G k ξ i) - D.pt G (k + 1) (ξ + s p)) with hN
    have hReq : qNormSq R = ∑ η, ∑ p, N (η - s p) p := by
      rw [qNormSq_prod3, Finset.sum_comm]
      refine Finset.sum_congr rfl fun η _ => ?_
      simp only [qNormSq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [hN, hR, qNormSq, Complex.normSq_mul, Pi.sub_apply, sub_add_cancel,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.normSq_eq_norm_sq (D.base (lab k p)), D.norm_base]
      ring
    rw [hReq, sum_sum_shift s N, hΦk, hΦk1, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun η _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases hne : (D.reach G k η).Nonempty
    · have hstep := D.pt_step hne (lab k p)
      have h0 := Complex.normSq_nonneg (Ψ η p)
      simp only [hN]
      calc Complex.normSq (Ψ η p) *
            qNormSq ((fun i => D.mark (lab k p) i * D.pt G k η i) - D.pt G (k + 1) (η + s p))
          ≤ Complex.normSq (Ψ η p) *
              (qNormSq (D.pt G k η) - qNormSq (D.pt G (k + 1) (η + s p))) :=
            mul_le_mul_of_nonneg_left hstep h0
        _ = _ := by ring
    · have hzero : Ψ η = 0 := D.run_none_eq_zero gate lab hψ₀ k η hne
      simp [hN, hzero]
  have hRnn := qNormSq_nonneg' R
  refine ⟨by linarith, ?_⟩
  rw [hEA, hAB]
  calc Real.sqrt (qNormSq (B + R)) ≤ Real.sqrt (qNormSq B) + Real.sqrt (qNormSq R) :=
        sqrt_qNormSq_add_le B R
    _ ≤ _ := by
        rw [hBnorm]
        gcongr

omit [Fintype 𝕋] [Fintype Lab] [Fintype ι] [DecidableEq X] [Fintype X] in
theorem reach_zero_of_mem {η : 𝕋} {G : Set 𝕋} (h : η ∈ G) :
    D.reach G 0 η = {(1 : ι → ℂ)} := by
  ext z
  simp only [reach, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun hz => hz.2, fun hz => ⟨h, hz⟩⟩

omit [Fintype 𝕋] in
theorem pt_zero_of_mem {η : 𝕋} {G : Set 𝕋} (h : η ∈ G) : D.pt G 0 η = 1 := by
  have hne : (D.reach G 0 η).Nonempty := ⟨1, h, rfl⟩
  have hm := D.pt_mem hne
  rw [D.reach_zero_of_mem h, convexHull_singleton] at hm
  exact hm

/-- **The hybrid bound.** For an amplitude `ψ₀` supported on `G`, if the mark-phase vectors of all
length-`T` histories compatible with any one point have squared diameter at most `K`, then there
are multipliers `c η i` of modulus at most one, depending only on the point `η` of `𝕋`, with
`Σ_i ‖Ψ^{(i)}_T - c(·)_i Ψ_T‖² ≤ T K ‖ψ₀‖²`. -/
theorem _root_.CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower.convex_hybrid
    (hgate : ∀ k, gate k ∈ Matrix.unitaryGroup X ℂ) (hψ₀ : ∀ η, η ∉ G → ψ₀ η = 0) (T : ℕ) (K : ℝ)
    (hK : ∀ η, ∀ z ∈ D.reach G T η, ∀ z' ∈ D.reach G T η, qNormSq (z - z') ≤ K) :
    ∃ c : 𝕋 → ι → ℂ, (∀ η i, ‖c η i‖ ≤ 1) ∧
      ∑ i, ∑ η, qNormSq (D.run gate lab (some i) ψ₀ T η - c η i • D.run gate lab none ψ₀ T η) ≤
        T * K * ∑ η, qNormSq (ψ₀ η) := by
  refine ⟨D.pt G T, fun η i => D.pt_coord_le G T η i, ?_⟩
  set Φ := D.potential gate lab G ψ₀ with hΦ
  set a : ℕ → ℝ := fun k => Real.sqrt (qNormSq (D.errVec gate lab G ψ₀ k)) with ha
  set x : ℕ → ℝ := fun k => Real.sqrt (Φ k - Φ (k + 1)) with hx
  have hstep := D.errVec_step gate lab G ψ₀ hgate hψ₀
  -- the initial error vanishes
  have ha0 : a 0 = 0 := by
    have hzero : D.errVec gate lab G ψ₀ 0 = 0 := by
      funext ⟨i, η, p⟩
      by_cases hη : η ∈ G
      · simp [errVec, run, D.pt_zero_of_mem hη]
      · simp [errVec, run, hψ₀ η hη]
    simp [ha, hzero, qNormSq]
  have hgrow : ∀ k, a k ≤ ∑ t ∈ Finset.range k, x t := by
    intro k
    induction k with
    | zero => simp [ha0]
    | succ k ih =>
        rw [Finset.sum_range_succ]
        have h : a (k + 1) ≤ a k + x k := (hstep k).2
        linarith
  have hxsq : ∀ t, x t ^ 2 = Φ t - Φ (t + 1) := fun t => Real.sq_sqrt (hstep t).1
  have hsumsq : (∑ t ∈ Finset.range T, x t) ^ 2 ≤ T * (Φ 0 - Φ T) := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.range T) (f := x)
    simp only [hxsq, Finset.card_range] at h
    rwa [Finset.sum_range_sub'] at h
  have hmass : ∀ k, ∑ η, qNormSq (D.run gate lab none ψ₀ k η) = ∑ η, qNormSq (ψ₀ η) :=
    D.sum_qNormSq_run gate lab hgate none ψ₀
  -- the two ends of the potential
  have hΦ0 : Φ 0 = (Fintype.card ι : ℝ) * ∑ η, qNormSq (ψ₀ η) := by
    simp only [hΦ, potential, run, Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ => ?_
    by_cases hη : η ∈ G
    · rw [D.pt_zero_of_mem hη]
      congr 1
      simp [qNormSq, Finset.card_univ]
    · simp [hψ₀ η hη, qNormSq]
  have hΦT : ((Fintype.card ι : ℝ) - K) * ∑ η, qNormSq (ψ₀ η) ≤ Φ T := by
    rw [← hmass T, Finset.mul_sum]
    refine Finset.sum_le_sum fun η _ => ?_
    by_cases hne : (D.reach G T η).Nonempty
    · have hle := hull_normSq_ge (D.reach_norm G T η) (hK η) (D.pt_mem hne)
      exact mul_le_mul_of_nonneg_right hle (qNormSq_nonneg' _)
    · have hzero := D.run_none_eq_zero gate lab hψ₀ T η hne
      simp [hzero, qNormSq]
  have hdrop : Φ 0 - Φ T ≤ K * ∑ η, qNormSq (ψ₀ η) := by
    rw [hΦ0]
    linarith
  have han : 0 ≤ a T := Real.sqrt_nonneg _
  have hsqle : a T ^ 2 ≤ T * (K * ∑ η, qNormSq (ψ₀ η)) := by
    calc a T ^ 2 ≤ (∑ t ∈ Finset.range T, x t) ^ 2 := pow_le_pow_left₀ han (hgrow T) 2
      _ ≤ T * (Φ 0 - Φ T) := hsumsq
      _ ≤ T * (K * ∑ η, qNormSq (ψ₀ η)) :=
          mul_le_mul_of_nonneg_left hdrop (Nat.cast_nonneg T)
  have hat : a T ^ 2 = qNormSq (D.errVec gate lab G ψ₀ T) := Real.sq_sqrt (qNormSq_nonneg' _)
  rw [hat, qNormSq_prod3] at hsqle
  calc ∑ i, ∑ η, qNormSq (D.run gate lab (some i) ψ₀ T η -
        D.pt G T η i • D.run gate lab none ψ₀ T η)
      = ∑ i, ∑ η, qNormSq (fun p => D.errVec gate lab G ψ₀ T (i, η, p)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun η _ => ?_
        congr 1
    _ ≤ T * (K * ∑ η, qNormSq (ψ₀ η)) := hsqle
    _ = T * K * ∑ η, qNormSq (ψ₀ η) := by ring

end PhaseModel

/-- The abstract run is linear in its start. -/
theorem PhaseModel.run_sub {𝕋 Lab ι X : Type} [AddCommGroup 𝕋] [Fintype X]
    (D : PhaseModel 𝕋 Lab ι) (gate : ℕ → Matrix X X ℂ) (lab : ℕ → X → Lab) (c : Option ι)
    (ψ ψ' : 𝕋 → X → ℂ) (k : ℕ) :
    D.run gate lab c (ψ - ψ') k = D.run gate lab c ψ k - D.run gate lab c ψ' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      funext η
      simp only [PhaseModel.run, Pi.sub_apply]
      rw [← Matrix.mulVec_sub]
      congr 1
      funext p
      simp only [PhaseModel.query, ih, Pi.sub_apply, mul_sub]

end

end CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower
