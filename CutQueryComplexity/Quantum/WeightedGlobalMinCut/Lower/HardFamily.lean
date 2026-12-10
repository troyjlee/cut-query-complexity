import CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower.Basic

set_option autoImplicit false

/-! # The hard graphs of the lower bound

Take `m = ⌊n/4⌋` groups of four vertices `X_i, Y_i, Z_i, W_i` (the remaining `n - 4m` vertices only
carry base edges). The nuisance variables are `U_ij ∈ {0, …, M}` on **ordered** pairs of distinct
groups, and the hidden mark is `a : Option (Fin m)`. With the zero-sum vectors
`u_i = e_{X_i} - e_{Z_i}` and `v_i = e_{X_i} - e_{Y_i}`, the weight of `{s, t}` is

  `10M + 1 - Σ_{i≠j} U_ij (u_i(s) v_j(t) + u_i(t) v_j(s)) + [a = b] (u_b(s) v_b(t) + u_b(t) v_b(s))`.

* `hardGraph_cut`: the exact signed cut identity on every shore;
* `hardGraph_deficitPromise`: every hard graph satisfies `DeficitPromise` at `a.isSome`.
-/

open CutQueryComplexity QuantumQueryComplexity

namespace CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower

/-- Ordered pairs of distinct groups: the coordinates of the nuisance variables. -/
abbrev Pairs (m : ℕ) := {p : Fin m × Fin m // p.1 ≠ p.2}

section Vertices

variable {n : ℕ}

/-- The vertex `X_i`. -/
def vX (i : Fin (n / 4)) : Fin n := ⟨4 * i.val, by have := i.isLt; omega⟩
/-- The vertex `Y_i`. -/
def vY (i : Fin (n / 4)) : Fin n := ⟨4 * i.val + 1, by have := i.isLt; omega⟩
/-- The vertex `Z_i`. -/
def vZ (i : Fin (n / 4)) : Fin n := ⟨4 * i.val + 2, by have := i.isLt; omega⟩

/-- The zero-sum vector `u_i = e_{X_i} - e_{Z_i}`. -/
def uu (i : Fin (n / 4)) (s : Fin n) : ℤ :=
  (if s = vX i then 1 else 0) - (if s = vZ i then 1 else 0)

/-- The zero-sum vector `v_i = e_{X_i} - e_{Y_i}`. -/
def vv (i : Fin (n / 4)) (s : Fin n) : ℤ :=
  (if s = vX i then 1 else 0) - (if s = vY i then 1 else 0)

/-- `u_i(S) = [X_i ∈ S] - [Z_i ∈ S]`. -/
def uS (i : Fin (n / 4)) (S : Finset (Fin n)) : ℤ :=
  (if vX i ∈ S then 1 else 0) - (if vZ i ∈ S then 1 else 0)

/-- `v_i(S) = [X_i ∈ S] - [Y_i ∈ S]`. -/
def vS (i : Fin (n / 4)) (S : Finset (Fin n)) : ℤ :=
  (if vX i ∈ S then 1 else 0) - (if vY i ∈ S then 1 else 0)

theorem sum_uu (i : Fin (n / 4)) (S : Finset (Fin n)) : ∑ s ∈ S, uu i s = uS i S := by
  simp [uu, uS, Finset.sum_sub_distrib, Finset.sum_ite_eq']

theorem sum_vv (i : Fin (n / 4)) (S : Finset (Fin n)) : ∑ s ∈ S, vv i s = vS i S := by
  simp [vv, vS, Finset.sum_sub_distrib, Finset.sum_ite_eq']

theorem sum_uu_univ (i : Fin (n / 4)) : ∑ s, uu i s = 0 := by
  rw [sum_uu]; simp [uS]

theorem sum_vv_univ (i : Fin (n / 4)) : ∑ s, vv i s = 0 := by
  rw [sum_vv]; simp [vS]

theorem vX_ne_vZ (i j : Fin (n / 4)) : vX i ≠ vZ j := by
  intro h
  have := congrArg Fin.val h
  simp only [vX, vZ] at this
  omega

theorem vX_ne_vY (i j : Fin (n / 4)) : vX i ≠ vY j := by
  intro h
  have := congrArg Fin.val h
  simp only [vX, vY] at this
  omega

theorem vY_ne_vZ (i j : Fin (n / 4)) : vY i ≠ vZ j := by
  intro h
  have := congrArg Fin.val h
  simp only [vY, vZ] at this
  omega

theorem uu_ne_zero {i : Fin (n / 4)} {s : Fin n} (h : uu i s ≠ 0) : s.val / 4 = i.val := by
  unfold uu at h
  by_cases hX : s = vX i
  · subst hX; simp only [vX]; omega
  by_cases hZ : s = vZ i
  · subst hZ; simp only [vZ]; omega
  · simp [hX, hZ] at h

theorem vv_ne_zero {i : Fin (n / 4)} {s : Fin n} (h : vv i s ≠ 0) : s.val / 4 = i.val := by
  unfold vv at h
  by_cases hX : s = vX i
  · subst hX; simp only [vX]; omega
  by_cases hY : s = vY i
  · subst hY; simp only [vY]; omega
  · simp [hX, hY] at h

theorem abs_uu_le (i : Fin (n / 4)) (s : Fin n) : |uu i s| ≤ 1 := by
  unfold uu
  by_cases hX : s = vX i
  · simp [hX, vX_ne_vZ]
  · by_cases hZ : s = vZ i
    · simp [hZ, (vX_ne_vZ i i).symm]
    · simp [hX, hZ]

theorem abs_vv_le (i : Fin (n / 4)) (s : Fin n) : |vv i s| ≤ 1 := by
  unfold vv
  by_cases hX : s = vX i
  · simp [hX, vX_ne_vY]
  · by_cases hY : s = vY i
    · simp [hY, (vX_ne_vY i i).symm]
    · simp [hX, hY]

/-- At most one group sees a vertex through `u`. -/
theorem sum_abs_uu_le (s : Fin n) : ∑ i, |uu i s| ≤ 1 := by
  by_cases h : ∃ i₀ : Fin (n / 4), uu i₀ s ≠ 0
  · obtain ⟨i₀, hi₀⟩ := h
    rw [Finset.sum_eq_single i₀]
    · exact abs_uu_le _ _
    · intro j _ hj
      rw [abs_eq_zero]
      by_contra hne
      exact hj (Fin.ext ((uu_ne_zero hne).symm.trans (uu_ne_zero hi₀)))
    · simp
  · push Not at h
    simp [h]

/-- At most one group sees a vertex through `v`. -/
theorem sum_abs_vv_le (s : Fin n) : ∑ i, |vv i s| ≤ 1 := by
  by_cases h : ∃ i₀ : Fin (n / 4), vv i₀ s ≠ 0
  · obtain ⟨i₀, hi₀⟩ := h
    rw [Finset.sum_eq_single i₀]
    · exact abs_vv_le _ _
    · intro j _ hj
      rw [abs_eq_zero]
      by_contra hne
      exact hj (Fin.ext ((vv_ne_zero hne).symm.trans (vv_ne_zero hi₀)))
    · simp
  · push Not at h
    simp [h]

/-- The bilinear correction of the weights. -/
def delta (U : Pairs (n / 4) → ℤ) (a : Option (Fin (n / 4))) (s t : Fin n) : ℤ :=
  -(∑ p : Pairs (n / 4), U p * (uu p.1.1 s * vv p.1.2 t + uu p.1.1 t * vv p.1.2 s)) +
    ∑ b : Fin (n / 4), if a = some b then uu b s * vv b t + uu b t * vv b s else 0

theorem delta_symm (U : Pairs (n / 4) → ℤ) (a : Option (Fin (n / 4))) (s t : Fin n) :
    delta U a s t = delta U a t s := by
  unfold delta
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun p _ => by ring
  · exact Finset.sum_congr rfl fun b _ => by split_ifs <;> ring

/-- A sum over ordered pairs of distinct groups of a product is at most the product of sums. -/
theorem sum_pairs_abs_le (f g : Fin (n / 4) → ℤ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    ∑ p : Pairs (n / 4), f p.1.1 * g p.1.2 ≤ (∑ i, f i) * ∑ j, g j := by
  calc ∑ p : Pairs (n / 4), f p.1.1 * g p.1.2
      = ∑ x ∈ (Finset.univ : Finset (Pairs (n / 4))).map (Function.Embedding.subtype _),
          f x.1 * g x.2 := by
        rw [Finset.sum_map]; rfl
    _ ≤ ∑ x : Fin (n / 4) × Fin (n / 4), f x.1 * g x.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun x _ _ => mul_nonneg (hf _) (hg _)
    _ = (∑ i, f i) * ∑ j, g j := by
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- **Size of the correction**: for `0 ≤ U ≤ M` and `M ≥ 1`, `|delta| ≤ 2M`. -/
theorem abs_delta_le {M : ℤ} (hM : 1 ≤ M) {U : Pairs (n / 4) → ℤ}
    (h0 : ∀ p, 0 ≤ U p) (hU : ∀ p, U p ≤ M) (a : Option (Fin (n / 4))) (s t : Fin n) :
    |delta U a s t| ≤ 2 * M := by
  have hb2 : ∀ b : Fin (n / 4), |uu b s * vv b t + uu b t * vv b s| ≤ 2 := fun b => by
    have h₁ : |uu b s * vv b t| ≤ 1 := by
      rw [abs_mul]; nlinarith [abs_uu_le b s, abs_vv_le b t, abs_nonneg (uu b s), abs_nonneg (vv b t)]
    have h₂ : |uu b t * vv b s| ≤ 1 := by
      rw [abs_mul]; nlinarith [abs_uu_le b t, abs_vv_le b s, abs_nonneg (uu b t), abs_nonneg (vv b s)]
    exact (abs_add_le _ _).trans (by linarith)
  have hmark : |∑ b : Fin (n / 4), if a = some b then uu b s * vv b t + uu b t * vv b s else 0|
      ≤ 2 := by
    cases a with
    | none => simp
    | some b => simpa using hb2 b
  by_cases hgrp : s.val / 4 = t.val / 4
  · -- same group: the nuisance sum vanishes
    have hzero : ∑ p : Pairs (n / 4), U p * (uu p.1.1 s * vv p.1.2 t + uu p.1.1 t * vv p.1.2 s)
        = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      have hne : p.1.1.val ≠ p.1.2.val := fun h => p.2 (Fin.ext h)
      have h₁ : uu p.1.1 s * vv p.1.2 t = 0 := by
        by_contra h
        have hu := uu_ne_zero (left_ne_zero_of_mul h)
        have hv := vv_ne_zero (right_ne_zero_of_mul h)
        omega
      have h₂ : uu p.1.1 t * vv p.1.2 s = 0 := by
        by_contra h
        have hu := uu_ne_zero (left_ne_zero_of_mul h)
        have hv := vv_ne_zero (right_ne_zero_of_mul h)
        omega
      rw [h₁, h₂]; simp
    unfold delta
    rw [hzero, neg_zero, zero_add]
    linarith
  · -- different groups: the mark vanishes
    have hzero : (∑ b : Fin (n / 4), if a = some b then uu b s * vv b t + uu b t * vv b s else 0)
        = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      have h₁ : uu b s * vv b t = 0 := by
        by_contra h
        have hu := uu_ne_zero (left_ne_zero_of_mul h)
        have hv := vv_ne_zero (right_ne_zero_of_mul h)
        omega
      have h₂ : uu b t * vv b s = 0 := by
        by_contra h
        have hu := uu_ne_zero (left_ne_zero_of_mul h)
        have hv := vv_ne_zero (right_ne_zero_of_mul h)
        omega
      rw [h₁, h₂]; simp
    unfold delta
    rw [hzero, add_zero, abs_neg]
    have hpart : ∀ x y : Fin n,
        ∑ p : Pairs (n / 4), U p * |uu p.1.1 x * vv p.1.2 y| ≤ M := by
      intro x y
      calc ∑ p : Pairs (n / 4), U p * |uu p.1.1 x * vv p.1.2 y|
          ≤ ∑ p : Pairs (n / 4), M * (|uu p.1.1 x| * |vv p.1.2 y|) := by
            refine Finset.sum_le_sum fun p _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hU p) (by positivity)
        _ = M * ∑ p : Pairs (n / 4), |uu p.1.1 x| * |vv p.1.2 y| := by
            rw [Finset.mul_sum]
        _ ≤ M * ((∑ i, |uu i x|) * ∑ j, |vv j y|) :=
            mul_le_mul_of_nonneg_left
              (sum_pairs_abs_le _ _ (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)) (by linarith)
        _ ≤ M * (1 * 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            exact mul_le_mul (sum_abs_uu_le x) (sum_abs_vv_le y)
              (Finset.sum_nonneg fun _ _ => abs_nonneg _) zero_le_one
        _ = M := by ring
    calc |∑ p : Pairs (n / 4), U p * (uu p.1.1 s * vv p.1.2 t + uu p.1.1 t * vv p.1.2 s)|
        ≤ ∑ p : Pairs (n / 4), |U p * (uu p.1.1 s * vv p.1.2 t + uu p.1.1 t * vv p.1.2 s)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p : Pairs (n / 4), (U p * |uu p.1.1 s * vv p.1.2 t| +
            U p * |uu p.1.1 t * vv p.1.2 s|) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [abs_mul, abs_of_nonneg (h0 p), ← mul_add]
          exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (h0 p)
      _ = (∑ p : Pairs (n / 4), U p * |uu p.1.1 s * vv p.1.2 t|) +
            ∑ p : Pairs (n / 4), U p * |uu p.1.1 t * vv p.1.2 s| := Finset.sum_add_distrib
      _ ≤ 2 * M := by linarith [hpart s t, hpart t s]

/-- The integer weight of `{s, t}`. -/
def hardW (M : ℕ) (U : Pairs (n / 4) → ℤ) (a : Option (Fin (n / 4))) (s t : Fin n) : ℤ :=
  if s = t then 0 else 10 * (M : ℤ) + 1 + delta U a s t

/-- The nuisance variables as integers. -/
def castU {M : ℕ} (U : Pairs (n / 4) → Fin (M + 1)) : Pairs (n / 4) → ℤ :=
  fun p => ((U p).val : ℤ)

theorem hardW_bounds {M : ℕ} (hM : 1 ≤ M) (U : Pairs (n / 4) → Fin (M + 1))
    (a : Option (Fin (n / 4))) {s t : Fin n} (hst : s ≠ t) :
    8 * (M : ℤ) ≤ hardW M (castU U) a s t ∧ hardW M (castU U) a s t ≤ 13 * (M : ℤ) := by
  have hM' : (1 : ℤ) ≤ M := by exact_mod_cast hM
  have h := abs_delta_le hM' (U := castU U) (fun p => by simp [castU])
    (fun p => by
      have := (U p).isLt
      simp only [castU]
      omega) a s t
  rw [abs_le] at h
  rw [hardW, ite_eq_right hst]
  constructor <;> linarith [h.1, h.2]

/-- **The hard graph** of nuisance `U` and mark `a`. -/
def hardGraph {M : ℕ} (hM : 1 ≤ M) (U : Pairs (n / 4) → Fin (M + 1))
    (a : Option (Fin (n / 4))) : CapacityGraph (Fin n) (13 * M) where
  w s t := ⟨(hardW M (castU U) a s t).toNat, by
    by_cases hst : s = t
    · simp [hardW, hst]
    · have := (hardW_bounds hM U a hst).2
      omega⟩
  symm s t := by
    apply Fin.ext
    simp only [hardW]
    by_cases hst : s = t
    · simp [hst]
    · rw [ite_eq_right hst, ite_eq_right (Ne.symm hst), delta_symm]
  diag v := by
    apply Fin.ext
    simp [hardW]

theorem hardGraph_w_cast {M : ℕ} (hM : 1 ≤ M) (U : Pairs (n / 4) → Fin (M + 1))
    (a : Option (Fin (n / 4))) {s t : Fin n} (hst : s ≠ t) :
    (((hardGraph hM U a).w s t : ℕ) : ℤ) = 10 * (M : ℤ) + 1 + delta (castU U) a s t := by
  have hlow := (hardW_bounds hM U a hst).1
  have : (((hardGraph hM U a).w s t : ℕ) : ℤ) = hardW M (castU U) a s t := by
    simp only [hardGraph]
    exact Int.toNat_of_nonneg (by have : (0 : ℤ) ≤ M := by positivity
                                  linarith)
  rw [this]
  simp [hardW, hst]

/-- Cross sum of a product whose second factor has zero total. -/
theorem sum_cross (S : Finset (Fin n)) (f g : Fin n → ℤ) (hg : ∑ t, g t = 0) :
    ∑ s ∈ S, ∑ t ∈ Sᶜ, f s * g t = -((∑ s ∈ S, f s) * ∑ s ∈ S, g s) := by
  have hcompl : ∑ t ∈ Sᶜ, g t = -∑ t ∈ S, g t := by
    have := Finset.sum_add_sum_compl S g
    linarith
  simp only [← Finset.mul_sum, hcompl, ← Finset.sum_mul]
  ring

/-- **The signed cut identity.** The exact integer cut of the hard graph on every shore `S`. -/
theorem hardGraph_cut {M : ℕ} (hM : 1 ≤ M) (U : Pairs (n / 4) → Fin (M + 1))
    (a : Option (Fin (n / 4))) (S : Finset (Fin n)) :
    (((hardGraph hM U a).cut S : ℕ) : ℤ) =
      (10 * (M : ℤ) + 1) * (S.card * Sᶜ.card) +
        2 * ∑ p : Pairs (n / 4), ((U p).val : ℤ) * (uS p.1.1 S * vS p.1.2 S) -
        2 * ∑ b : Fin (n / 4), if a = some b then uS b S * vS b S else 0 := by
  have hpt : ∀ s ∈ S, ∀ t ∈ Sᶜ, (((hardGraph hM U a).w s t : ℕ) : ℤ) =
      10 * (M : ℤ) + 1 + delta (castU U) a s t := fun s hs t ht =>
    hardGraph_w_cast hM U a (by rintro rfl; exact (Finset.mem_compl.mp ht) hs)
  have hcross₁ : ∀ i j : Fin (n / 4), ∑ s ∈ S, ∑ t ∈ Sᶜ, uu i s * vv j t = -(uS i S * vS j S) := by
    intro i j
    rw [sum_cross S _ _ (sum_vv_univ j), sum_uu, sum_vv]
  have hcross₂ : ∀ i j : Fin (n / 4), ∑ s ∈ S, ∑ t ∈ Sᶜ, uu i t * vv j s = -(uS i S * vS j S) := by
    intro i j
    have h := sum_cross S (vv j) (uu i) (sum_uu_univ i)
    rw [sum_uu, sum_vv] at h
    calc ∑ s ∈ S, ∑ t ∈ Sᶜ, uu i t * vv j s
        = ∑ s ∈ S, ∑ t ∈ Sᶜ, vv j s * uu i t :=
          Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => mul_comm _ _
      _ = -(uS i S * vS j S) := by rw [h]; ring
  have hboth : ∀ i j : Fin (n / 4),
      ∑ s ∈ S, ∑ t ∈ Sᶜ, (uu i s * vv j t + uu i t * vv j s) = -(2 * (uS i S * vS j S)) := by
    intro i j
    simp only [Finset.sum_add_distrib, hcross₁, hcross₂]
    ring
  have hdelta : ∑ s ∈ S, ∑ t ∈ Sᶜ, delta (castU U) a s t =
      2 * ∑ p : Pairs (n / 4), ((U p).val : ℤ) * (uS p.1.1 S * vS p.1.2 S) -
        2 * ∑ b : Fin (n / 4), if a = some b then uS b S * vS b S else 0 := by
    have h₁ : ∑ s ∈ S, ∑ t ∈ Sᶜ, ∑ p : Pairs (n / 4),
        castU U p * (uu p.1.1 s * vv p.1.2 t + uu p.1.1 t * vv p.1.2 s) =
        -(2 * ∑ p : Pairs (n / 4), ((U p).val : ℤ) * (uS p.1.1 S * vS p.1.2 S)) := by
      calc ∑ s ∈ S, ∑ t ∈ Sᶜ, ∑ p : Pairs (n / 4),
            castU U p * (uu p.1.1 s * vv p.1.2 t + uu p.1.1 t * vv p.1.2 s)
          = ∑ s ∈ S, ∑ p : Pairs (n / 4), ∑ t ∈ Sᶜ,
              castU U p * (uu p.1.1 s * vv p.1.2 t + uu p.1.1 t * vv p.1.2 s) :=
            Finset.sum_congr rfl fun s _ => Finset.sum_comm
        _ = ∑ p : Pairs (n / 4), ∑ s ∈ S, ∑ t ∈ Sᶜ,
              castU U p * (uu p.1.1 s * vv p.1.2 t + uu p.1.1 t * vv p.1.2 s) := Finset.sum_comm
        _ = ∑ p : Pairs (n / 4), castU U p *
              ∑ s ∈ S, ∑ t ∈ Sᶜ, (uu p.1.1 s * vv p.1.2 t + uu p.1.1 t * vv p.1.2 s) :=
            Finset.sum_congr rfl fun p _ => by simp only [Finset.mul_sum]
        _ = -(2 * ∑ p : Pairs (n / 4), ((U p).val : ℤ) * (uS p.1.1 S * vS p.1.2 S)) := by
            simp only [hboth, castU]
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun p _ => by ring
    have h₂ : ∑ s ∈ S, ∑ t ∈ Sᶜ, (∑ b : Fin (n / 4),
        if a = some b then uu b s * vv b t + uu b t * vv b s else 0) =
        -(2 * ∑ b : Fin (n / 4), if a = some b then uS b S * vS b S else 0) := by
      cases a with
      | none => simp
      | some b₀ => simpa using hboth b₀ b₀
    unfold delta
    simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [h₁, h₂]
    ring
  unfold CapacityGraph.cut
  push_cast
  calc ∑ s ∈ S, ∑ t ∈ Sᶜ, (((hardGraph hM U a).w s t : ℕ) : ℤ)
      = ∑ s ∈ S, ∑ t ∈ Sᶜ, (10 * (M : ℤ) + 1 + delta (castU U) a s t) :=
        Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t ht => hpt s hs t ht
    _ = (10 * (M : ℤ) + 1) * (S.card * Sᶜ.card) +
          ∑ s ∈ S, ∑ t ∈ Sᶜ, delta (castU U) a s t := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        ring
    _ = _ := by rw [hdelta]; ring

/-- On a singleton `u` and `v` are the coordinate values. -/
theorem uS_singleton (i : Fin (n / 4)) (x : Fin n) : uS i {x} = uu i x := by
  rw [← sum_uu, Finset.sum_singleton]

theorem vS_singleton (i : Fin (n / 4)) (x : Fin n) : vS i {x} = vv i x := by
  rw [← sum_vv, Finset.sum_singleton]

/-- The diagonal product is the indicator of `X_b`. -/
theorem uu_mul_vv (b : Fin (n / 4)) (x : Fin n) :
    uu b x * vv b x = if x = vX b then 1 else 0 := by
  unfold uu vv
  by_cases hX : x = vX b
  · simp [hX, vX_ne_vZ, vX_ne_vY]
  · by_cases hZ : x = vZ b
    · subst hZ
      simp [(vX_ne_vZ b b).symm, (vY_ne_vZ b b).symm]
    · simp [hX, hZ]

/-- The singleton cut of a hard graph. -/
theorem hardGraph_cut_singleton {M : ℕ} (hM : 1 ≤ M) (U : Pairs (n / 4) → Fin (M + 1))
    (a : Option (Fin (n / 4))) (x : Fin n) :
    (((hardGraph hM U a).cut {x} : ℕ) : ℤ) =
      (10 * (M : ℤ) + 1) * ((n - 1 : ℕ) : ℤ) -
        2 * ∑ b : Fin (n / 4), if a = some b then (if x = vX b then 1 else 0) else 0 := by
  rw [hardGraph_cut]
  have hzero : ∑ p : Pairs (n / 4), ((U p).val : ℤ) * (uS p.1.1 {x} * vS p.1.2 {x}) = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [uS_singleton, vS_singleton]
    have hne : p.1.1.val ≠ p.1.2.val := fun h => p.2 (Fin.ext h)
    have : uu p.1.1 x * vv p.1.2 x = 0 := by
      by_contra h
      have hu := uu_ne_zero (left_ne_zero_of_mul h)
      have hv := vv_ne_zero (right_ne_zero_of_mul h)
      omega
    rw [this, mul_zero]
  have hdiag : ∀ b : Fin (n / 4),
      (if a = some b then uS b {x} * vS b {x} else 0) =
        if a = some b then (if x = vX b then (1 : ℤ) else 0) else 0 := fun b => by
    rw [uS_singleton, vS_singleton, uu_mul_vv]
  simp only [hzero, hdiag, Finset.card_singleton, Finset.card_compl, Fintype.card_fin]
  ring

/-- **Every hard graph satisfies the deficit promise** at the flag `a.isSome`. (For `n ≥ 2` the two
flags are exclusive; at `n = 1` the degree is `0` and truncated subtraction makes both hold.) -/
theorem hardGraph_deficitPromise {M : ℕ} (hM : 1 ≤ M) (U : Pairs (n / 4) → Fin (M + 1))
    (a : Option (Fin (n / 4))) : DeficitPromise (hardGraph hM U a) a.isSome := by
  refine ⟨fun s t hst => ?_, ?_⟩
  · have h := hardGraph_w_cast hM U a hst
    have hb := (hardW_bounds hM U a hst).1
    rw [hardW, ite_eq_right hst] at hb
    have : (8 * (M : ℤ)) ≤ (((hardGraph hM U a).w s t : ℕ) : ℤ) := by rw [h]; exact hb
    exact_mod_cast this
  · cases a with
    | none =>
        intro v
        have h := hardGraph_cut_singleton hM U none v
        simp only [reduceCtorEq, ite_false, Finset.sum_const_zero, mul_zero, sub_zero] at h
        have : (((hardGraph hM U none).cut {v} : ℕ) : ℤ) = ((degree0 n M : ℕ) : ℤ) := by
          rw [h, degree0]; push_cast; ring
        exact_mod_cast this
    | some b =>
        have hn : 4 ≤ n := by
          have := b.isLt
          omega
        have hd : 2 ≤ degree0 n M := by
          unfold degree0
          have : 3 ≤ n - 1 := by omega
          nlinarith
        refine ⟨vX b, ?_, fun v hv => ?_⟩
        · have h := hardGraph_cut_singleton hM U (some b) (vX b)
          simp only [Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
          have : (((hardGraph hM U (some b)).cut {vX b} : ℕ) : ℤ) =
              ((degree0 n M - 2 : ℕ) : ℤ) := by
            rw [h, Nat.cast_sub hd, degree0]; push_cast; ring
          exact_mod_cast this
        · have h := hardGraph_cut_singleton hM U (some b) v
          simp only [Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hv,
            ite_false, mul_zero, sub_zero] at h
          have : (((hardGraph hM U (some b)).cut {v} : ℕ) : ℤ) = ((degree0 n M : ℕ) : ℤ) := by
            rw [h, degree0]; push_cast; ring
          exact_mod_cast this

end Vertices

end CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower
