import CutQueryComplexity.Quantum.WeightedGlobalMinCut.SpectralProg

set_option autoImplicit false

/-! # Honest runs of the spectral program

With the honest product oracle `productRead G`:

* `degEst_honest`: the two degree products give the residual degrees `degOf (layerW …)`;
* `eval_applyB_honest`: one `applyB` step computes `B x` exactly, provided the numerators of
  `J₀ x` at the step's scale are integers below `2^b` in absolute value;
* `dyadic_iter`: the iterates `B^s ω` of an integer vector `ω` have denominator `2^{2sσ}`;
* `norm_iter_le`, `abs_le_norm_toLp`: **for a spread residual** (nonnegative weights, so the
  eigenvalues of `B` lie in `[−1, 1]`) the iterates of a vector with entries in `[0, 2^κ]` have
  entries at most `n 2^κ`; for an **integer** vector with entries in `[0, 2^κ]` (such as a grid
  column) every step's numerators are therefore exact integers below `2^{spBits}`
  (`numer_exact`, `numer_bound`; without integrality the first product step already rounds);
* `eval_colProg_honest`: for a spread residual and honest answers, one test column returns
  `(B^t ω, B^{t+1} ω)` exactly. Without the spread promise the numerators can overflow their
  scheduled bits and the result need not be `B^t ω` (the budget is still exact).
-/

open scoped RealInnerProductSpace
open CutQueryComplexity.StarContraction2022.Quantum

namespace CutQueryComplexity.Quantum.WeightedGlobalMinCut

noncomputable section

/-- The matrix-vector product. -/
def bMul {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun u => ∑ v, B u v * x v

theorem toLp_bMul {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    WithLp.toLp 2 (bMul B x) = Matrix.toEuclideanLin B (WithLp.toLp 2 x) := by
  ext u
  rw [toEuclideanLin_apply_ofLp]
  rfl

theorem list_sum_map_range (f : ℕ → ℤ) (b : ℕ) :
    ((List.range b).map f).sum = ∑ β ∈ Finset.range b, f β := by
  induction b with
  | zero => simp
  | succ b ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- **`B x` in closed form**: `(B x)_u = [d_u > 0] x_u − J₀(u) (d_u J₀(u) x_u − Σ_v a_uv J₀(v) x_v)`. -/
theorem bMul_layerB_apply {n : ℕ} (σ : ℕ) (a : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (u : Fin n) :
    bMul (layerB σ a) x u = (if 0 < degOf a u then x u else 0) -
      jz σ (degOf a u) * (degOf a u * (jz σ (degOf a u) * x u) -
        ∑ v, a u v * (jz σ (degOf a v) * x v)) := by
  simp only [bMul, layerB, lap, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single u]
    · by_cases hu : 0 < degOf a u <;> simp [hu]
    · intro v _ hv; simp [Ne.symm hv]
    · simp
  · have h : ∀ v, jz σ (degOf a u) * ((if u = v then degOf a u else 0) - a u v) *
        jz σ (degOf a v) * x v = (if u = v then jz σ (degOf a u) * (degOf a u *
          (jz σ (degOf a u) * x u)) else 0) - jz σ (degOf a u) * (a u v * (jz σ (degOf a v) * x v)) := by
      intro v
      by_cases huv : u = v
      · subst huv; simp only [ite_true]; ring
      · simp only [huv, ite_false]; ring
    rw [Finset.sum_congr rfl fun v _ => h v, Finset.sum_sub_distrib, Finset.sum_ite_eq, mul_sub,
      Finset.mul_sum]
    simp only [Finset.mem_univ, ite_true]

section Honest

variable {n W : ℕ} {side : Fin n → Bool} {G : CapacityGraph (Fin n) W} {H₀ : Fin n → Fin n → ℕ}

theorem mem_rowsOf {i : Fin n} : i ∈ rowsOf side ↔ side i = false := by simp [rowsOf]

theorem productRead_rows {z : Finset (Fin n)} (hz : z ⊆ rowsOf side) {j : Fin n}
    (hj : side j = true) : ((productRead G z j : ℕ) : ℤ) = ∑ i ∈ z, ((G.w i j : ℕ) : ℤ) := by
  have hjz : j ∉ z := fun h => by have := mem_rowsOf.mp (hz h); rw [hj] at this; exact absurd this (by simp)
  rw [productRead_val, productNat_of_not_mem G z hjz]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by rw [G.symm]

/-- **The honest degree products give the residual degrees.** -/
theorem degEst_honest (u : Fin n) :
    degEst side H₀ (productRead G (cols side)) (productRead G (rowsOf side)) u =
      degOf (layerW side G H₀) u := by
  unfold degEst
  by_cases hu : side u = false
  · rw [ite_eq_left hu, degOf_layerW_row hu]
    have h := productRead_cols (side := side) G (subset_refl _) hu
    have h' : ((productRead G (cols side) u : ℕ) : ℝ) = ∑ j ∈ cols side, ((G.w u j : ℕ) : ℝ) := by
      exact_mod_cast h
    rw [h', rowDeg]
    push_cast
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp [resid]
  · have hu' : side u = true := by simpa using hu
    rw [ite_eq_right hu, degOf_layerW_col hu']
    have h := productRead_rows (G := G) (side := side) (subset_refl _) hu'
    have h' : ((productRead G (rowsOf side) u : ℕ) : ℝ) = ∑ i ∈ rowsOf side, ((G.w i u : ℕ) : ℝ) := by
      exact_mod_cast h
    rw [h', ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp [resid]

theorem bitSet_zero (N : Fin n → ℤ) (β : ℕ) : bitSet side N β 0 =
    (cols side).filter fun v => 0 < N v ∧ (N v).natAbs.testBit β := rfl
theorem bitSet_one (N : Fin n → ℤ) (β : ℕ) : bitSet side N β 1 =
    (cols side).filter fun v => N v < 0 ∧ (N v).natAbs.testBit β := rfl
theorem bitSet_two (N : Fin n → ℤ) (β : ℕ) : bitSet side N β 2 =
    (rowsOf side).filter fun v => 0 < N v ∧ (N v).natAbs.testBit β := rfl
theorem bitSet_three (N : Fin n → ℤ) (β : ℕ) : bitSet side N β 3 =
    (rowsOf side).filter fun v => N v < 0 ∧ (N v).natAbs.testBit β := rfl

theorem eval_bitProg (read : Finset (Fin n) → ProductAnswer n W) (N : Fin n → ℤ) (β : ℕ) :
    (bitProg (W := W) side N β).eval read = (β, fun j => read (bitSet side N β j)) := by
  simp only [bitProg, Prog.eval_bind, Prog.eval_ask, Prog.eval_pure]
  congr 1
  funext j
  fin_cases j <;> rfl

/-- **Bits decode to the weighted sums**, on honest answers. -/
theorem anFromBits_honest (N : Fin n → ℤ) (b : ℕ) (hN : ∀ v, N v < 2 ^ b ∧ -(2 ^ b) < N v)
    (u : Fin n) :
    anFromBits side ((List.range b).map fun β => (β, fun j => productRead G (bitSet side N β j))) u =
      if side u = false then ∑ j ∈ cols side, ((G.w u j : ℕ) : ℤ) * N j
      else ∑ i ∈ rowsOf side, ((G.w i u : ℕ) : ℤ) * N i := by
  unfold anFromBits
  rw [List.map_map, list_sum_map_range]
  by_cases hu : side u = false
  · simp only [Function.comp, hu, ite_true]
    rw [weighted_sum_bits (cols side) (fun j => ((G.w u j : ℕ) : ℤ)) N b fun j _ => hN j]
    refine Finset.sum_congr rfl fun β _ => ?_
    congr 1
    rw [bitSet_zero, bitSet_one, productRead_cols G (Finset.filter_subset _ _) hu,
      productRead_cols G (Finset.filter_subset _ _) hu]
  · have hu' : side u = true := by simpa using hu
    simp only [Function.comp, hu', Bool.true_eq_false, ite_false]
    rw [weighted_sum_bits (rowsOf side) (fun i => ((G.w i u : ℕ) : ℤ)) N b fun j _ => hN j]
    refine Finset.sum_congr rfl fun β _ => ?_
    congr 1
    rw [bitSet_two, bitSet_three, productRead_rows (Finset.filter_subset _ _) hu',
      productRead_rows (Finset.filter_subset _ _) hu']

/-- The honest residual product `A N`. -/
theorem arN_honest (N : Fin n → ℤ) (u : Fin n) :
    (((if side u = false then ∑ j ∈ cols side, ((G.w u j : ℕ) : ℤ) * N j
        else ∑ i ∈ rowsOf side, ((G.w i u : ℕ) : ℤ) * N i) -
      (if side u = false then ∑ j ∈ cols side, (H₀ u j : ℤ) * N j
        else ∑ i ∈ rowsOf side, (H₀ i u : ℤ) * N i) : ℤ) : ℝ) =
      ∑ v, layerW side G H₀ u v * (N v : ℝ) := by
  by_cases hu : side u = false
  · simp only [hu, ite_true]
    rw [cols, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    push_cast
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : side v = true
    · simp [hv, layerW, hu, resid]; ring
    · simp [hv, layerW, hu]
  · have hu' : side u = true := by simpa using hu
    simp only [hu', Bool.true_eq_false, ite_false]
    rw [rowsOf, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    push_cast
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : side v = false
    · simp [hv, layerW, hu', resid]; ring
    · simp [hv, layerW, hu']

/-- **One honest `applyB` step is `B x`**, when the numerators are exact and below `2^b`. -/
theorem eval_applyB_honest (σ b e : ℕ) (x : Fin n → ℝ)
    (hint : ∀ v, ((numer e (jz σ (degOf (layerW side G H₀) v) * x v) : ℤ) : ℝ) =
      jz σ (degOf (layerW side G H₀) v) * x v * 2 ^ e)
    (hN : ∀ v, numer e (jz σ (degOf (layerW side G H₀) v) * x v) < 2 ^ b ∧
      -(2 ^ b) < numer e (jz σ (degOf (layerW side G H₀) v) * x v)) :
    (applyB side H₀ σ b e (degOf (layerW side G H₀)) x).eval (productRead G) =
      bMul (layerB σ (layerW side G H₀)) x := by
  funext u
  simp only [applyB, Prog.eval_map, eval_progMapList, eval_bitProg]
  rw [anFromBits_honest _ b hN u, arN_honest, bMul_layerB_apply]
  congr 2
  rw [sub_right_inj, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hint v]
  field_simp

end Honest

/-! ## Dyadic iterates -/

/-- The integer numerator of `J₀`. -/
def jzNum (σ : ℕ) (d : ℝ) : ℤ := if 0 < d then ⌊(2 : ℝ) ^ σ / Real.sqrt d⌋ else 0

theorem jz_eq_jzNum (σ : ℕ) (d : ℝ) : jz σ d = (jzNum σ d : ℝ) / 2 ^ σ := by
  unfold jz jzNum
  split_ifs <;> simp

theorem jz_le_one {σ : ℕ} {d : ℝ} (hD : ∃ D : ℤ, d = D) : jz σ d ≤ 1 := by
  obtain ⟨D, rfl⟩ := hD
  by_cases hd : (0 : ℝ) < D
  · have h1 : (1 : ℝ) ≤ D := by
      have : (0 : ℤ) < D := by exact_mod_cast hd
      exact_mod_cast this
    have hs : 1 ≤ Real.sqrt D := by rw [Real.one_le_sqrt]; exact h1
    refine (jz_le_inv_sqrt hd).trans ?_
    rw [div_le_one (by linarith)]; exact hs
  · unfold jz; rw [ite_eq_right hd]; norm_num

/-- The algebra of one dyadic step. -/
theorem dyadic_combo {n : ℕ} (P Q : ℝ) (hP : P ≠ 0) (hQ : Q ≠ 0) (jzv d y : Fin n → ℝ)
    (a : Fin n → Fin n → ℝ) (m D M : Fin n → ℤ) (A : Fin n → Fin n → ℤ)
    (hj : ∀ v, jzv v = m v / P) (hd : ∀ v, d v = D v) (ha : ∀ u v, a u v = A u v)
    (hy : ∀ v, y v = M v / Q) (u : Fin n) :
    ((if 0 < d u then y u else 0) - jzv u * (d u * (jzv u * y u) -
        ∑ v, a u v * (jzv v * y v))) * (Q * P * P) =
      (((if 0 < D u then M u else 0 : ℤ)) : ℝ) * (P * P) -
        (m u : ℝ) * ((D u : ℝ) * m u * M u - ∑ v, (A u v : ℝ) * m v * M v) := by
  simp only [hj, hd, ha, hy]
  have hs : ∑ v, (A u v : ℝ) * ((m v : ℝ) / P * ((M v : ℝ) / Q)) =
      (∑ v, (A u v : ℝ) * m v * M v) / (P * Q) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun v _ => by field_simp
  rw [hs]
  by_cases hD : 0 < D u
  · have hD' : (0 : ℝ) < D u := by exact_mod_cast hD
    rw [ite_eq_left hD', ite_eq_left hD]
    field_simp
  · have hD' : ¬ (0 : ℝ) < D u := by exact_mod_cast hD
    rw [ite_eq_right hD', ite_eq_right hD]
    field_simp
    push_cast
    ring

section Iterates

variable {n W : ℕ} {side : Fin n → Bool} {G : CapacityGraph (Fin n) W} {H₀ : Fin n → Fin n → ℕ}

theorem layerW_int (u v : Fin n) : ∃ A : ℤ, layerW side G H₀ u v = A := by
  unfold layerW
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨0, by simp⟩

theorem degOf_layerW_int (u : Fin n) : ∃ D : ℤ, degOf (layerW side G H₀) u = D := by
  choose A hA using layerW_int (side := side) (G := G) (H₀ := H₀)
  exact ⟨∑ v, A u v, by rw [degOf]; push_cast; exact Finset.sum_congr rfl fun v _ => hA u v⟩

/-- **The iterates `B^s ω` of an integer vector have denominator `2^{2sσ}`.** -/
theorem dyadic_iter (σ : ℕ) (ω : Fin n → ℝ) (hω : ∀ v, ∃ M : ℤ, ω v = M) :
    ∀ s v, ∃ M : ℤ, (bMul (layerB σ (layerW side G H₀)))^[s] ω v * 2 ^ (2 * s * σ) = M := by
  choose A hA using layerW_int (side := side) (G := G) (H₀ := H₀)
  choose D hD using degOf_layerW_int (side := side) (G := G) (H₀ := H₀)
  intro s
  induction s with
  | zero => intro v; obtain ⟨M, hM⟩ := hω v; exact ⟨M, by simp [hM]⟩
  | succ s ih =>
      choose M hM using ih
      intro u
      have hP : (2 : ℝ) ^ σ ≠ 0 := by positivity
      have hQ : (2 : ℝ) ^ (2 * s * σ) ≠ 0 := by positivity
      refine ⟨(if 0 < D u then M u else 0) * (2 ^ σ * 2 ^ σ) - jzNum σ (degOf (layerW side G H₀) u) *
        (D u * jzNum σ (degOf (layerW side G H₀) u) * M u -
          ∑ v, A u v * jzNum σ (degOf (layerW side G H₀) v) * M v), ?_⟩
      rw [Function.iterate_succ_apply', bMul_layerB_apply]
      have he : (2 : ℝ) ^ (2 * (s + 1) * σ) = 2 ^ (2 * s * σ) * 2 ^ σ * 2 ^ σ := by
        rw [← pow_add, ← pow_add]; ring_nf
      rw [he, dyadic_combo (2 ^ σ) (2 ^ (2 * s * σ)) hP hQ (fun v => jz σ (degOf (layerW side G H₀) v))
        (degOf (layerW side G H₀)) _ (layerW side G H₀) (fun v => jzNum σ (degOf (layerW side G H₀) v))
        D M A (fun v => jz_eq_jzNum σ _) hD hA (fun v => by rw [← hM v]; field_simp) u]
      push_cast
      ring

/-- The operator `T = B` on Euclidean space. -/
theorem layerB_symm (σ : ℕ) :
    (Matrix.toEuclideanLin (layerB σ (layerW side G H₀))).IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr (layerB_isHermitian σ _ layerW_symm)

/-- **`B` does not increase norms**, for a spread residual. -/
theorem norm_layerB_le {k : ℕ} (hS : Spread side k G H₀) (σ : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin (layerB σ (layerW side G H₀)) x‖ ≤ ‖x‖ := by
  have hT := layerB_symm (side := side) (G := G) (H₀ := H₀) σ
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hev := abs_eigenvalue_layerB_le σ (layerW side G H₀) layerW_symm (layerW_nonneg hS) hT hd
  have h2 : ‖Matrix.toEuclideanLin (layerB σ (layerW side G H₀)) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_sum hT hd, norm_sq_eq_sum hT hd]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [ecoord_T, mul_pow]
    have : hT.eigenvalues hd a ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hev a)
    nlinarith [sq_nonneg (ecoord hT hd x a)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

theorem norm_iter_le {k : ℕ} (hS : Spread side k G H₀) (σ : ℕ) (ω : Fin n → ℝ) :
    ∀ s, ‖WithLp.toLp 2 ((bMul (layerB σ (layerW side G H₀)))^[s] ω)‖ ≤ ‖WithLp.toLp 2 ω‖
  | 0 => le_rfl
  | s + 1 => by
      rw [Function.iterate_succ_apply', toLp_bMul]
      exact (norm_layerB_le hS σ _).trans (norm_iter_le hS σ ω s)

theorem abs_le_norm_toLp (x : Fin n → ℝ) (v : Fin n) : |x v| ≤ ‖WithLp.toLp 2 x‖ := by
  rw [EuclideanSpace.norm_eq]
  refine Real.abs_le_sqrt ?_
  have := Finset.single_le_sum (f := fun u => ‖(WithLp.toLp 2 x).ofLp u‖ ^ 2)
    (fun u _ => sq_nonneg _) (Finset.mem_univ v)
  simpa [Real.norm_eq_abs, sq_abs] using this

/-- An integer vector with entries in `[0, 2^κ)` has norm at most `n 2^κ`. -/
theorem norm_toLp_le_of_entries (κ : ℕ) (ω : Fin n → ℝ) (hω : ∀ v, 0 ≤ ω v ∧ ω v ≤ 2 ^ κ) :
    ‖WithLp.toLp 2 ω‖ ≤ n * 2 ^ κ := by
  rw [EuclideanSpace.norm_eq]
  have h0 : (0 : ℝ) ≤ n * 2 ^ κ := by positivity
  rw [Real.sqrt_le_left h0]
  calc ∑ u, ‖(WithLp.toLp 2 ω).ofLp u‖ ^ 2 ≤ ∑ _u : Fin n, ((2 : ℝ) ^ κ) ^ 2 :=
        Finset.sum_le_sum fun u _ => by
          simp only [Real.norm_eq_abs, sq_abs]
          exact pow_le_pow_left₀ (hω u).1 (hω u).2 2
    _ = n * ((2 : ℝ) ^ κ) ^ 2 := by simp
    _ ≤ (n * 2 ^ κ) ^ 2 := by
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn; simp
        · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith [sq_nonneg ((2 : ℝ) ^ κ)]

/-! ## Exact power iteration -/

variable {k : ℕ}

/-- **The numerators of step `s` are exact.** -/
theorem numer_exact (σ s : ℕ) (ω : Fin n → ℝ) (hω : ∀ v, ∃ M : ℤ, ω v = M) (v : Fin n) :
    ((numer ((2 * s + 1) * σ) (jz σ (degOf (layerW side G H₀) v) *
        (bMul (layerB σ (layerW side G H₀)))^[s] ω v) : ℤ) : ℝ) =
      jz σ (degOf (layerW side G H₀) v) * (bMul (layerB σ (layerW side G H₀)))^[s] ω v *
        2 ^ ((2 * s + 1) * σ) := by
  obtain ⟨M, hM⟩ := dyadic_iter (side := side) (G := G) (H₀ := H₀) σ ω hω s v
  have hr : jz σ (degOf (layerW side G H₀) v) * (bMul (layerB σ (layerW side G H₀)))^[s] ω v *
      2 ^ ((2 * s + 1) * σ) = ((jzNum σ (degOf (layerW side G H₀) v) * M : ℤ) : ℝ) := by
    rw [jz_eq_jzNum, Int.cast_mul, ← hM]
    have he : (2 : ℝ) ^ ((2 * s + 1) * σ) = 2 ^ (2 * s * σ) * 2 ^ σ := by
      rw [← pow_add]; ring_nf
    rw [he]
    field_simp
  unfold numer
  rw [hr, Int.floor_intCast]

/-- **The numerators of step `s` are below `2^{spBits}`.** -/
theorem numer_bound (hS : Spread side k G H₀) (κ s : ℕ) (ω : Fin n → ℝ)
    (hω : ∀ v, ∃ M : ℤ, ω v = M) (hωn : ‖WithLp.toLp 2 ω‖ ≤ n * 2 ^ κ) (v : Fin n) :
    numer ((2 * s + 1) * spSigma n W) (jz (spSigma n W) (degOf (layerW side G H₀) v) *
        (bMul (layerB (spSigma n W) (layerW side G H₀)))^[s] ω v) < 2 ^ spBits n W κ s ∧
      -(2 ^ spBits n W κ s) < numer ((2 * s + 1) * spSigma n W)
        (jz (spSigma n W) (degOf (layerW side G H₀) v) *
          (bMul (layerB (spSigma n W) (layerW side G H₀)))^[s] ω v) := by
  set y := (bMul (layerB (spSigma n W) (layerW side G H₀)))^[s] ω
  set N := numer ((2 * s + 1) * spSigma n W) (jz (spSigma n W) (degOf (layerW side G H₀) v) * y v)
  have hN : (N : ℝ) = jz (spSigma n W) (degOf (layerW side G H₀) v) * y v * 2 ^ ((2 * s + 1) * spSigma n W) :=
    numer_exact (spSigma n W) s ω hω v
  have hj0 := jz_nonneg (spSigma n W) (degOf (layerW side G H₀) v)
  have hj1 := jz_le_one (σ := spSigma n W) (degOf_layerW_int (side := side) (G := G) (H₀ := H₀) v)
  have hy : |y v| ≤ n * 2 ^ κ := (abs_le_norm_toLp y v).trans ((norm_iter_le hS (spSigma n W) ω s).trans hωn)
  have hn : (n : ℝ) ≤ 2 ^ Nat.clog 2 n := by exact_mod_cast Nat.le_pow_clog (by norm_num) n
  have habs : |(N : ℝ)| ≤ 2 ^ (spBits n W κ s - 1) := by
    rw [hN, abs_mul, abs_mul, abs_of_nonneg hj0, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ _)]
    have hb : spBits n W κ s - 1 = Nat.clog 2 n + κ + (2 * s + 1) * spSigma n W := by
      unfold spBits; omega
    rw [hb, pow_add, pow_add]
    have h1 : jz (spSigma n W) (degOf (layerW side G H₀) v) * |y v| ≤ n * 2 ^ κ :=
      (mul_le_of_le_one_left (abs_nonneg _) hj1).trans hy
    have h2 : (n : ℝ) * 2 ^ κ ≤ 2 ^ Nat.clog 2 n * 2 ^ κ :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    exact mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
  have hlt : (2 : ℝ) ^ (spBits n W κ s - 1) < 2 ^ spBits n W κ s :=
    pow_lt_pow_right₀ (by norm_num) (by unfold spBits; omega)
  have h1 : (N : ℝ) < 2 ^ spBits n W κ s := lt_of_le_of_lt (le_abs_self _) (habs.trans_lt hlt)
  have h2 : -(2 : ℝ) ^ spBits n W κ s < N := by
    have := neg_abs_le (N : ℝ); linarith
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- **Honest power steps are exact**: from `B^s ω`, `m` steps give `B^{s+m} ω`. -/
theorem eval_powerSteps_honest (hS : Spread side k G H₀) (κ : ℕ) (ω : Fin n → ℝ)
    (hω : ∀ v, ∃ M : ℤ, ω v = M) (hωn : ‖WithLp.toLp 2 ω‖ ≤ n * 2 ^ κ) :
    ∀ m s, (powerSteps n W k κ side H₀ (degOf (layerW side G H₀)) s m
        ((bMul (layerB (spSigma n W) (layerW side G H₀)))^[s] ω)).eval (productRead G) =
      (bMul (layerB (spSigma n W) (layerW side G H₀)))^[s + m] ω
  | 0, s => by simp [powerSteps]
  | m + 1, s => by
      rw [powerSteps, Prog.eval_bind, eval_applyB_honest _ _ _ _ (numer_exact _ s ω hω)
        (numer_bound hS κ s ω hω hωn), ← Function.iterate_succ_apply' (bMul _) s ω,
        eval_powerSteps_honest hS κ ω hω hωn m (s + 1)]
      congr 1
      omega

/-- **One honest test column is `(B^t ω, B^{t+1} ω)`.** -/
theorem eval_colProg_honest (hS : Spread side k G H₀) (κ : ℕ) (ω : Fin n → ℝ)
    (hω : ∀ v, ∃ M : ℤ, ω v = M) (hωn : ‖WithLp.toLp 2 ω‖ ≤ n * 2 ^ κ) :
    (colProg n W k κ side H₀ (degOf (layerW side G H₀)) ω).eval (productRead G) =
      ((bMul (layerB (spSigma n W) (layerW side G H₀)))^[spIters n W k κ] ω,
        (bMul (layerB (spSigma n W) (layerW side G H₀)))^[spIters n W k κ + 1] ω) := by
  have h := eval_powerSteps_honest hS κ ω hω hωn (spIters n W k κ) 0
  simp only [Function.iterate_zero, id, zero_add] at h
  rw [colProg, Prog.eval_bind, h, Prog.eval_map,
    eval_applyB_honest _ _ _ _ (numer_exact _ _ ω hω) (numer_bound hS κ _ ω hω hωn),
    Function.iterate_succ_apply']

theorem gridCol_int {ℓ κ : ℕ} (Ω : Fin ℓ → Fin n → Fin (2 ^ κ)) (c : Fin ℓ) (v : Fin n) :
    ∃ M : ℤ, gridCol Ω c v = M := ⟨(Ω c v : ℕ), by simp [gridCol]⟩

theorem norm_gridCol_le {ℓ κ : ℕ} (Ω : Fin ℓ → Fin n → Fin (2 ^ κ)) (c : Fin ℓ) :
    ‖WithLp.toLp 2 (gridCol Ω c)‖ ≤ n * 2 ^ κ :=
  norm_toLp_le_of_entries κ _ fun v => ⟨by simp [gridCol], by
    simp only [gridCol]
    exact_mod_cast (Ω c v).isLt.le⟩

/-- **The honest output of the spectral program.** -/
theorem eval_specProg_honest (hS : Spread side k G H₀) (κ : ℕ)
    (Ω : Fin (spCols n k) → Fin n → Fin (2 ^ κ)) :
    (specProg n W k κ side H₀ Ω).eval (productRead G) =
      spEstimate (ℓ := spCols n k) (spSigma n W) (degOf (layerW side G H₀))
        (fun c => (bMul (layerB (spSigma n W) (layerW side G H₀)))^[spIters n W k κ] (gridCol Ω c))
        (fun c => (bMul (layerB (spSigma n W) (layerW side G H₀)))^[spIters n W k κ + 1]
          (gridCol Ω c)) := by
  have hdeg : degEst side H₀ (productRead G (cols side)) (productRead G (rowsOf side)) =
      degOf (layerW side G H₀) := funext degEst_honest
  have hget : ∀ c : Fin (spCols n k),
      ((List.finRange (spCols n k)).map fun c => (colProg n W k κ side H₀
        (degOf (layerW side G H₀)) (gridCol Ω c)).eval (productRead G)).getD c.val (0, 0) =
      (colProg n W k κ side H₀ (degOf (layerW side G H₀)) (gridCol Ω c)).eval (productRead G) := by
    intro c
    have hc : c.val < ((List.finRange (spCols n k)).map fun c => (colProg n W k κ side H₀
        (degOf (layerW side G H₀)) (gridCol Ω c)).eval (productRead G)).length := by
      rw [List.length_map, List.length_finRange]; exact c.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some, List.getElem_map,
      List.getElem_finRange]
    rfl
  simp only [specProg, Prog.eval_bind, Prog.eval_ask, Prog.eval_map, eval_progMapList, hdeg, hget]
  congr 1
  · funext c
    rw [eval_colProg_honest hS κ _ (gridCol_int Ω c) (norm_gridCol_le Ω c)]
  · funext c
    rw [eval_colProg_honest hS κ _ (gridCol_int Ω c) (norm_gridCol_le Ω c)]

end Iterates

end

end CutQueryComplexity.Quantum.WeightedGlobalMinCut
