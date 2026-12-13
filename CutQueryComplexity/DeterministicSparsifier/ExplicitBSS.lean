import CutQueryComplexity.DeterministicSparsifier.Spectral
import CutQueryComplexity.DeterministicSparsifier.SpectralFacts
import Discretization.BSS

/-! # Batson–Spielman–Srivastava for explicit graphs (det-sparsifier.tex, Proposition 4)

`explicit_bss`: for every integer `d > 1` and every explicit nonnegatively weighted graph `J` on
`m` vertices there is a reweighted subgraph `J'` with at most `d (m − 1)` positive edges and
`J ⪯ J' ⪯ ((√d + 1)/(√d − 1))² J`. It is derived from the vendored finite-vector theorem
`Discretization.bss_of_sum_eq_one` (Lean-Discretization, Mario Ullrich; see
`Discretization/README.md`). The selection depends only on `J`, so a program may apply it to an
explicitly learned graph at no query cost.

Proof (following docs/DETERMINISTIC_SPARSIFIER_PLAN.md, §5 item 1). The weighted incidence map
`B x = (√(w(u,v)/2) (x_u − x_v))_{(u,v)}`, indexed by **ordered** pairs, has `‖B x‖² = E_J(x)`
(`BSS.norm_sq_incidence`). Its image has dimension `r ≤ m − 1`, since the constants lie in the
kernel (`BSS.rk_le`). In an orthonormal basis `b_1, …, b_r` of the image, the coordinate vectors
`v_k = ((b_i)_k)_i` of the ordered pairs `k` satisfy `Σ_k v_k v_kᵀ = I` (`BSS.sum_edgeVec`).
`Discretization.bss_of_sum_eq_one` with `n = d r` terms gives weights `s ≥ 0`, at most `d r`
nonzero, with `(1 − ρ)² I ⪯ Σ_k s_k v_k v_kᵀ ⪯ (1 + ρ)² I`, `ρ = √((r − 1)/(d r)) ≤ 1/√d`.
Writing `B x = Σ_i c_i b_i` turns both bounds into
`(1 − ρ)² E_J(x) ≤ Σ_k s_k (B x)_k² ≤ (1 + ρ)² E_J(x)` (`BSS.le_sum_sq_of_le`,
`BSS.sum_sq_le_of_le`), and `Σ_k s_k (B x)_k²` is the form of the reweighted subgraph
`J₀(u,v) = ((s(u,v) + s(v,u))/2) w(u,v)` (`BSS.quad_reweight`), which has at most
`#{k : s_k ≠ 0} ≤ d r` positive edges. Rescaling by `(1 − 1/√d)^{-2}` gives `J'`. When `r = 0`
the graph has no positive edge and `J' = 0`.

`BSS.explicit_bss_36` is the case `d = 36`: at most `36 (m − 1)` edges and factor
`(7/5)² = 49/25 < 2`. `BSS.compress` is the corresponding offline selection (a function of the
explicit graph only, chosen by `Classical.choose`), with its three guarantees
`BSS.compress_support`, `BSS.compress_edgeCount`, `BSS.compress_spectral`.
-/

set_option autoImplicit false

namespace CutQueryComplexity.DeterministicSparsifier

namespace BSS

open Matrix Finset Module
open scoped ComplexOrder MatrixOrder

noncomputable section

/-! ### Real vectors inside complex matrices -/

/-- A real vector viewed as a complex vector. -/
def cplx {ι : Type*} (c : ι → ℝ) : ι → ℂ := fun i => (c i : ℂ)

@[simp] theorem cplx_apply {ι : Type*} (c : ι → ℝ) (i : ι) : cplx c i = (c i : ℂ) := rfl

theorem star_cplx {ι : Type*} (c : ι → ℝ) : star (cplx c) = cplx c := by
  ext i; simp [cplx]

theorem dotProduct_cplx {ι : Type*} [Fintype ι] (c d : ι → ℝ) :
    cplx c ⬝ᵥ cplx d = ((c ⬝ᵥ d : ℝ) : ℂ) := by
  simp [dotProduct]

/-- The quadratic form of `Σ_k s_k u_k u_k*` at a real vector `c`, for real vectors `u_k`. -/
theorem quadForm_sum_vecMulVec {ι Ω : Type*} [Fintype ι] [Fintype Ω] (u : Ω → ι → ℝ)
    (s : Ω → ℝ) (c : ι → ℝ) :
    star (cplx c) ⬝ᵥ ((∑ k, s k • vecMulVec (cplx (u k)) (star (cplx (u k)))) *ᵥ cplx c) =
      ((∑ k, s k * (∑ i, c i * u k i) ^ 2 : ℝ) : ℂ) := by
  simp only [star_cplx, sum_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_sum,
    dotProduct_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  push_cast
  refine sum_congr rfl fun k _ => ?_
  rw [dotProduct_cplx, dotProduct_cplx, dotProduct_comm (u k) c, Complex.real_smul]
  simp only [dotProduct]
  push_cast
  ring

/-- The quadratic form of `a • 1` at a real vector `c`. -/
theorem quadForm_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ℝ) (c : ι → ℝ) :
    star (cplx c) ⬝ᵥ ((a • (1 : Matrix ι ι ℂ)) *ᵥ cplx c) = ((a * ∑ i, c i ^ 2 : ℝ) : ℂ) := by
  rw [star_cplx, smul_mulVec, one_mulVec, dotProduct_smul, dotProduct_cplx, Complex.real_smul]
  push_cast
  simp [dotProduct, sq]

/-- An upper Loewner bound `Σ_k s_k u_k u_k* ⪯ a I` gives the scalar bound at every real `c`. -/
theorem sum_sq_le_of_le {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] (u : Ω → ι → ℝ)
    (s : Ω → ℝ) (a : ℝ)
    (h : ∑ k, s k • vecMulVec (cplx (u k)) (star (cplx (u k))) ≤ a • (1 : Matrix ι ι ℂ))
    (c : ι → ℝ) : ∑ k, s k * (∑ i, c i * u k i) ^ 2 ≤ a * ∑ i, c i ^ 2 := by
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec] at h
  have h2 := h.2 (cplx c)
  rw [sub_mulVec, dotProduct_sub, quadForm_smul_one, quadForm_sum_vecMulVec,
    ← Complex.ofReal_sub, Complex.zero_le_real] at h2
  linarith

/-- A lower Loewner bound `a I ⪯ Σ_k s_k u_k u_k*` gives the scalar bound at every real `c`. -/
theorem le_sum_sq_of_le {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] (u : Ω → ι → ℝ)
    (s : Ω → ℝ) (a : ℝ)
    (h : a • (1 : Matrix ι ι ℂ) ≤ ∑ k, s k • vecMulVec (cplx (u k)) (star (cplx (u k))))
    (c : ι → ℝ) : a * ∑ i, c i ^ 2 ≤ ∑ k, s k * (∑ i, c i * u k i) ^ 2 := by
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec] at h
  have h2 := h.2 (cplx c)
  rw [sub_mulVec, dotProduct_sub, quadForm_smul_one, quadForm_sum_vecMulVec,
    ← Complex.ofReal_sub, Complex.zero_le_real] at h2
  linarith

/-! ### The weighted incidence map -/

variable {V : Type} [Fintype V]

/-- The coordinates `√(w(u,v)/2) (x_u − x_v)` of the weighted incidence vector, one for each
ordered pair `(u, v)`. -/
def incidenceFun (J : WeightedGraph V) (x : V → ℝ) : V × V → ℝ :=
  fun p => Real.sqrt (J.w p.1 p.2 / 2) * (x p.1 - x p.2)

/-- The weighted incidence map `B : ℝ^V → ℓ²(V × V)`. -/
def incidence (J : WeightedGraph V) : (V → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (V × V) where
  toFun x := WithLp.toLp 2 (incidenceFun J x)
  map_add' x y := by
    ext p
    simp only [incidenceFun, Pi.add_apply, PiLp.add_apply]
    ring
  map_smul' c x := by
    ext p
    simp only [incidenceFun, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, PiLp.smul_apply]
    ring

omit [Fintype V] in
theorem incidence_apply (J : WeightedGraph V) (x : V → ℝ) (p : V × V) :
    (incidence J x) p = Real.sqrt (J.w p.1 p.2 / 2) * (x p.1 - x p.2) := rfl

/-- `‖B x‖² = E_J(x)`. -/
theorem norm_sq_incidence (J : WeightedGraph V) (x : V → ℝ) :
    ‖incidence J x‖ ^ 2 = quad J x := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  have h : ∀ p : V × V,
      ((incidence J x).ofLp p) ^ 2 = J.w p.1 p.2 / 2 * (x p.1 - x p.2) ^ 2 := by
    intro p
    change (Real.sqrt (J.w p.1 p.2 / 2) * (x p.1 - x p.2)) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt (div_nonneg (J.nonneg _ _) (by norm_num))]
  simp only [h]
  rw [Fintype.sum_prod_type' (fun u v => J.w u v / 2 * (x u - x v) ^ 2), quad,
    div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun v _ => ?_
  ring

/-- The image of the incidence map. -/
abbrev img (J : WeightedGraph V) : Submodule ℝ (EuclideanSpace ℝ (V × V)) :=
  LinearMap.range (incidence J)

/-- Its dimension `r`, the rank of `L_J`. -/
abbrev rk (J : WeightedGraph V) : ℕ := finrank ℝ (img J)

/-- The constants lie in the kernel of the incidence map, so `r ≤ m − 1`. -/
theorem rk_le (J : WeightedGraph V) : rk J ≤ Fintype.card V - 1 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (incidence J)
  rw [Module.finrank_fintype_fun_eq_card] at h1
  rcases isEmpty_or_nonempty V with hV | hV
  · have : Fintype.card V = 0 := Fintype.card_eq_zero
    simp only [rk, img]
    omega
  · have hker : 0 < finrank ℝ (LinearMap.ker (incidence J)) := by
      rw [Module.finrank_pos_iff_exists_ne_zero]
      refine ⟨⟨fun _ => 1, ?_⟩, ?_⟩
      · rw [LinearMap.mem_ker]
        ext p
        simp [incidence, incidenceFun]
      · intro h
        obtain ⟨v⟩ := hV
        have := congrFun (congrArg Subtype.val h) v
        simp at this
    simp only [rk, img]
    omega

/-- When the image is zero, the form vanishes. -/
theorem quad_eq_zero_of_rk_eq_zero (J : WeightedGraph V) (hr : rk J = 0) (x : V → ℝ) :
    quad J x = 0 := by
  rw [← norm_sq_incidence]
  have hmem : incidence J x ∈ img J := LinearMap.mem_range_self _ x
  rw [rk, Submodule.finrank_eq_zero] at hr
  rw [hr, Submodule.mem_bot] at hmem
  rw [hmem, norm_zero]
  norm_num

/-- An orthonormal basis `b_1, …, b_r` of the image. -/
def onb (J : WeightedGraph V) : OrthonormalBasis (Fin (rk J)) ℝ (img J) :=
  stdOrthonormalBasis ℝ (img J)

/-- The coordinate vector `v_k = ((b_i)_k)_i` of the ordered pair `k`. -/
def edgeVec (J : WeightedGraph V) (k : V × V) : Fin (rk J) → ℝ :=
  fun i => ((onb J i : img J) : EuclideanSpace ℝ (V × V)) k

/-- **Identity decomposition.** `Σ_k v_k v_k* = I`, by orthonormality of the basis. -/
theorem sum_edgeVec (J : WeightedGraph V) :
    ∑ k, vecMulVec (cplx (edgeVec J k)) (star (cplx (edgeVec J k))) = 1 := by
  ext i j
  simp only [Matrix.sum_apply, vecMulVec_apply, star_cplx, cplx_apply, edgeVec, Matrix.one_apply]
  have h := (onb J).inner_eq_ite j i
  rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct] at h
  simp only [dotProduct, star_trivial] at h
  rw [← Complex.ofReal_inj] at h
  push_cast at h
  rw [h]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- The coordinates of `B x` in the basis recover `B x`. -/
theorem sum_coord_edgeVec (J : WeightedGraph V) (x : V → ℝ) (k : V × V) :
    ∑ i, ((onb J).repr ⟨incidence J x, LinearMap.mem_range_self _ x⟩) i * edgeVec J k i =
      incidence J x k := by
  have h := congrArg (fun z : img J => (z : EuclideanSpace ℝ (V × V)) k)
    ((onb J).sum_repr ⟨incidence J x, LinearMap.mem_range_self _ x⟩)
  simp only at h
  rw [← h, Submodule.coe_sum, WithLp.ofLp_sum, Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [Submodule.coe_smul, PiLp.smul_apply, smul_eq_mul]
  rfl

/-- The coordinates of `B x` have squared norm `E_J(x)`. -/
theorem sum_coord_sq (J : WeightedGraph V) (x : V → ℝ) :
    ∑ i, ((onb J).repr ⟨incidence J x, LinearMap.mem_range_self _ x⟩) i ^ 2 = quad J x := by
  have h : ‖incidence J x‖ = ‖(⟨incidence J x, LinearMap.mem_range_self _ x⟩ : img J)‖ := rfl
  rw [← norm_sq_incidence, h, ← (onb J).repr.norm_map, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]

/-! ### The reweighted subgraph -/

/-- The symmetrized reweighting `J₀(u, v) = ((s(u,v) + s(v,u))/2) w(u, v)` of `J` by weights `s`
on ordered pairs. -/
def reweight (J : WeightedGraph V) (s : V × V → ℝ) (hs : ∀ k, 0 ≤ s k) : WeightedGraph V where
  w u v := (s (u, v) + s (v, u)) / 2 * J.w u v
  symm u v := by rw [add_comm (s (u, v)), J.symm]
  nonneg u v := mul_nonneg (div_nonneg (add_nonneg (hs _) (hs _)) (by norm_num)) (J.nonneg u v)
  diag v := by rw [J.diag, mul_zero]

/-- `E_{J₀}(x) = Σ_k s_k (B x)_k²`. -/
theorem quad_reweight (J : WeightedGraph V) (s : V × V → ℝ) (hs : ∀ k, 0 ≤ s k)
    (x : V → ℝ) : quad (reweight J s hs) x = ∑ k, s k * (incidence J x k) ^ 2 := by
  have hk : ∀ k : V × V, s k * (incidence J x k) ^ 2 =
      s k * (J.w k.1 k.2 / 2 * (x k.1 - x k.2) ^ 2) := by
    intro k
    rw [incidence_apply, mul_pow, Real.sq_sqrt (div_nonneg (J.nonneg _ _) (by norm_num))]
  simp only [hk]
  rw [Fintype.sum_prod_type' (fun u v => s (u, v) * (J.w u v / 2 * (x u - x v) ^ 2))]
  have hswap : (∑ u, ∑ v, s (v, u) * J.w u v * (x u - x v) ^ 2) =
      ∑ u, ∑ v, s (u, v) * J.w u v * (x u - x v) ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [J.symm v u]
    ring
  unfold quad reweight
  simp only
  have hsplit : (∑ u, ∑ v, (s (u, v) + s (v, u)) / 2 * J.w u v * (x u - x v) ^ 2) =
      ((∑ u, ∑ v, s (u, v) * J.w u v * (x u - x v) ^ 2) +
        ∑ u, ∑ v, s (v, u) * J.w u v * (x u - x v) ^ 2) / 2 := by
    rw [← sum_add_distrib, div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_add_distrib, sum_mul]
    refine sum_congr rfl fun v _ => ?_
    ring
  have hR : (∑ u, ∑ v, s (u, v) * (J.w u v / 2 * (x u - x v) ^ 2)) =
      (∑ u, ∑ v, s (u, v) * J.w u v * (x u - x v) ^ 2) / 2 := by
    rw [div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun v _ => ?_
    ring
  rw [hsplit, hswap, hR]
  ring

omit [Fintype V] in
/-- The reweighting is supported on the edges of `J`. -/
theorem reweight_support (J : WeightedGraph V) (s : V × V → ℝ) (hs : ∀ k, 0 ≤ s k) :
    (reweight J s hs).support ≤ J.support := by
  intro u v h
  exact right_ne_zero_of_mul h

/-- The reweighted subgraph has at most as many positive edges as `s` has nonzero entries. -/
theorem reweight_edgeCount [DecidableEq V] (J : WeightedGraph V) (s : V × V → ℝ)
    (hs : ∀ k, 0 ≤ s k) :
    (reweight J s hs).edgeCount ≤ (univ.filter fun k => s k ≠ 0).card := by
  apply edgeCount_le_card_of_cover
  intro u v h
  have h1 : s (u, v) + s (v, u) ≠ 0 := by
    intro h0
    apply h
    change (s (u, v) + s (v, u)) / 2 * J.w u v = 0
    rw [h0, zero_div, zero_mul]
  simp only [mem_filter, mem_univ, true_and]
  by_contra hc
  push Not at hc
  exact h1 (by rw [hc.1, hc.2, add_zero])

/-! ### The sparse reweighting -/

/-- `ρ = √((r − 1)/(d r)) ≤ 1/√d`. -/
theorem sqrt_ratio_le (d r : ℕ) (hd : 1 < d) (hr : 0 < r) :
    Real.sqrt (((r : ℝ) - 1) / ((d * r : ℕ) : ℝ)) ≤ 1 / Real.sqrt d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  rw [one_div, ← Real.sqrt_inv]
  apply Real.sqrt_le_sqrt
  push_cast
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hd0]
  nlinarith

/-- **The sparse reweighting.** Weights `s ≥ 0` from `Discretization.bss_of_sum_eq_one` give a
reweighted subgraph `J₀` of `J` with at most `d (m − 1)` positive edges and
`(1 − 1/√d)² E_J ≤ E_{J₀} ≤ (1 + 1/√d)² E_J`. -/
theorem exists_reweight [DecidableEq V] (d : ℕ) (hd : 1 < d) (J : WeightedGraph V) :
    ∃ J₀ : WeightedGraph V, J₀.support ≤ J.support ∧
      J₀.edgeCount ≤ d * (Fintype.card V - 1) ∧
      ∀ x, (1 - 1 / Real.sqrt d) ^ 2 * quad J x ≤ quad J₀ x ∧
        quad J₀ x ≤ (1 + 1 / Real.sqrt d) ^ 2 * quad J x := by
  rcases Nat.eq_zero_or_pos (rk J) with hr | hr
  · -- no positive edge: return the zero graph
    refine ⟨0, ?_, by simp, fun x => ?_⟩
    · intro u v h
      exact absurd rfl h
    · simp [quad_eq_zero_of_rk_eq_zero J hr x]
  · have : Nonempty (Fin (rk J)) := ⟨⟨0, hr⟩⟩
    obtain ⟨s, hs0, hcard, hlow, hup⟩ := Discretization.bss_of_sum_eq_one (sum_edgeVec J)
      (n := d * rk J) (by simpa using Nat.le_mul_of_pos_left (rk J) (by omega : 0 < d))
    rw [Fintype.card_fin] at hlow hup
    set ρ := Real.sqrt (((rk J : ℝ) - 1) / ((d * rk J : ℕ) : ℝ)) with hρ
    have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
    have hρle : ρ ≤ 1 / Real.sqrt d := sqrt_ratio_le d (rk J) hd hr
    have hsd : 1 / Real.sqrt d ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d)))]
      exact Real.one_le_sqrt.mpr (by exact_mod_cast hd.le)
    refine ⟨reweight J s hs0, reweight_support J s hs0,
      (reweight_edgeCount J s hs0).trans (hcard.trans (Nat.mul_le_mul_left d (rk_le J))),
      fun x => ?_⟩
    have hlow' := le_sum_sq_of_le (edgeVec J) s _ hlow
      ((onb J).repr ⟨incidence J x, LinearMap.mem_range_self _ x⟩)
    have hup' := sum_sq_le_of_le (edgeVec J) s _ hup
      ((onb J).repr ⟨incidence J x, LinearMap.mem_range_self _ x⟩)
    simp only [sum_coord_edgeVec, sum_coord_sq] at hlow' hup'
    rw [quad_reweight]
    have hq := quad_nonneg J x
    have h1 : (1 - 1 / Real.sqrt d) ^ 2 ≤ (1 - ρ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : (1 + ρ) ^ 2 ≤ (1 + 1 / Real.sqrt d) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    exact ⟨(mul_le_mul_of_nonneg_right h1 hq).trans hlow',
      hup'.trans (mul_le_mul_of_nonneg_right h2 hq)⟩

end

end BSS

/-- **Proposition 4** of det-sparsifier.tex (`prop:bss`, after Batson, Spielman and Srivastava,
Theorem 1.1). -/
theorem explicit_bss {V : Type} [Fintype V] [DecidableEq V] (d : ℕ) (hd : 1 < d)
    (J : WeightedGraph V) :
    ∃ J' : WeightedGraph V, J'.support ≤ J.support ∧
      J'.edgeCount ≤ d * (Fintype.card V - 1) ∧
      SpectralApprox J J' (((Real.sqrt d + 1) / (Real.sqrt d - 1)) ^ 2) := by
  obtain ⟨J₀, hsupp, hcount, hb⟩ := BSS.exists_reweight d hd J
  have hsd : 1 < Real.sqrt d := Real.lt_sqrt (by norm_num) |>.mpr (by exact_mod_cast hd)
  have hsd0 : 0 < Real.sqrt d := by linarith
  have hκ : 0 < (1 - 1 / Real.sqrt d) ^ 2 := by
    have : 1 / Real.sqrt d < 1 := by rw [div_lt_one hsd0]; exact hsd
    have : 0 < 1 - 1 / Real.sqrt d := by linarith
    positivity
  have hsc : (J₀.scale ((1 - 1 / Real.sqrt d) ^ 2)⁻¹ (inv_nonneg.mpr hκ.le)).support ≤
      J₀.support := by
    intro u v h
    exact right_ne_zero_of_mul h
  refine ⟨J₀.scale ((1 - 1 / Real.sqrt d) ^ 2)⁻¹ (inv_nonneg.mpr hκ.le), hsc.trans hsupp,
    (edgeCount_le_of_support_le hsc).trans hcount, ?_⟩
  have h := spectralApprox_scale_of_bounds hκ (fun x => (hb x).1) (fun x => (hb x).2)
  have hfac : (1 + 1 / Real.sqrt d) ^ 2 / (1 - 1 / Real.sqrt d) ^ 2 =
      ((Real.sqrt d + 1) / (Real.sqrt d - 1)) ^ 2 := by
    have hne : Real.sqrt d - 1 ≠ 0 := by linarith
    rw [← div_pow]
    congr 1
    field_simp
  rwa [hfac] at h

namespace BSS

/-- Proposition 4 at `d = 36` (det-sparsifier.tex, the last sentence of `prop:bss`): at most
`36 (m − 1)` positive edges and factor `((6 + 1)/(6 − 1))² = 49/25 < 2`. -/
theorem explicit_bss_36 {V : Type} [Fintype V] [DecidableEq V] (J : WeightedGraph V) :
    ∃ J' : WeightedGraph V, J'.support ≤ J.support ∧
      J'.edgeCount ≤ 36 * (Fintype.card V - 1) ∧ SpectralApprox J J' (49 / 25) := by
  obtain ⟨J', h1, h2, h3⟩ := explicit_bss 36 (by norm_num) J
  refine ⟨J', h1, h2, ?_⟩
  have h36 : Real.sqrt ((36 : ℕ) : ℝ) = 6 := by
    rw [show ((36 : ℕ) : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h36] at h3
  convert h3 using 1
  norm_num

/-- The offline compression of Proposition 4 at `d = 36`, a function of the explicit graph only
(no oracle access); programs apply it to learned graphs at no query cost. -/
noncomputable def compress {V : Type} [Fintype V] [DecidableEq V] (J : WeightedGraph V) :
    WeightedGraph V :=
  Classical.choose (explicit_bss_36 J)

/-- The compression is a reweighted subgraph. -/
theorem compress_support {V : Type} [Fintype V] [DecidableEq V] (J : WeightedGraph V) :
    (compress J).support ≤ J.support :=
  (Classical.choose_spec (explicit_bss_36 J)).1

/-- The compression has at most `36 (m − 1)` positive edges. -/
theorem compress_edgeCount {V : Type} [Fintype V] [DecidableEq V] (J : WeightedGraph V) :
    (compress J).edgeCount ≤ 36 * (Fintype.card V - 1) :=
  (Classical.choose_spec (explicit_bss_36 J)).2.1

/-- `J ⪯ compress J ⪯ (49/25) J`. -/
theorem compress_spectral {V : Type} [Fintype V] [DecidableEq V] (J : WeightedGraph V) :
    SpectralApprox J (compress J) (49 / 25) :=
  (Classical.choose_spec (explicit_bss_36 J)).2.2

end BSS

end CutQueryComplexity.DeterministicSparsifier
