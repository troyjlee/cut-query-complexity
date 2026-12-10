import CutQueryComplexity.Quantum.WeightedGlobalMinCut.HashCount
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

/-! # The finite-grid lemma (plan, step 6)

The test matrix `Ω` has independent uniform entries in `{0, …, K − 1}` (`gridVec`: column `c` as
a vector of `ℝⁿ`). Let `u_a` (`a ∈ β`, `r = |β|`) be orthonormal and `e : β → Fin ℓ` an injection
picking `r` columns; `Z_{a,b} = ⟨u_a, ω_{e b}⟩` (`zcol`). The plan's argument:

* for each column `b₀`, a unit vector `y` orthogonal to the other `r − 1` columns of `Z` exists
  and depends only on the other columns (`yOf`, `yOf_congr`); `U y = Σ y_a u_a` is a unit vector
  of `ℝⁿ`, so some coordinate `i*` has `(U y)_{i*}² ≥ 1/n`; `⟨y, Z_{b₀}⟩ = Σ_i (U y)_i Ω_{e b₀, i}`
  is affine in the entry `(e b₀, i*)` with slope at least `1/√n`, so at most one of its `K`
  values makes `⟨y, Z_{b₀}⟩² < 1/(16 n)`: the column is bad on at most `n K^{nℓ−1}` matrices
  (`card_bad_le`);
* if no column is bad, `‖Z x‖² ≥ ‖x‖² / (16 n r)` for every `x` (`zcond_of_good`).

Hence `‖Z x‖² ≥ ‖x‖² / (16 n r)` fails with probability at most `r n / K` (`mass_not_zcond_le`).
-/

open scoped RealInnerProductSpace
open CutQueryComplexity.Probability

namespace CutQueryComplexity.Quantum.WeightedGlobalMinCut

noncomputable section


/-- A unit vector orthogonal to `r - 1` given vectors of a space of dimension `r ≥ 1`. -/
theorem exists_unit_orth {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq β]
    (F : β → EuclideanSpace ℝ ι) (hcard : Fintype.card β < Fintype.card ι) :
    ∃ y : EuclideanSpace ℝ ι, ‖y‖ = 1 ∧ ∀ b, ⟪y, F b⟫ = 0 := by
  set U := Submodule.span ℝ (Set.range F)
  have hU : Module.finrank ℝ U < Module.finrank ℝ (EuclideanSpace ℝ ι) := by
    rw [finrank_euclideanSpace]
    exact lt_of_le_of_lt (finrank_range_le_card F) hcard
  have hne : Uᗮ ≠ ⊥ := by
    intro h
    have := Submodule.finrank_add_finrank_orthogonal U
    rw [h, finrank_bot, add_zero] at this
    omega
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨(‖y‖⁻¹ : ℝ) • y, ?_, fun b => ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]
  · rw [real_inner_smul_left]
    rw [Submodule.mem_orthogonal'] at hy
    rw [hy (F b) (Submodule.subset_span ⟨b, rfl⟩), mul_zero]


/-- Grid matrices with one entry forced to zero. -/
theorem card_entry_zero {ℓ n K : ℕ} [NeZero K] (c₀ : Fin ℓ) (i₀ : Fin n) :
    (Finset.univ.filter fun Ω : Fin ℓ → Fin n → Fin K => Ω c₀ i₀ = 0).card = K ^ (n * ℓ - 1) := by
  classical
  let e : (Fin ℓ → Fin n → Fin K) ≃ (Fin ℓ × Fin n → Fin K) := (Equiv.curry _ _ _).symm
  have himg : (Finset.univ.filter fun Ω : Fin ℓ → Fin n → Fin K => Ω c₀ i₀ = 0).map e.toEmbedding =
      Fintype.piFinset fun p : Fin ℓ × Fin n => if p = (c₀, i₀) then {0} else Finset.univ := by
    ext f
    simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and,
      Fintype.mem_piFinset]
    constructor
    · intro h p
      split_ifs with hp
      · subst hp; simpa [e] using h
      · exact Finset.mem_univ _
    · intro h
      have := h (c₀, i₀)
      simpa [e] using this
  rw [← Finset.card_map, himg, Fintype.card_piFinset]
  simp only [apply_ite Finset.card, Finset.card_singleton, Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  have h1 : (Finset.univ.filter fun p : Fin ℓ × Fin n => ¬ p = (c₀, i₀)).card = n * ℓ - 1 := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin ℓ × Fin n)))
      (p := fun p => p = (c₀, i₀))
    have h2 : (Finset.univ.filter fun p : Fin ℓ × Fin n => p = (c₀, i₀)).card = 1 := by
      rw [Finset.card_eq_one]; exact ⟨(c₀, i₀), by ext p; simp⟩
    rw [h2, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
    rw [mul_comm]; omega
  rw [h1]


variable {n ℓ K : ℕ} {β : Type} [Fintype β] [DecidableEq β]

/-- The grid test vector of column `c`. -/
def gridVec (Ω : Fin ℓ → Fin n → Fin K) (c : Fin ℓ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => ((Ω c i : ℕ) : ℝ)

/-- The coordinates of column `e b` on the orthonormal family `u`. -/
def zcol (u : β → EuclideanSpace ℝ (Fin n)) (e : β → Fin ℓ) (Ω : Fin ℓ → Fin n → Fin K)
    (b : β) : EuclideanSpace ℝ β :=
  WithLp.toLp 2 fun a => ⟪u a, gridVec Ω (e b)⟫

theorem inner_euclid {ι : Type} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫ = ∑ i, x.ofLp i * y.ofLp i := by
  simp [PiLp.inner_apply, mul_comm]

theorem card_ne_lt (b₀ : β) : Fintype.card {b // b ≠ b₀} < Fintype.card β :=
  Fintype.card_subtype_lt (p := fun b => b ≠ b₀) (x := b₀) (by simp)

/-- The chosen unit normal to the other columns. -/
def ynorm (b₀ : β) (F : {b // b ≠ b₀} → EuclideanSpace ℝ β) : EuclideanSpace ℝ β :=
  Classical.choose (exists_unit_orth F (card_ne_lt b₀))

theorem ynorm_spec (b₀ : β) (F : {b // b ≠ b₀} → EuclideanSpace ℝ β) :
    ‖ynorm b₀ F‖ = 1 ∧ ∀ b, ⟪ynorm b₀ F, F b⟫ = 0 :=
  Classical.choose_spec (exists_unit_orth F (card_ne_lt b₀))

/-- The normal of column `b₀` on a grid matrix: it depends only on the other columns. -/
def yOf (u : β → EuclideanSpace ℝ (Fin n)) (e : β → Fin ℓ) (Ω : Fin ℓ → Fin n → Fin K)
    (b₀ : β) : EuclideanSpace ℝ β :=
  ynorm b₀ fun b => zcol u e Ω b.1

/-- Its image `U y` in the ambient space. -/
def uyOf (u : β → EuclideanSpace ℝ (Fin n)) (e : β → Fin ℓ) (Ω : Fin ℓ → Fin n → Fin K)
    (b₀ : β) : EuclideanSpace ℝ (Fin n) :=
  ∑ a, (yOf u e Ω b₀).ofLp a • u a

theorem norm_uyOf {u : β → EuclideanSpace ℝ (Fin n)} (hu : Orthonormal ℝ u) (e : β → Fin ℓ)
    (Ω : Fin ℓ → Fin n → Fin K) (b₀ : β) : ‖uyOf u e Ω b₀‖ = 1 := by
  have h1 : ‖uyOf u e Ω b₀‖ ^ 2 = ∑ a, (yOf u e Ω b₀).ofLp a ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, uyOf, hu.inner_sum]
    simp [sq]
  have h2 := (ynorm_spec b₀ fun b : {b // b ≠ b₀} => zcol u e Ω b.1).1
  have h3 : ‖yOf u e Ω b₀‖ ^ 2 = ∑ a, (yOf u e Ω b₀).ofLp a ^ 2 := EuclideanSpace.real_norm_sq_eq _
  have : ‖uyOf u e Ω b₀‖ ^ 2 = 1 := by rw [h1, ← h3]; unfold yOf; rw [h2]; norm_num
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this



theorem exists_big_coord (hn : 0 < n) (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1) :
    ∃ i, 1 / (n : ℝ) ≤ v.ofLp i ^ 2 := by
  by_contra h
  push Not at h
  have hs : ∑ i, v.ofLp i ^ 2 < ∑ _i : Fin n, 1 / (n : ℝ) :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i _ => h i
  rw [← EuclideanSpace.real_norm_sq_eq, hv, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hs
  have : (n : ℝ) * (1 / n) = 1 := by field_simp
  linarith

/-- The chosen coordinate of `U y` with square at least `1/n`. -/
def istar (hn : 0 < n) {u : β → EuclideanSpace ℝ (Fin n)} (hu : Orthonormal ℝ u)
    (e : β → Fin ℓ) (Ω : Fin ℓ → Fin n → Fin K) (b₀ : β) : Fin n :=
  Classical.choose (exists_big_coord hn _ (norm_uyOf hu e Ω b₀))

theorem istar_spec (hn : 0 < n) {u : β → EuclideanSpace ℝ (Fin n)} (hu : Orthonormal ℝ u)
    (e : β → Fin ℓ) (Ω : Fin ℓ → Fin n → Fin K) (b₀ : β) :
    1 / (n : ℝ) ≤ (uyOf u e Ω b₀).ofLp (istar hn hu e Ω b₀) ^ 2 :=
  Classical.choose_spec (exists_big_coord hn _ (norm_uyOf hu e Ω b₀))

/-- The pairing of the normal with its own column is a linear form in the column. -/
theorem inner_y_zcol (u : β → EuclideanSpace ℝ (Fin n)) (e : β → Fin ℓ)
    (Ω : Fin ℓ → Fin n → Fin K) (b₀ : β) :
    ⟪yOf u e Ω b₀, zcol u e Ω b₀⟫ = ∑ i, (uyOf u e Ω b₀).ofLp i * ((Ω (e b₀) i : ℕ) : ℝ) := by
  have h1 : ⟪yOf u e Ω b₀, zcol u e Ω b₀⟫ = ⟪uyOf u e Ω b₀, gridVec Ω (e b₀)⟫ := by
    rw [inner_euclid, uyOf, sum_inner]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [real_inner_smul_left]; rfl
  rw [h1, inner_euclid]; rfl

/-- The normal depends only on the columns other than `e b₀`. -/
theorem yOf_congr (u : β → EuclideanSpace ℝ (Fin n)) {e : β → Fin ℓ} (he : Function.Injective e)
    {Ω Ω' : Fin ℓ → Fin n → Fin K} (b₀ : β) (h : ∀ c, c ≠ e b₀ → Ω c = Ω' c) :
    yOf u e Ω b₀ = yOf u e Ω' b₀ := by
  unfold yOf
  congr 1
  funext b
  unfold zcol gridVec
  rw [h (e b.1) fun hc => b.2 (he hc)]

/-- **A column is bad on at most `n K^{nℓ-1}` grid matrices.** -/
theorem card_bad_le (hn : 0 < n) [NeZero K] {u : β → EuclideanSpace ℝ (Fin n)}
    (hu : Orthonormal ℝ u) {e : β → Fin ℓ} (he : Function.Injective e) (b₀ : β) :
    (Finset.univ.filter fun Ω : Fin ℓ → Fin n → Fin K =>
        ⟪yOf u e Ω b₀, zcol u e Ω b₀⟫ ^ 2 < 1 / (16 * n)).card ≤ n * K ^ (n * ℓ - 1) := by
  classical
  set Bad := Finset.univ.filter fun Ω : Fin ℓ → Fin n → Fin K =>
    ⟪yOf u e Ω b₀, zcol u e Ω b₀⟫ ^ 2 < 1 / (16 * n)
  have hsplit : Bad = Finset.univ.biUnion fun i : Fin n =>
      Bad.filter fun Ω => istar hn hu e Ω b₀ = i := by
    ext Ω; simp
  rw [hsplit]
  refine (Finset.card_biUnion_le).trans ?_
  calc ∑ i : Fin n, (Bad.filter fun Ω => istar hn hu e Ω b₀ = i).card
      ≤ ∑ _i : Fin n, K ^ (n * ℓ - 1) := Finset.sum_le_sum fun i _ => by
        rw [← card_entry_zero (K := K) (e b₀) i]
        refine Finset.card_le_card_of_injOn
          (fun Ω => Function.update Ω (e b₀) (Function.update (Ω (e b₀)) i 0)) ?_ ?_
        · intro Ω _
          simp
        · intro Ω hΩ Ω' hΩ' heq
          simp only [Finset.coe_filter, Set.mem_ofPred_eq, Bad, Finset.mem_filter,
            Finset.mem_univ, true_and] at hΩ hΩ'
          have hcol : ∀ c, c ≠ e b₀ → Ω c = Ω' c := fun c hc => by
            have := congrFun heq c
            simpa [Function.update_of_ne hc] using this
          have hent : ∀ j, j ≠ i → Ω (e b₀) j = Ω' (e b₀) j := fun j hj => by
            have := congrFun (congrFun heq (e b₀)) j
            simpa [Function.update_of_ne hj] using this
          have hy := yOf_congr u he b₀ hcol
          have huy : uyOf u e Ω b₀ = uyOf u e Ω' b₀ := by unfold uyOf; rw [hy]
          -- the two pairings differ only in the entry `(e b₀, i)`
          have hdiff : ⟪yOf u e Ω b₀, zcol u e Ω b₀⟫ - ⟪yOf u e Ω' b₀, zcol u e Ω' b₀⟫ =
              (uyOf u e Ω b₀).ofLp i * (((Ω (e b₀) i : ℕ) : ℝ) - ((Ω' (e b₀) i : ℕ) : ℝ)) := by
            rw [inner_y_zcol, inner_y_zcol, ← huy, ← Finset.sum_sub_distrib]
            rw [Finset.sum_eq_single i]
            · ring
            · intro j _ hj; rw [hent j hj]; ring
            · simp
          have hi := istar_spec hn hu e Ω b₀
          rw [hΩ.2] at hi
          have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
          set a := ⟪yOf u e Ω b₀, zcol u e Ω b₀⟫
          set b := ⟪yOf u e Ω' b₀, zcol u e Ω' b₀⟫
          set w := (uyOf u e Ω b₀).ofLp i
          set δ := ((Ω (e b₀) i : ℕ) : ℝ) - ((Ω' (e b₀) i : ℕ) : ℝ)
          have hab : (a - b) ^ 2 < 4 * (1 / (16 * n)) := by nlinarith [sq_nonneg (a + b)]
          rw [hdiff] at hab
          have hδ : δ ^ 2 < 1 := by
            have h1 : w ^ 2 * δ ^ 2 < 1 / (4 * n) := by
              have : 4 * (1 / (16 * (n : ℝ))) = 1 / (4 * n) := by field_simp; ring
              rw [← this, ← mul_pow]; exact hab
            have h2 : (1 / (n : ℝ)) * δ ^ 2 ≤ w ^ 2 * δ ^ 2 :=
              mul_le_mul_of_nonneg_right hi (sq_nonneg _)
            have h3 : δ ^ 2 / n < 1 / (4 * n) := by
              rw [div_eq_mul_inv]; linarith [show (1 / (n : ℝ)) * δ ^ 2 = δ ^ 2 * (n:ℝ)⁻¹ by ring]
            rw [div_lt_div_iff₀ hnpos (by positivity)] at h3
            nlinarith
          have hint : (Ω (e b₀) i : ℕ) = (Ω' (e b₀) i : ℕ) := by
            by_contra hne
            rcases Nat.lt_or_gt_of_ne hne with h | h
            · have h1 : ((Ω (e b₀) i : ℕ) : ℝ) + 1 ≤ ((Ω' (e b₀) i : ℕ) : ℝ) := by exact_mod_cast h
              have : 1 ≤ δ ^ 2 := by nlinarith
              linarith
            · have h1 : ((Ω' (e b₀) i : ℕ) : ℝ) + 1 ≤ ((Ω (e b₀) i : ℕ) : ℝ) := by exact_mod_cast h
              have : 1 ≤ δ ^ 2 := by nlinarith
              linarith
          funext c j
          by_cases hc : c = e b₀
          · subst hc
            by_cases hj : j = i
            · subst hj; exact Fin.ext hint
            · exact hent j hj
          · rw [hcol c hc]
    _ = n * K ^ (n * ℓ - 1) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]



/-- **No bad column gives the lower bound on `Z`.** -/
theorem zcond_of_good (hn : 0 < n) {u : β → EuclideanSpace ℝ (Fin n)} (e : β → Fin ℓ)
    (Ω : Fin ℓ → Fin n → Fin K)
    (hgood : ∀ b₀, 1 / (16 * n) ≤ ⟪yOf u e Ω b₀, zcol u e Ω b₀⟫ ^ 2) (x : β → ℝ) :
    (∑ b, x b ^ 2) / (16 * n * Fintype.card β) ≤
      ∑ a, (∑ b, ⟪u a, gridVec Ω (e b)⟫ * x b) ^ 2 := by
  classical
  by_cases hβ : Nonempty β
  swap
  · have : IsEmpty β := not_nonempty_iff.mp hβ
    simp
  obtain ⟨b₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun b => x b ^ 2)
    (Finset.univ_nonempty_iff.mpr hβ)
  set w : EuclideanSpace ℝ β := ∑ b, x b • zcol u e Ω b with hw
  have hwsq : ∑ a, (∑ b, ⟪u a, gridVec Ω (e b)⟫ * x b) ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    rw [hw]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      zcol]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hy := ynorm_spec b₀ fun b : {b // b ≠ b₀} => zcol u e Ω b.1
  have hpair : ⟪yOf u e Ω b₀, w⟫ = x b₀ * ⟪yOf u e Ω b₀, zcol u e Ω b₀⟫ := by
    rw [hw, inner_sum, Finset.sum_eq_single b₀]
    · rw [real_inner_smul_right]
    · intro b _ hb
      rw [real_inner_smul_right]
      have := hy.2 ⟨b, hb⟩
      unfold yOf
      rw [this, mul_zero]
    · simp
  have hcs : ⟪yOf u e Ω b₀, w⟫ ^ 2 ≤ ‖w‖ ^ 2 := by
    have h := real_inner_mul_inner_self_le (yOf u e Ω b₀) w
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    unfold yOf at h ⊢
    rw [hy.1] at h
    nlinarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hcard : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  have hsum : ∑ b, x b ^ 2 ≤ Fintype.card β * x b₀ ^ 2 := by
    calc ∑ b, x b ^ 2 ≤ ∑ _b : β, x b₀ ^ 2 := Finset.sum_le_sum fun b _ => hmax b (Finset.mem_univ _)
      _ = Fintype.card β * x b₀ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hwsq]
  have h1 : x b₀ ^ 2 * (1 / (16 * n)) ≤ ‖w‖ ^ 2 := by
    calc x b₀ ^ 2 * (1 / (16 * n)) ≤ x b₀ ^ 2 * ⟪yOf u e Ω b₀, zcol u e Ω b₀⟫ ^ 2 :=
          mul_le_mul_of_nonneg_left (hgood b₀) (sq_nonneg _)
      _ = ⟪yOf u e Ω b₀, w⟫ ^ 2 := by rw [hpair]; ring
      _ ≤ ‖w‖ ^ 2 := hcs
  rw [div_le_iff₀ (by positivity)]
  have h2 : x b₀ ^ 2 ≤ 16 * n * ‖w‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 16 * n by positivity)
    have e1 : 16 * (n : ℝ) * (x b₀ ^ 2 * (1 / (16 * n))) = x b₀ ^ 2 := by field_simp
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hcard.le
  nlinarith

/-- **The finite-grid lemma**: the lower bound `‖Z x‖² ≥ ‖x‖² / (16 n r)` fails with probability at
most `r n / K` over a uniform grid matrix. -/
theorem mass_not_zcond_le (hn : 0 < n) [NeZero K] {u : β → EuclideanSpace ℝ (Fin n)}
    (hu : Orthonormal ℝ u) {e : β → Fin ℓ} (he : Function.Injective e) :
    mass (PMF.uniformOfFintype (Fin ℓ → Fin n → Fin K)) (fun Ω => ¬ ∀ x : β → ℝ,
        (∑ b, x b ^ 2) / (16 * n * Fintype.card β) ≤
          ∑ a, (∑ b, ⟪u a, gridVec Ω (e b)⟫ * x b) ^ 2) ≤
      (Fintype.card β * n : ENNReal) / K := by
  classical
  have hsub : ∀ Ω : Fin ℓ → Fin n → Fin K, (¬ ∀ x : β → ℝ,
      (∑ b, x b ^ 2) / (16 * n * Fintype.card β) ≤
        ∑ a, (∑ b, ⟪u a, gridVec Ω (e b)⟫ * x b) ^ 2) →
      ∃ b₀ ∈ (Finset.univ : Finset β), ⟪yOf u e Ω b₀, zcol u e Ω b₀⟫ ^ 2 < 1 / (16 * n) := by
    intro Ω h
    by_contra hall
    push Not at hall
    exact h (zcond_of_good hn e Ω fun b₀ => hall b₀ (Finset.mem_univ _))
  refine (mass_mono _ hsub).trans ((mass_exists_finset_le _ _ _).trans ?_)
  have hone : ∀ b₀ : β, mass (PMF.uniformOfFintype (Fin ℓ → Fin n → Fin K))
      (fun Ω => ⟪yOf u e Ω b₀, zcol u e Ω b₀⟫ ^ 2 < 1 / (16 * n)) ≤ (n : ENNReal) / K := by
    intro b₀
    rw [mass_uniform]
    have hc := card_bad_le (K := K) (ℓ := ℓ) hn hu he b₀
    have hℓ : 0 < ℓ := Fin.pos (e b₀)
    have hK : (0 : ℕ) < K := Nat.pos_of_ne_zero (NeZero.ne K)
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    have hmn : (K ^ n) ^ ℓ = K * K ^ (n * ℓ - 1) := by
      rw [← pow_mul, ← pow_succ']; congr 1; have := Nat.mul_pos hn hℓ; omega
    rw [hmn]
    push_cast
    have hc' : ((Finset.univ.filter fun Ω : Fin ℓ → Fin n → Fin K =>
        ⟪yOf u e Ω b₀, zcol u e Ω b₀⟫ ^ 2 < 1 / (16 * n)).card : ENNReal) ≤
        (n : ENNReal) * (K : ENNReal) ^ (n * ℓ - 1) := by exact_mod_cast hc
    have hKne : ((K : ENNReal) ^ (n * ℓ - 1)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hK.ne')
    have hKtop : ((K : ENNReal) ^ (n * ℓ - 1)) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top K)
    calc _ ≤ (n : ENNReal) * (K : ENNReal) ^ (n * ℓ - 1) / ((K : ENNReal) * (K : ENNReal) ^ (n * ℓ - 1)) :=
          ENNReal.div_le_div_right hc' _
      _ = (n : ENNReal) / K := ENNReal.mul_div_mul_right _ _ hKne hKtop
  calc ∑ b₀ ∈ (Finset.univ : Finset β), mass (PMF.uniformOfFintype (Fin ℓ → Fin n → Fin K))
        (fun Ω => ⟪yOf u e Ω b₀, zcol u e Ω b₀⟫ ^ 2 < 1 / (16 * n))
      ≤ ∑ _b₀ ∈ (Finset.univ : Finset β), (n : ENNReal) / K := Finset.sum_le_sum fun b₀ _ => hone b₀
    _ = (Fintype.card β * n : ENNReal) / K := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end

end CutQueryComplexity.Quantum.WeightedGlobalMinCut
