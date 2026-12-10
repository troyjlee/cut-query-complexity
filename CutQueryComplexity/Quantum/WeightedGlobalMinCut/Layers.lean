import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Chebyshev

set_option autoImplicit false

/-! # Layers: bipartitions separating every pair about equally often (plan, step 5)

The product queries of the approximation algorithm act on bipartite graphs. The input graph is
split into `m = layerCount n = O(log n)` bipartite layers: layer `ℓ` keeps the edges between
`{side ℓ = false}` and `{side ℓ = true}`. If every pair of distinct vertices is separated in
`(1 ± 10⁻³) m/2` layers, the cut functions of the layers add up to `(1 ± 10⁻³) (m/2) c_G`.

`exists_layers` proves that such a family exists, by the finite probabilistic method: give every
vertex a uniform label in `{0,1}^m`; two vertices are separated in as many layers as their labels
differ, and a Hoeffding count (`card_far_le`, by exponential moments) bounds the labels whose
difference has weight far from `m/2`; a union bound over the pairs leaves a good labeling. The
family depends on `n` only and is chosen offline.
-/

namespace CutQueryComplexity.Quantum.WeightedGlobalMinCut

noncomputable section

/-- The number of layers, `4 · 10⁶ (⌈log₂ n⌉ + 1)` (irreducible, so that its large numeral is
never unfolded by accident). -/
@[irreducible] def layerCount (n : ℕ) : ℕ := 4000000 * (Nat.clog 2 n + 1)

theorem layerCount_eq (n : ℕ) : layerCount n = 4000000 * (Nat.clog 2 n + 1) := by
  unfold layerCount; rfl

/-- The number of layers separating `u` and `v`. -/
def sepCount {m n : ℕ} (side : Fin m → Fin n → Bool) (u v : Fin n) : ℕ :=
  (Finset.univ.filter fun ℓ => side ℓ u ≠ side ℓ v).card

/-- The weight of a Boolean string. -/
def bweight {m : ℕ} (c : Fin m → Bool) : ℕ := (Finset.univ.filter fun ℓ => c ℓ = true).card

/-- The signed sum `#true − #false = 2 wt(c) − m`. -/
theorem sum_sign_eq {m : ℕ} (c : Fin m → Bool) :
    (∑ ℓ, (if c ℓ = true then (1 : ℝ) else -1)) = 2 * bweight c - m := by
  have h : ∀ ℓ, (if c ℓ = true then (1 : ℝ) else -1) = 2 * (if c ℓ = true then 1 else 0) - 1 :=
    fun ℓ => by split_ifs <;> ring
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, bweight]

/-- The exponential moment of the signed sum: `∑_c exp(λ s(c)) ≤ 2^m exp(λ² m / 2)`. -/
theorem sum_exp_sign_le (m : ℕ) (s' : ℝ) :
    (∑ c : Fin m → Bool, Real.exp (s' * (2 * bweight c - m))) ≤
      2 ^ m * Real.exp (s' ^ 2 * m / 2) := by
  have hprod : ∀ c : Fin m → Bool, Real.exp (s' * (2 * bweight c - m)) =
      ∏ ℓ, Real.exp (s' * (if c ℓ = true then 1 else -1)) := by
    intro c
    rw [← sum_sign_eq, Finset.mul_sum, Real.exp_sum]
  simp only [hprod]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => Real.exp (s' * (if b = true then 1 else -1)))]
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, mul_one, mul_neg]
  have hc : Real.exp s' + Real.exp (-s') ≤ 2 * Real.exp (s' ^ 2 / 2) := by
    have := Real.cosh_le_exp_half_sq s'
    rw [Real.cosh_eq] at this
    linarith
  calc (Real.exp s' + Real.exp (-s')) ^ m ≤ (2 * Real.exp (s' ^ 2 / 2)) ^ m :=
        pow_le_pow_left₀ (by positivity) hc m
    _ = 2 ^ m * Real.exp (s' ^ 2 * m / 2) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        ring

/-- One tail, by Markov's inequality on the exponential moment. -/
theorem card_upper_le (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ((Finset.univ.filter fun c : Fin m → Bool => δ * m ≤ (2 * bweight c : ℝ) - m).card : ℝ) ≤
      2 ^ m * Real.exp (-(δ ^ 2 * m / 2)) := by
  set F := Finset.univ.filter fun c : Fin m → Bool => δ * m ≤ (2 * bweight c : ℝ) - m
  have h1 : (F.card : ℝ) * Real.exp (δ * (δ * m)) ≤
      ∑ c : Fin m → Bool, Real.exp (δ * (2 * bweight c - m)) := by
    calc (F.card : ℝ) * Real.exp (δ * (δ * m)) = ∑ _c ∈ F, Real.exp (δ * (δ * m)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ F, Real.exp (δ * (2 * bweight c - m)) := by
          refine Finset.sum_le_sum fun c hc => Real.exp_le_exp.mpr ?_
          exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hc).2 hδ
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => (Real.exp_pos _).le
  have h2 := sum_exp_sign_le m δ
  have h3 : (F.card : ℝ) ≤ 2 ^ m * Real.exp (δ ^ 2 * m / 2) / Real.exp (δ * (δ * m)) := by
    rw [le_div_iff₀ (Real.exp_pos _)]
    linarith
  calc (F.card : ℝ) ≤ 2 ^ m * Real.exp (δ ^ 2 * m / 2) / Real.exp (δ * (δ * m)) := h3
    _ = 2 ^ m * Real.exp (-(δ ^ 2 * m / 2)) := by
        rw [mul_div_assoc, ← Real.exp_sub]
        congr 2
        ring

/-- Negating a string reflects the weight. -/
theorem bweight_not {m : ℕ} (c : Fin m → Bool) : bweight (fun ℓ => !c ℓ) = m - bweight c := by
  unfold bweight
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (p := fun ℓ => c ℓ = true)
  rw [Finset.card_univ, Fintype.card_fin] at h
  have : (Finset.univ.filter fun ℓ => (!c ℓ) = true) =
      Finset.univ.filter fun ℓ => ¬ c ℓ = true := by
    ext ℓ; simp
  rw [this]
  omega

/-- **The Hoeffding count**: at most `2 · 2^m exp(−δ² m / 2)` strings have
`|2 wt(c) − m| ≥ δ m`. -/
theorem card_far_le (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ((Finset.univ.filter fun c : Fin m → Bool => δ * m ≤ |(2 * bweight c : ℝ) - m|).card : ℝ) ≤
      2 * (2 ^ m * Real.exp (-(δ ^ 2 * m / 2))) := by
  set U := Finset.univ.filter fun c : Fin m → Bool => δ * m ≤ (2 * bweight c : ℝ) - m
  set L := Finset.univ.filter fun c : Fin m → Bool => δ * m ≤ m - (2 * bweight c : ℝ)
  have hsub : (Finset.univ.filter fun c : Fin m → Bool => δ * m ≤ |(2 * bweight c : ℝ) - m|) ⊆
      U ∪ L := by
    intro c hc
    rw [Finset.mem_filter] at hc
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases le_total 0 ((2 * bweight c : ℝ) - m) with h | h
    · left; exact ⟨Finset.mem_univ _, by have := hc.2; rwa [abs_of_nonneg h] at this⟩
    · right; exact ⟨Finset.mem_univ _, by have := hc.2; rw [abs_of_nonpos h] at this; linarith⟩
  -- the lower tail is the upper tail of the negated strings
  have hL : L.card = U.card := by
    refine Finset.card_bij (fun c _ => fun ℓ => !c ℓ) (fun c hc => ?_) (fun c _ c' _ h => ?_)
      (fun c hc => ⟨fun ℓ => !c ℓ, ?_, by funext ℓ; simp⟩)
    · rw [Finset.mem_filter] at hc ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hw := bweight_not c
      have hle : bweight c ≤ m := by
        unfold bweight
        exact (Finset.card_filter_le _ _).trans (by simp)
      rw [hw, Nat.cast_sub hle]
      linarith [hc.2]
    · funext ℓ
      have := congrFun h ℓ
      simpa using this
    · rw [Finset.mem_filter] at hc ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hw := bweight_not c
      have hle : bweight c ≤ m := by
        unfold bweight
        exact (Finset.card_filter_le _ _).trans (by simp)
      rw [hw, Nat.cast_sub hle]
      linarith [hc.2]
  have hU := card_upper_le m hδ
  calc _ ≤ ((U ∪ L).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ (U.card : ℝ) + L.card := by exact_mod_cast Finset.card_union_le _ _
    _ ≤ 2 * (2 ^ m * Real.exp (-(δ ^ 2 * m / 2))) := by rw [hL]; linarith

/-- Strings far from balanced, in the integer form `m < 1000 |2 wt(c) − m|`. -/
def farSet (m : ℕ) : Finset (Fin m → Bool) :=
  Finset.univ.filter fun c => (m : ℤ) < 1000 * |2 * (bweight c : ℤ) - m|

theorem card_farSet_le (m : ℕ) :
    ((farSet m).card : ℝ) ≤ 2 * (2 ^ m * Real.exp (-((1 / 1000 : ℝ) ^ 2 * m / 2))) := by
  refine le_trans ?_ (card_far_le m (δ := 1 / 1000) (by norm_num))
  refine Nat.cast_le.mpr (Finset.card_le_card fun c hc => ?_)
  rw [farSet, Finset.mem_filter] at hc
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  have h : ((m : ℤ) : ℝ) < ((1000 * |2 * (bweight c : ℤ) - m| : ℤ) : ℝ) := by exact_mod_cast hc.2
  push_cast at h
  linarith

/-- Counting labelings whose labels at `u ≠ v` differ in a far string: replacing the label at
`v` by the difference is an involution onto the labelings whose label at `v` is far. -/
theorem card_pair_bad {m n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    (Finset.univ.filter fun x : Fin n → (Fin m → Bool) =>
        (fun ℓ => xor (x u ℓ) (x v ℓ)) ∈ farSet m).card =
      (farSet m).card * (2 ^ m) ^ (n - 1) := by
  classical
  let Φ : (Fin n → (Fin m → Bool)) → (Fin n → (Fin m → Bool)) :=
    fun x => Function.update x v (fun ℓ => xor (x u ℓ) (x v ℓ))
  have hΦu : ∀ x, Φ x u = x u := fun x => Function.update_of_ne huv _ _
  have hΦv : ∀ x, Φ x v = fun ℓ => xor (x u ℓ) (x v ℓ) := fun x => Function.update_self _ _ _
  have hΦΦ : ∀ x, Φ (Φ x) = x := by
    intro x
    funext w
    by_cases hw : w = v
    · subst hw
      rw [hΦv, hΦu, hΦv]
      funext ℓ
      simp
    · simp only [Φ, Function.update_of_ne hw]
  have hcard : (Finset.univ.filter fun x : Fin n → (Fin m → Bool) =>
        (fun ℓ => xor (x u ℓ) (x v ℓ)) ∈ farSet m).card =
      (Finset.univ.filter fun x : Fin n → (Fin m → Bool) => x v ∈ farSet m).card := by
    refine Finset.card_bij (fun x _ => Φ x) (fun x hx => ?_) (fun x _ y _ h => ?_)
      (fun y hy => ⟨Φ y, ?_, hΦΦ y⟩)
    · rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, by rw [hΦv]; exact hx.2⟩
    · rw [← hΦΦ x, ← hΦΦ y, h]
    · rw [Finset.mem_filter] at hy ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have : (fun ℓ => xor (Φ y u ℓ) (Φ y v ℓ)) = y v := by
        rw [hΦu, hΦv]; funext ℓ; simp
      rw [this]; exact hy.2
  rw [hcard]
  have hpi : (Finset.univ.filter fun x : Fin n → (Fin m → Bool) => x v ∈ farSet m) =
      Fintype.piFinset fun w => if w = v then farSet m else Finset.univ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h w
      split_ifs with hw
      · subst hw; exact h
      · exact Finset.mem_univ _
    · intro h
      simpa using h v
  rw [hpi, Fintype.card_piFinset]
  simp only [apply_ite Finset.card]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : (Finset.univ.filter fun w : Fin n => w = v).card = 1 := by
    rw [Finset.card_eq_one]; exact ⟨v, by ext w; simp⟩
  have h2 : (Finset.univ.filter fun w : Fin n => ¬ w = v).card = n - 1 := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun w => w = v)
    rw [h1, Finset.card_univ, Fintype.card_fin] at this
    omega
  rw [h1, h2, pow_one, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- **A good layer family exists**: every pair of distinct vertices is separated in
`(1 ± 10⁻³) m/2` of the `m = layerCount n` layers. -/
theorem exists_layers (n : ℕ) :
    ∃ side : Fin (layerCount n) → Fin n → Bool, ∀ u v, u ≠ v →
      1000 * |2 * (sepCount side u v : ℤ) - layerCount n| ≤ layerCount n := by
  classical
  set m := layerCount n with hm
  -- bad labelings: some pair differs in a far string
  set Bad := Finset.univ.filter fun x : Fin n → (Fin m → Bool) =>
    ∃ u v, u ≠ v ∧ (fun ℓ => xor (x u ℓ) (x v ℓ)) ∈ farSet m
  set Pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun uv => uv.1 ≠ uv.2
  have hBad : Bad ⊆ Pairs.biUnion fun uv => Finset.univ.filter fun x : Fin n → (Fin m → Bool) =>
        (fun ℓ => xor (x uv.1 ℓ) (x uv.2 ℓ)) ∈ farSet m := by
    intro x hx
    obtain ⟨u, v, huv, h⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_biUnion.mpr ⟨(u, v), by simp [Pairs, huv], Finset.mem_filter.mpr ⟨by simp, h⟩⟩
  have hcard : (Bad.card : ℝ) ≤ (n : ℝ) ^ 2 * ((farSet m).card * (2 ^ m) ^ (n - 1)) := by
    have h1 := Finset.card_le_card hBad
    have h2 := Finset.card_biUnion_le (s := Pairs) (t := fun uv =>
        Finset.univ.filter fun x : Fin n → (Fin m → Bool) =>
          (fun ℓ => xor (x uv.1 ℓ) (x uv.2 ℓ)) ∈ farSet m)
    have h3 : ∑ uv ∈ Pairs,
        (Finset.univ.filter fun x : Fin n → (Fin m → Bool) =>
          (fun ℓ => xor (x uv.1 ℓ) (x uv.2 ℓ)) ∈ farSet m).card ≤
          n ^ 2 * ((farSet m).card * (2 ^ m) ^ (n - 1)) := by
      calc _ = ∑ uv ∈ Pairs, (farSet m).card * (2 ^ m) ^ (n - 1) :=
            Finset.sum_congr rfl fun uv huv => card_pair_bad (Finset.mem_filter.mp huv).2
        _ ≤ (Finset.univ : Finset (Fin n × Fin n)).card *
            ((farSet m).card * (2 ^ m) ^ (n - 1)) := by
            rw [Finset.sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
        _ = n ^ 2 * ((farSet m).card * (2 ^ m) ^ (n - 1)) := by
            simp [Finset.card_univ, sq]
    exact_mod_cast h1.trans (h2.trans h3)
  -- the bad labelings are fewer than all labelings
  have htot : (Fintype.card (Fin n → (Fin m → Bool)) : ℝ) = (2 ^ m) ^ n := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
    push_cast; ring
  have hlt : (Bad.card : ℝ) < Fintype.card (Fin n → (Fin m → Bool)) := by
    rw [htot]
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · -- no vertices: no pair
      have : Bad = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨u, -, -, -⟩ := (Finset.mem_filter.mp hx).2
        exact (Fin.cast hn0 u).elim0
      rw [this, hn0]
      simp
    · have hF := card_farSet_le m
      set c := Nat.clog 2 n
      have hn2 : (n : ℝ) ≤ 2 ^ c := by exact_mod_cast Nat.le_pow_clog (by norm_num) n
      have hexp : Real.exp (-((1 / 1000 : ℝ) ^ 2 * m / 2)) = Real.exp (-(2 * (c + 1 : ℝ))) := by
        congr 1
        rw [hm, layerCount_eq]
        push_cast
        ring
      have he2 : (5 : ℝ) ≤ Real.exp 2 := by
        have := Real.quadratic_le_exp_of_nonneg (x := 2) (by norm_num)
        linarith
      have hbig : 2 * (n : ℝ) ^ 2 < Real.exp (2 * (c + 1 : ℝ)) := by
        have h5 : (5 : ℝ) ^ (c + 1) ≤ Real.exp (2 * (c + 1 : ℝ)) := by
          rw [show (2 * (c + 1 : ℝ)) = ((c + 1 : ℕ) : ℝ) * 2 by push_cast; ring, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (by norm_num) he2 _
        have h4 : (n : ℝ) ^ 2 ≤ 4 ^ c := by
          calc (n : ℝ) ^ 2 ≤ (2 ^ c) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hn2 2
            _ = 4 ^ c := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have h45 : (4 : ℝ) ^ c ≤ 5 ^ c := pow_le_pow_left₀ (by norm_num) (by norm_num) c
        have h5c : (0 : ℝ) < 5 ^ c := by positivity
        calc 2 * (n : ℝ) ^ 2 ≤ 2 * 5 ^ c := by linarith
          _ < 5 * 5 ^ c := by linarith
          _ = 5 ^ (c + 1) := by ring
          _ ≤ _ := h5
      have hpos : (0 : ℝ) < (2 ^ m) ^ (n - 1) := by positivity
      have hsplit : ((2 : ℝ) ^ m) ^ n = 2 ^ m * (2 ^ m) ^ (n - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [hexp] at hF
      have hFlt : (n : ℝ) ^ 2 * (farSet m).card < 2 ^ m := by
        have he : Real.exp (-(2 * (c + 1 : ℝ))) * Real.exp (2 * (c + 1 : ℝ)) = 1 := by
          rw [← Real.exp_add]; simp
        have hexpos := Real.exp_pos (-(2 * (c + 1 : ℝ)))
        have : (n : ℝ) ^ 2 * (2 * (2 ^ m * Real.exp (-(2 * (c + 1 : ℝ))))) < 2 ^ m := by
          have h2m : (0 : ℝ) < 2 ^ m := by positivity
          have hkey : 2 * (n : ℝ) ^ 2 * Real.exp (-(2 * (c + 1 : ℝ))) < 1 := by
            have h := mul_lt_mul_of_pos_right hbig hexpos
            rw [mul_comm (Real.exp (2 * (c + 1 : ℝ))), he] at h
            exact h
          calc (n : ℝ) ^ 2 * (2 * (2 ^ m * Real.exp (-(2 * (c + 1 : ℝ)))))
              = (2 * (n : ℝ) ^ 2 * Real.exp (-(2 * (c + 1 : ℝ)))) * 2 ^ m := by ring
            _ < 1 * 2 ^ m := mul_lt_mul_of_pos_right hkey h2m
            _ = 2 ^ m := one_mul _
        calc (n : ℝ) ^ 2 * (farSet m).card
            ≤ (n : ℝ) ^ 2 * (2 * (2 ^ m * Real.exp (-(2 * (c + 1 : ℝ))))) :=
              mul_le_mul_of_nonneg_left hF (by positivity)
          _ < 2 ^ m := this
      calc (Bad.card : ℝ) ≤ (n : ℝ) ^ 2 * ((farSet m).card * (2 ^ m) ^ (n - 1)) := hcard
        _ = ((n : ℝ) ^ 2 * (farSet m).card) * (2 ^ m) ^ (n - 1) := by ring
        _ < 2 ^ m * (2 ^ m) ^ (n - 1) := mul_lt_mul_of_pos_right hFlt hpos
        _ = _ := hsplit.symm
  -- a good labeling, read as the layer family
  obtain ⟨x, -, hx⟩ : ∃ x ∈ (Finset.univ : Finset (Fin n → (Fin m → Bool))), x ∉ Bad := by
    by_contra h
    push Not at h
    have : (Finset.univ : Finset (Fin n → (Fin m → Bool))) ⊆ Bad := fun x hx => h x hx
    have := Finset.card_le_card this
    rw [Finset.card_univ] at this
    have : (Fintype.card (Fin n → (Fin m → Bool)) : ℝ) ≤ Bad.card := by exact_mod_cast this
    linarith
  refine ⟨fun ℓ v => x v ℓ, fun u v huv => ?_⟩
  have hgood : (fun ℓ => xor (x u ℓ) (x v ℓ)) ∉ farSet m := by
    intro h
    exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, v, huv, h⟩)
  have hsep : sepCount (fun ℓ v => x v ℓ) u v = bweight (fun ℓ => xor (x u ℓ) (x v ℓ)) := by
    unfold sepCount bweight
    congr 1
  rw [hsep]
  rw [farSet, Finset.mem_filter] at hgood
  push Not at hgood
  exact hgood (Finset.mem_univ _)

end

end CutQueryComplexity.Quantum.WeightedGlobalMinCut
