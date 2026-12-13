import CutQueryComplexity.MaxCutLowerBound.Model
import CutQueryComplexity.MaxCutLowerBound.Adversary
import CutQueryComplexity.Model.Complexity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The deterministic weighted Max-Cut lower bound (Theorem 1)

* `deterministic_maxCut_lower_bound : Target`: for `1/2 < c ≤ 1` and `0 < ρ < 1` there are
  `κ > 0` and `n₀` such that for `n ≥ n₀` every deterministic cut-query tree returning a
  `c`-approximate maximum cut on every `Hard ρ` graph makes at least `κ n² / L(n)³` queries on
  some `Hard ρ` graph.
* `deterministicComplexity_maxCut_lower_bound`: the same bound, rounded up, for the library's
  exact deterministic complexity of the relation `Good c` on the promised inputs.
* `no_subquadratic_maxCut_approx`: the `51/100` ratio under the `99/100` promise. For every
  `δ > 0` and every `C`, for all large `n` every correct tree has a promised run costing more
  than `C n^(2-δ)`.

Constants (proof of manuscript Theorem 1): `θ = (max(ρ, 1/(2c)) + 1) / 2`, a rational
`0 < ε < min(1, 1/θ - 1)`, `η = 1 - θ (1 + ε) > 0`, `C = 1 + 256/ε²` (the constant of
`exists_indistinguishable_graph`) and `κ = η / (8 C)`. If `b ≤ κ n² / L³` and `n ≥ n₀`, where
`n + C (n + 1) L³ ≤ η n² / 8` for `n ≥ n₀` (`eventually_lower_order`, from `L⁷ ≤ √n`), the graph
of `exists_indistinguishable_graph` has a cut of weight `≥ θ n² / 2 > ρ W` while the replayed
output has weight `≤ n² / 4 < c θ n² / 2`.
-/

set_option autoImplicit false

namespace CutQueryComplexity.MaxCutLowerBound

open Filter Asymptotics

/-- Eventually `n + C (n + 1) L(n)³ ≤ η n² / 8`. -/
theorem eventually_lower_order {C η : ℝ} (hC : 0 ≤ C) (hη : 0 < η) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      (n : ℝ) + C * (n + 1) * (DetMinCut.logL n : ℝ) ^ 3 ≤ η * (n : ℝ) ^ 2 / 8 := by
  obtain ⟨N0, hN0, hN⟩ := DetMinCut.exists_logL7_threshold
  set M : ℕ := ⌈8 * (1 + 2 * C) / η⌉₊
  refine ⟨max N0 (M ^ 2), le_trans (by omega) (le_max_left _ _), fun n hn => ?_⟩
  have hnN0 : N0 ≤ n := le_of_max_le_left hn
  have hnM : M ^ 2 ≤ n := le_of_max_le_right hn
  set s := Nat.sqrt n
  have hsM : M ≤ s := Nat.le_sqrt'.mpr hnM
  have hs4 : 4 ≤ s := Nat.le_sqrt'.mpr (by omega)
  have hs2 : s ^ 2 ≤ n := Nat.sqrt_le' n
  have hL : DetMinCut.logL n ^ 3 ≤ s :=
    (Nat.pow_le_pow_right (DetMinCut.one_le_logL' n) (by norm_num : 3 ≤ 7)).trans (hN n hnN0)
  have hsR : 8 * (1 + 2 * C) / η ≤ (s : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hsM)
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hLR : (DetMinCut.logL n : ℝ) ^ 3 ≤ s := by exact_mod_cast hL
  have hs2R : (s : ℝ) ^ 2 ≤ n := by exact_mod_cast hs2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hkey : 8 * (1 + 2 * C) ≤ η * s := by rw [div_le_iff₀ hη] at hsR; linarith
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hs0 : (0 : ℝ) ≤ s := by linarith
  calc (n : ℝ) + C * (n + 1) * (DetMinCut.logL n : ℝ) ^ 3
      ≤ n * s + C * (2 * n) * s := by
        have h1 : (n : ℝ) ≤ n * s := le_mul_of_one_le_right hn0 hs1
        have h2 : C * (n + 1) * (DetMinCut.logL n : ℝ) ^ 3 ≤ C * (2 * n) * s := by
          have h3 : (0 : ℝ) ≤ (DetMinCut.logL n : ℝ) ^ 3 := by positivity
          calc C * (n + 1) * (DetMinCut.logL n : ℝ) ^ 3 ≤ C * (2 * n) * (DetMinCut.logL n : ℝ) ^ 3 := by
                gcongr; linarith
            _ ≤ C * (2 * n) * s := by gcongr
        linarith
    _ = n * s * (1 + 2 * C) := by ring
    _ ≤ n * s * (η * s / 8) := by gcongr; linarith
    _ = η * n * s ^ 2 / 8 := by ring
    _ ≤ η * n * n / 8 := by gcongr
    _ = η * (n : ℝ) ^ 2 / 8 := by ring

/-- **Theorem 1.** -/
theorem deterministic_maxCut_lower_bound : Target := by
  intro c ρ hc hc1 hρ hρ1
  have hc0 : 0 < c := by linarith
  -- The intermediate ratio `θ`.
  set m := max ρ (1 / (2 * c)) with hm
  have hm1 : m < 1 := max_lt hρ1 (by rw [div_lt_one (by linarith)]; linarith)
  set θ : ℝ := (m + 1) / 2 with hθdef
  have hθρ : ρ < θ := by have := le_max_left ρ (1 / (2 * c)); linarith
  have hθc : 1 / (2 * c) < θ := by have := le_max_right ρ (1 / (2 * c)); linarith
  have hθ1 : θ < 1 := by linarith
  have hθ0 : 0 < θ := by linarith
  -- The rational slack `ε`.
  have hgap : (0 : ℝ) < min 1 (1 / θ - 1) := by
    refine lt_min one_pos ?_
    rw [sub_pos, lt_div_iff₀ hθ0, one_mul]; exact hθ1
  obtain ⟨ε, hε0, hεlt⟩ := exists_rat_btwn hgap
  have hε0' : (0 : ℚ) < ε := by exact_mod_cast hε0
  have hε1 : ε < 1 := by
    have := hεlt.trans_le (min_le_left _ _)
    exact_mod_cast this
  have hεθ : (ε : ℝ) < 1 / θ - 1 := hεlt.trans_le (min_le_right _ _)
  set η : ℝ := 1 - θ * (1 + ε) with hηdef
  have hη : 0 < η := by
    have h1 : θ * (1 + ε) < θ * (1 + (1 / θ - 1)) := by gcongr
    have h2 : θ * (1 + (1 / θ - 1)) = 1 := by field_simp; ring
    linarith
  set C : ℝ := 1 + 256 / (ε : ℝ) ^ 2 with hCdef
  have hC : 0 < C := by positivity
  set κ : ℝ := η / (8 * C) with hκdef
  obtain ⟨n₀, hn₀3, hn₀⟩ := eventually_lower_order hC.le hη
  refine ⟨κ, by positivity, n₀, fun n hn q T hT => ?_⟩
  have hn3 : 3 ≤ n := hn₀3.trans hn
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  set L := DetMinCut.logL n with hLdef
  have hL3 : (0 : ℝ) < (L : ℝ) ^ 3 := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast DetMinCut.one_le_logL' n
    positivity
  set x : ℝ := κ * (n : ℝ) ^ 2 / (L : ℝ) ^ 3 with hxdef
  have hx : 0 ≤ x := by positivity
  have hxL : x * (L : ℝ) ^ 3 = κ * (n : ℝ) ^ 2 := by
    rw [hxdef, div_mul_cancel₀ _ hL3.ne']
  obtain ⟨G, hG, hcost⟩ := exists_run_above_threshold T hx hT (fun b hb T' => by
    apply fails_of_family (unitComplete n) T' c ρ
    intro Q S hQ
    obtain ⟨G, U, h, hw, hcons, hS, hdeg, hmass, hh, hcut⟩ :=
      exists_indistinguishable_graph hn3 hε0' hε1 Q S
    have hQR : (Q.card : ℝ) ≤ x := (by exact_mod_cast hQ : (Q.card : ℝ) ≤ b).trans hb
    -- The fixed pairs are few.
    have hlow := hn₀ n hn
    have hh' : (h : ℝ) ≤ η * (n : ℝ) ^ 2 / 8 + C * (n + 1) * (L : ℝ) ^ 3 := by
      calc (h : ℝ) ≤ C * (Q.card + n + 1) * (L : ℝ) ^ 3 := hh
        _ ≤ C * (x + n + 1) * (L : ℝ) ^ 3 := by gcongr
        _ = C * (x * (L : ℝ) ^ 3) + C * (n + 1) * (L : ℝ) ^ 3 := by ring
        _ = η * (n : ℝ) ^ 2 / 8 + C * (n + 1) * (L : ℝ) ^ 3 := by
            rw [hxL, hκdef]; field_simp
    have hnh : (n : ℝ) + h ≤ η * (n : ℝ) ^ 2 / 4 := by linarith
    -- The planted cut is heavy.
    have hcutU : θ * (n : ℝ) ^ 2 / 2 ≤ G.cut U := by
      have hε' : (0 : ℝ) < 1 + ε := by linarith
      calc θ * (n : ℝ) ^ 2 / 2 = 2 / (1 + (ε : ℝ)) * ((n : ℝ) ^ 2 / 4 * (θ * (1 + ε))) := by
            field_simp; norm_num
        _ = 2 / (1 + (ε : ℝ)) * ((n : ℝ) ^ 2 / 4 - η * (n : ℝ) ^ 2 / 4) := by
            rw [hηdef]; ring
        _ ≤ 2 / (1 + (ε : ℝ)) * ((n : ℝ) ^ 2 / 4 - n - h) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
        _ ≤ G.cut U := hcut
    have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    refine ⟨G, U, ⟨hw, hdeg, U, ?_⟩, hcons, ?_⟩
    · -- The promise `ρ W(G) ≤ cut(U)`.
      rw [hmass]
      have h1 : ρ * ((n : ℝ) * (n - 1) / 2) ≤ θ * (n : ℝ) ^ 2 / 2 := by
        have h2 : (n : ℝ) * (n - 1) ≤ (n : ℝ) ^ 2 := by nlinarith
        have h3 : (0 : ℝ) ≤ (n : ℝ) * (n - 1) := by nlinarith
        calc ρ * ((n : ℝ) * (n - 1) / 2) ≤ θ * ((n : ℝ) * (n - 1) / 2) :=
              mul_le_mul_of_nonneg_right hθρ.le (by linarith)
          _ ≤ θ * ((n : ℝ) ^ 2 / 2) := mul_le_mul_of_nonneg_left (by linarith) hθ0.le
          _ = θ * (n : ℝ) ^ 2 / 2 := by ring
      linarith
    · -- The replayed output is not `c`-approximate.
      rw [hS]
      have h1 := unitComplete_cut_le S
      have h2 : 1 < 2 * c * θ := by
        rw [div_lt_iff₀ (by linarith)] at hθc; linarith
      have h3 : (n : ℝ) ^ 2 / 4 < c * (θ * (n : ℝ) ^ 2 / 2) := by
        have e : c * (θ * (n : ℝ) ^ 2 / 2) = (2 * c * θ) * ((n : ℝ) ^ 2 / 4) := by ring
        rw [e]
        exact lt_mul_of_one_lt_left (by positivity) h2
      have h4 : c * (θ * (n : ℝ) ^ 2 / 2) ≤ c * G.cut U := mul_le_mul_of_nonneg_left hcutU hc0.le
      linarith)
  refine ⟨G, hG, ?_⟩
  have := (div_lt_iff₀ hL3).mp hcost
  linarith

/-- The exact deterministic cut-query complexity of `c`-approximate Max-Cut on the graphs
satisfying `Hard ρ` is at least `⌈κ n² / L(n)³⌉` for all `n ≥ n₀`. -/
theorem deterministicComplexity_maxCut_lower_bound (c ρ : ℝ) (hc : 1 / 2 < c) (hc1 : c ≤ 1)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ((⌈κ * (n : ℝ)^2 / (DetMinCut.logL n : ℝ)^3⌉₊ : ℕ) : WithTop ℕ) ≤
        deterministicComplexity
          (fun G : {G : WeightedGraph (Fin n) // Hard ρ G} => G.1.cut)
          (fun G S => Good c G.1 S) := by
  obtain ⟨κ, hκ, n₀, h⟩ := deterministic_maxCut_lower_bound c ρ hc hc1 hρ hρ1
  refine ⟨κ, hκ, n₀, fun n hn => le_queryComplexity fun q hq => ?_⟩
  obtain ⟨T, hT⟩ := hq
  have hcor : Correct T c ρ := fun G hG => hT ⟨G, hG⟩
  obtain ⟨G, -, hcost⟩ := h n hn q T hcor
  have hcq : (T.cost G.cut : ℝ) ≤ q := by exact_mod_cast T.cost_le G.cut
  have hL3 : (0 : ℝ) < (DetMinCut.logL n : ℝ) ^ 3 := by
    have : (1 : ℝ) ≤ DetMinCut.logL n := by exact_mod_cast DetMinCut.one_le_logL' n
    positivity
  have h1 : κ * (n : ℝ) ^ 2 / (DetMinCut.logL n : ℝ) ^ 3 ≤ q := by
    rw [div_le_iff₀ hL3]
    calc κ * (n : ℝ) ^ 2 ≤ (T.cost G.cut : ℝ) * (DetMinCut.logL n : ℝ) ^ 3 := hcost
      _ ≤ q * (DetMinCut.logL n : ℝ) ^ 3 := by gcongr
  exact_mod_cast Nat.ceil_le.mpr h1

/-! ## Polylogarithmic factors are subpolynomial -/

/-- `L(n) ≤ (3 / log 2) log n` for `n ≥ 2`. -/
theorem logL_le_mul_log {n : ℕ} (hn : 2 ≤ n) :
    (DetMinCut.logL n : ℝ) ≤ 3 / Real.log 2 * Real.log n := by
  have hn0 : n ≠ 0 := by omega
  set j := Nat.log 2 n
  have hj1 : 1 ≤ j := Nat.log_pos one_lt_two hn
  have hpow : 2 ^ j ≤ n := Nat.pow_log_le_self 2 hn0
  have hlt : n < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self one_lt_two n
  have hL : DetMinCut.logL n ≤ j + 2 := by
    unfold DetMinCut.logL
    refine max_le (by omega) ?_
    rw [Nat.clog_le_iff_le_pow one_lt_two, pow_succ]
    omega
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hjlog : (j : ℝ) * Real.log 2 ≤ Real.log n := by
    have h1 : ((2 ^ j : ℕ) : ℝ) ≤ n := by exact_mod_cast hpow
    push_cast at h1
    have := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow] at this
  have hLR : (DetMinCut.logL n : ℝ) ≤ 3 * j := by
    have : DetMinCut.logL n ≤ 3 * j := by omega
    exact_mod_cast this
  calc (DetMinCut.logL n : ℝ) ≤ 3 * j := hLR
    _ = 3 / Real.log 2 * ((j : ℝ) * Real.log 2) := by field_simp
    _ ≤ 3 / Real.log 2 * Real.log n := by gcongr

/-- For every `δ > 0` and every `K`, eventually `K L(n)³ < n^δ`. -/
theorem eventually_logL_cube_lt {δ : ℝ} (hδ : 0 < δ) (K : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K * (DetMinCut.logL n : ℝ) ^ 3 < (n : ℝ) ^ δ := by
  set A : ℝ := 3 / Real.log 2
  have hA : 0 < A := div_pos (by norm_num) (Real.log_pos one_lt_two)
  set c : ℝ := 1 / (2 * (|K| + 1) * A ^ 3)
  have hc : 0 < c := by positivity
  have ho := ((isLittleO_log_rpow_rpow_atTop (3 : ℝ) hδ).comp_tendsto
    tendsto_natCast_atTop_atTop).def hc
  obtain ⟨N, hN⟩ := eventually_atTop.mp ho
  refine ⟨max N 2, fun n hn => ?_⟩
  have hnN : N ≤ n := le_of_max_le_left hn
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hb := hN n hnN
  simp only [Function.comp_apply, Real.norm_eq_abs] at hb
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hpow0 : 0 < (n : ℝ) ^ δ := Real.rpow_pos_of_pos (by linarith) δ
  have h3 : Real.log n ^ (3 : ℝ) = Real.log n ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h3, abs_of_nonneg (by positivity), abs_of_pos hpow0] at hb
  have hL := logL_le_mul_log hn2
  have hL0 : (0 : ℝ) ≤ DetMinCut.logL n := Nat.cast_nonneg _
  have hL3 : (DetMinCut.logL n : ℝ) ^ 3 ≤ A ^ 3 * Real.log n ^ 3 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hL0 hL 3
  have hK : K * (DetMinCut.logL n : ℝ) ^ 3 ≤ (|K| + 1) * (DetMinCut.logL n : ℝ) ^ 3 := by
    have : K ≤ |K| + 1 := by linarith [le_abs_self K]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  calc K * (DetMinCut.logL n : ℝ) ^ 3 ≤ (|K| + 1) * (DetMinCut.logL n : ℝ) ^ 3 := hK
    _ ≤ (|K| + 1) * (A ^ 3 * Real.log n ^ 3) := by gcongr
    _ ≤ (|K| + 1) * (A ^ 3 * (c * (n : ℝ) ^ δ)) := by gcongr
    _ = (n : ℝ) ^ δ / 2 := by simp only [c]; field_simp
    _ < (n : ℝ) ^ δ := by linarith

/-- A `51/100`-approximation is impossible with `O(n^(2-δ))` deterministic cut queries, even
when some cut carries `99/100` of the total weight. -/
theorem no_subquadratic_maxCut_approx (δ C : ℝ) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (q : ℕ) (T : Tree n q),
      Correct T (51 / 100) (99 / 100) →
        ∃ G : WeightedGraph (Fin n), Hard (99 / 100) G ∧
          C * (n : ℝ) ^ (2 - δ) < (T.cost G.cut : ℝ) := by
  obtain ⟨κ, hκ, n₁, h⟩ := deterministic_maxCut_lower_bound (51 / 100) (99 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨n₂, hn₂⟩ := eventually_logL_cube_lt hδ ((|C| + 1) / κ)
  refine ⟨max (max n₁ n₂) 1, fun n hn q T hT => ?_⟩
  have hn1 : n₁ ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
  have hn2 : n₂ ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
  have hnpos : (0 : ℝ) < n := by
    have : 1 ≤ n := le_of_max_le_right hn
    exact_mod_cast this
  obtain ⟨G, hG, hcost⟩ := h n hn1 q T hT
  refine ⟨G, hG, ?_⟩
  have hL1 : (1 : ℝ) ≤ (DetMinCut.logL n : ℝ) := by exact_mod_cast DetMinCut.one_le_logL' n
  set L := (DetMinCut.logL n : ℝ)
  have hL3 : 0 < L ^ 3 := by positivity
  have hlt := hn₂ n hn2
  have hsplit : (n : ℝ) ^ (2 - δ) * (n : ℝ) ^ δ = (n : ℝ) ^ 2 := by
    rw [← Real.rpow_add hnpos, sub_add_cancel, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hp : 0 < (n : ℝ) ^ (2 - δ) := Real.rpow_pos_of_pos hnpos _
  -- `(|C|+1) n^(2-δ) L³ < κ n² ≤ cost · L³`.
  have h1 : (|C| + 1) * L ^ 3 < κ * (n : ℝ) ^ δ := by
    have := hlt
    rw [div_mul_eq_mul_div, div_lt_iff₀ hκ] at this
    linarith
  have h2 : (|C| + 1) * (n : ℝ) ^ (2 - δ) * L ^ 3 < (T.cost G.cut : ℝ) * L ^ 3 := by
    calc (|C| + 1) * (n : ℝ) ^ (2 - δ) * L ^ 3 = (n : ℝ) ^ (2 - δ) * ((|C| + 1) * L ^ 3) := by
          ring
      _ < (n : ℝ) ^ (2 - δ) * (κ * (n : ℝ) ^ δ) := by gcongr
      _ = κ * (n : ℝ) ^ 2 := by rw [← hsplit]; ring
      _ ≤ (T.cost G.cut : ℝ) * L ^ 3 := hcost
  have h3 : (|C| + 1) * (n : ℝ) ^ (2 - δ) < (T.cost G.cut : ℝ) :=
    lt_of_mul_lt_mul_right h2 hL3.le
  have h4 : C * (n : ℝ) ^ (2 - δ) ≤ (|C| + 1) * (n : ℝ) ^ (2 - δ) := by
    have : C ≤ |C| + 1 := by linarith [le_abs_self C]
    exact mul_le_mul_of_nonneg_right this hp.le
  linarith

end CutQueryComplexity.MaxCutLowerBound
