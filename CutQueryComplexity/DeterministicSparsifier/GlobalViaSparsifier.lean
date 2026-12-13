import CutQueryComplexity.DeterministicSparsifier.Endpoint
import CutQueryComplexity.UnitGlobalMinCut.Endpoint

/-! # Theorem 2(a) via Theorem 1 (det-sparsifier.tex, Section 6)

The paper's alternative route for Theorem 2(a) (`thm:exact`(a), `item:global`): at the end of
§2.3, "using Theorem 1 at `α = n^{2/3}` for the first pass would work equally well". The first
pass takes its approximation from Theorem 1 (`thm:main`) at distortion `α₁ = n^{2/3}`, which costs
`O(n^{4/3})` queries by part (i) with `ε = 1/3`; the partition pass (Lemma 23, `lem:pass`) then
runs at quality `α₁` in place of `a₁ = 1 + 8b₁` and leaves at most `784 α₁ n = O(n^{5/3})`
crossing edges; the rest of the proof of Theorem 2(a) in §6 is unchanged: the second pass routes
through centers with `b = s` (Lemma 22, `lem:route`), followed by a partition pass, recovery of the
interblock edges and the decoder (Lemmas 23–24, `lem:pass`, `lem:decode`). The low-degree branch
(forest certificates, Lemma 19, `lem:forest`) is unchanged.

* `SparsifierTarget` is the statement of Theorem 1 (`deterministic_sparsifier`) as a proposition.
  From a proof `hS` of it, `thmQ hS` and `thmT hS` are its budget function `q` and its public
  trees `T n α`, and `firstConst hS` is the constant `C₃` of its part (i) at `ε = 1/3`, all chosen
  by `Classical.choose`: they depend on nothing but `hS`, never on the hidden graph.
* **The program** `viaMainProg hS n`, on `Fin n` (the trees of Theorem 1 live on `Fin n`), with
  `r = ⌈n^{1/3}⌉`, `L = ⌈log₂(2n)⌉` and `s = r L` as in `UnitGlobalMinCut`: query all degrees
  (`n` queries) and take the minimum degree `δ`.
  - If `δ < max(32, s)`: the forest branch `UnitGlobalMinCut.forestBranch`, unchanged.
  - Otherwise, `viaHighBranch (viaFirstPass hS n) (alphaOne n)`:
    1. *first pass* (`viaFirstPass`): run Theorem 1's tree `thmT hS n α₁` at `α₁ = n^{2/3}`
       (`alphaOne`), replacing a `none` output by the empty graph so that the program is total.
       For `n ≥ 3` (so `2 ≤ α₁ ≤ n`; the high branch needs `δ ≥ 32`, hence `n ≥ 33`) it returns
       `H₁` with `L_G ⪯ L_{H₁} ⪯ α₁ L_G` on every weighted graph, so `H₁` has quality `α₁` on the
       singleton blocks (`viaFirstPass_quality`, from `SpectralApprox.cut_le`);
    2. the partition pass (Lemma 23 `lem:pass`, `UnitGlobalMinCut.pass_spec`) at quality `α₁` on
       the identity blocks: block map `p₁` with at most `784 α₁ n` interblock edges;
    3. exactly as in `UnitGlobalMinCut.highBranch`: the routing pass on the blocks of `p₁` with
       `b = s` (Lemma 22 `lem:route`, `routePass p₁ s s`), the partition pass at quality `1 + 8s`,
       capped recovery of all interblock edges (`AllPairs.recoverCapped`, cap `784 (1 + 8s) n`,
       Lemma 3(d)), and the decoder (Lemma 24 `lem:decode`, `decode`).
  The existing first routing pass (`routePass id (bOne n) s`) is not used.
* **Correctness** (`viaHighBranch_correct`, `viaMainProg_correct`): as in
  `UnitGlobalMinCut.highBranch_correct`, with the first quality hypothesis supplied by Theorem 1.
* **Cost.** The first pass costs at most `q(n, α₁)`, the type index of Theorem 1's tree
  (`viaFirstPass_cost`). Everything else costs at most `budget n = 10⁶ n r L²`
  (`viaHighBranch_cost`): since `α₁ ≤ r²` and `s ≥ r`, the quota sum of the second routing pass is
  at most `n + 1568 α₁ n / s ≤ n + 1568 n r`, and the remaining arithmetic is that of the existing
  high branch without its first routing pass (`rest_arith`). The public cap is
  `viaBudget hS n = budget n + q(n, α₁)`, and the compiled tree is `viaProgram hS n`.
* **The cap** (`viaBudget_le_real`): part (i) of Theorem 1 at `ε = 1/3` (`α₁ = n^{1 − 1/3}`,
  `n² / α₁ = n^{4/3}`) gives `q(n, α₁) ≤ C₃ n^{4/3}` for `n ≥ 3`, so
  `viaBudget hS n ≤ C' n^{4/3} L²` for `n ≥ 2` with `C' = 2·10⁶ + max(C₃, 0) + q(2, 2^{2/3})`
  (`viaConst`); the last term covers `n = 2`, where `α₁ = 2^{2/3} < 2` lies outside part (i).
  `C'` depends only on `hS`.
* `all_mincuts_of_sparsifier`: Theorem 1's statement implies the statement of Theorem 2(a)
  (`UnitGlobalMinCut.FourThirdsTarget`); its program reaches the sparsifier only through the
  hypothesis.
* `all_mincuts_four_thirds_via_sparsifier`: Theorem 2(a), proved through Theorem 1.
-/

set_option autoImplicit false

namespace CutQueryComplexity.DeterministicSparsifier.GlobalVia

/-- The statement of Theorem 1 (`thm:main`, `deterministic_sparsifier`) as a proposition. -/
def SparsifierTarget : Prop :=
  ∃ (q : ℕ → ℝ → ℕ)
    (T : (n : ℕ) → (α : ℝ) → DTree (Finset (Fin n)) ℝ (Option (WeightedGraph (Fin n))) (q n α)),
    (∀ (n : ℕ) (α : ℝ) (read : Finset (Fin n) → ℝ), (T n α).cost read ≤ q n α) ∧
    (∀ (n : ℕ) (α : ℝ), 2 ≤ n → 2 ≤ α → α ≤ n → ∀ G : WeightedGraph (Fin n),
      ∃ H, (T n α).eval G.cut = some H ∧ H.edgeCount ≤ 36 * (n - 1) ∧
        SpectralApprox G H α) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, ∀ (n : ℕ) (α : ℝ), 2 ≤ n → 2 ≤ α →
      α ≤ (n : ℝ) ^ (1 - ε) → (q n α : ℝ) ≤ C * (n : ℝ) ^ 2 / α) ∧
    (∃ C : ℝ, ∀ (n : ℕ) (α : ℝ), 2 ≤ n → 2 ≤ α → α ≤ n →
      (q n α : ℝ) ≤ (n : ℝ) ^ 2 / α *
        Real.exp (C * ((logLen n : ℝ) ^ 2 * Real.logb 2 (logLen n)) ^ (1 / 3 : ℝ)))

/-- Theorem 1 proves `SparsifierTarget`. -/
theorem sparsifierTarget : SparsifierTarget := deterministic_sparsifier

section Proof

open WeightedGraph Finset AllPairsAudit AllPairs BoundedFlowMinCut GHReduction UnitGlobalMinCut

noncomputable section

/-! ## Theorem 1, as supplied by the hypothesis -/

/-- The budget function `q` of Theorem 1, chosen from the hypothesis. -/
def thmQ (hS : SparsifierTarget) : ℕ → ℝ → ℕ := Classical.choose hS

/-- The public trees `T n α` of Theorem 1 (budget index `q n α`), chosen from the hypothesis. -/
def thmT (hS : SparsifierTarget) :
    (n : ℕ) → (α : ℝ) → DTree (Finset (Fin n)) ℝ (Option (WeightedGraph (Fin n))) (thmQ hS n α) :=
  Classical.choose (Classical.choose_spec hS)

/-- The two parts of Theorem 1 used here: the output guarantee for `2 ≤ α ≤ n`, and the budget
bound (i). -/
theorem thmT_spec (hS : SparsifierTarget) :
    (∀ (n : ℕ) (α : ℝ), 2 ≤ n → 2 ≤ α → α ≤ n → ∀ G : WeightedGraph (Fin n),
      ∃ H, (thmT hS n α).eval G.cut = some H ∧ H.edgeCount ≤ 36 * (n - 1) ∧
        SpectralApprox G H α) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ C : ℝ, ∀ (n : ℕ) (α : ℝ), 2 ≤ n → 2 ≤ α →
      α ≤ (n : ℝ) ^ (1 - ε) → (thmQ hS n α : ℝ) ≤ C * (n : ℝ) ^ 2 / α) :=
  ⟨(Classical.choose_spec (Classical.choose_spec hS)).2.1,
    (Classical.choose_spec (Classical.choose_spec hS)).2.2.1⟩

/-- The constant `C₃` of part (i) of Theorem 1 at `ε = 1/3`, chosen from the hypothesis. -/
def firstConst (hS : SparsifierTarget) : ℝ :=
  Classical.choose ((thmT_spec hS).2 (1 / 3) (by norm_num) (by norm_num))

/-- Part (i) of Theorem 1 at `ε = 1/3`: `q(n, α) ≤ C₃ n² / α` for `2 ≤ α ≤ n^{2/3}`. -/
theorem firstConst_spec (hS : SparsifierTarget) {n : ℕ} {α : ℝ} (hn : 2 ≤ n) (hα : 2 ≤ α)
    (hαn : α ≤ (n : ℝ) ^ (2 / 3 : ℝ)) :
    (thmQ hS n α : ℝ) ≤ firstConst hS * (n : ℝ) ^ 2 / α := by
  have h := Classical.choose_spec ((thmT_spec hS).2 (1 / 3) (by norm_num) (by norm_num))
  exact h n α hn hα (by rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num]; exact hαn)

/-! ## The first pass -/

/-- The distortion of the first pass, `α₁ = n^{2/3}`. -/
def alphaOne (n : ℕ) : ℝ := (n : ℝ) ^ (2 / 3 : ℝ)

/-- `α₁ ≥ 0`. -/
theorem alphaOne_nonneg (n : ℕ) : 0 ≤ alphaOne n := Real.rpow_nonneg (Nat.cast_nonneg n) _

/-- `α₁³ = n²`. -/
theorem alphaOne_cube (n : ℕ) : alphaOne n ^ 3 = (n : ℝ) ^ 2 := by
  unfold alphaOne
  rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (Nat.cast_nonneg n),
    show (2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- `α₁ ≥ 2` once `n ≥ 3` (`n² ≥ 9 > 2³`). -/
theorem two_le_alphaOne {n : ℕ} (hn : 3 ≤ n) : 2 ≤ alphaOne n := by
  have h : (2 : ℝ) ^ 3 < alphaOne n ^ 3 := by
    rw [alphaOne_cube]
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  exact (lt_of_pow_lt_pow_left₀ 3 (alphaOne_nonneg n) h).le

/-- `α₁ ≤ n` for `n ≥ 1`. -/
theorem alphaOne_le {n : ℕ} (hn : 1 ≤ n) : alphaOne n ≤ n := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc alphaOne n ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    _ = n := Real.rpow_one _

/-- `α₁ = n^{2/3} ≤ r²`, since `n ≤ r³`. -/
theorem alphaOne_le_cubeRoot_sq (n : ℕ) : alphaOne n ≤ (cubeRoot n : ℝ) ^ 2 := by
  have h : alphaOne n ^ 3 ≤ ((cubeRoot n : ℝ) ^ 2) ^ 3 := by
    rw [alphaOne_cube]
    have h1 : (n : ℝ) ≤ (cubeRoot n : ℝ) ^ 3 := by exact_mod_cast le_cubeRoot_cube n
    calc (n : ℝ) ^ 2 ≤ ((cubeRoot n : ℝ) ^ 3) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) h1 2
      _ = ((cubeRoot n : ℝ) ^ 2) ^ 3 := by ring
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h

/-- `n² / α₁ = n^{4/3}`. -/
theorem sq_div_alphaOne {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ 2 / alphaOne n = (n : ℝ) ^ (4 / 3 : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold alphaOne
  rw [show (4 / 3 : ℝ) = 2 - 2 / 3 by norm_num, Real.rpow_sub hn0, Real.rpow_two]

/-- **The first pass** (end of §2.3: Theorem 1, `thm:main`, at `α = n^{2/3}`). Theorem 1's public
tree at `α₁ = n^{2/3}`, run as a program; a `none` output (never produced for `n ≥ 3`) is replaced
by the empty graph, so the program is total. -/
def viaFirstPass (hS : SparsifierTarget) (n : ℕ) :
    Prog (Finset (Fin n)) ℝ (WeightedGraph (Fin n)) :=
  (liftDTree (thmT hS n (alphaOne n))).map fun o => o.getD 0

/-- For `n ≥ 3`, the first pass returns `H₁` with `L_G ⪯ L_{H₁} ⪯ α₁ L_G`, on every weighted
graph (Theorem 1 at `α₁ = n^{2/3}`, as `2 ≤ α₁ ≤ n`). -/
theorem viaFirstPass_spectral (hS : SparsifierTarget) {n : ℕ} (hn : 3 ≤ n)
    (G : WeightedGraph (Fin n)) :
    SpectralApprox G ((viaFirstPass hS n).eval G.cut) (alphaOne n) := by
  obtain ⟨H, hH, -, hGH⟩ := (thmT_spec hS).1 n (alphaOne n) (by omega) (two_le_alphaOne hn)
    (alphaOne_le (by omega)) G
  simp only [viaFirstPass, Prog.eval_map, liftDTree_eval, hH, Option.getD_some]
  exact hGH

/-- On the singleton blocks (`p = id`), a label set is its own preimage. -/
theorem pull_id_eq {V : Type} [Fintype V] [DecidableEq V] (T : Finset V) :
    pull (id : V → V) T = T := by
  ext v
  simp

/-- **The quality hypothesis of the first partition pass** (Lemma 23, `lem:pass`, with `a = α₁`).
For `n ≥ 3`, the first pass's output has quality `α₁` on the singleton blocks:
`c_G(T) ≤ c_{H₁}(T) ≤ α₁ c_G(T)` for every `T` (`SpectralApprox.cut_le`). -/
theorem viaFirstPass_quality (hS : SparsifierTarget) {n : ℕ} (hn : 3 ≤ n)
    (G : WeightedGraph (Fin n)) :
    Quality G id ((viaFirstPass hS n).eval G.cut) (alphaOne n) := fun T => by
  rw [pull_id_eq]
  exact (viaFirstPass_spectral hS hn G).cut_le T

/-- The first pass costs at most `q(n, α₁)` queries on every answer function. -/
theorem viaFirstPass_cost (hS : SparsifierTarget) (n : ℕ) (read : Finset (Fin n) → ℝ) :
    (viaFirstPass hS n).cost read ≤ thmQ hS n (alphaOne n) := by
  simp only [viaFirstPass, Prog.cost_map, liftDTree_cost]
  exact DTree.cost_le _ read

/-- Part (i) of Theorem 1 at `ε = 1/3`: `q(n, α₁) ≤ C₃ n^{4/3}` for `n ≥ 3`. -/
theorem thmQ_alphaOne_le (hS : SparsifierTarget) {n : ℕ} (hn : 3 ≤ n) :
    (thmQ hS n (alphaOne n) : ℝ) ≤ firstConst hS * (n : ℝ) ^ (4 / 3 : ℝ) := by
  have h := firstConst_spec hS (by omega : 2 ≤ n) (two_le_alphaOne hn) le_rfl
  rwa [mul_div_assoc, sq_div_alphaOne (by omega)] at h

/-! ## The high branch with a supplied first approximation -/

section HighBranch

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The high-degree branch with a supplied first pass** (proof of Theorem 2(a), `thm:exact`(a),
steps 1–2, with the first approximation supplied). `first` returns an explicit graph on the
vertices, assumed (in the proofs only) to have quality `a₁` on the singleton blocks. Then: the
partition pass (Lemma 23, `lem:pass`) at quality `a₁` on the identity blocks, and from there on
exactly the steps of `UnitGlobalMinCut.highBranch` after its first partition pass: routing on the
new blocks with `b = s` (Lemma 22, `lem:route`), the partition pass at quality `1 + 8s`, capped
recovery of the interblock edges, and the decoder (Lemma 24, `lem:decode`). -/
def viaHighBranch (first : Prog (Finset V) ℝ (WeightedGraph V)) (a₁ : ℝ) (degN : V → ℕ)
    (δ : ℕ) : Prog (Finset V) ℝ (AllMinCuts.Output V) :=
  first.bind fun H₁ =>
    (liftDTree (shaveProgram (passLeaves id H₁ a₁ δ) (passTau δ))).bind fun p₁ =>
    (routePass p₁ (sParam (Fintype.card V)) (sParam (Fintype.card V)) degN).bind fun H₂ =>
    (liftDTree (shaveProgram (passLeaves p₁ H₂ (qualTwo (Fintype.card V)) δ)
      (passTau δ))).bind fun p₂ =>
    (liftDTree (recoverCapped p₂ (recoveryCap (Fintype.card V)))).map fun R =>
      R.elim defaultOutput fun R => decode p₂ (fun v => (degN v : ℝ)) R

/-- **Correctness of the high branch.** On a simple graph of minimum degree `δ ≥ max(32, s)`, if
the first pass returns a graph of quality `a₁ ≥ 0` on the singleton blocks, the branch returns
the minimum-cut value and exactly the minimum-cut shores: Lemma 23(i) (`lem:pass`) twice keeps
every nontrivial minimum cut respected, and Lemma 24 (`lem:decode`) finishes. -/
theorem viaHighBranch_correct {G : WeightedGraph V} (hG : Unweighted G)
    (hn : 2 ≤ Fintype.card V) {first : Prog (Finset V) ℝ (WeightedGraph V)} {a₁ : ℝ}
    (ha₁ : 0 ≤ a₁) (hq₁ : Quality G id (first.eval G.cut) a₁) {δ : ℕ}
    (hδ : max 32 (sParam (Fintype.card V)) ≤ δ)
    (hmin : ∀ v, δ ≤ natDegree G v) (hδv : ∃ v, natDegree G v = δ) :
    AllMinCuts.Correct G ((viaHighBranch first a₁ (natDegree G) δ).eval G.cut) := by
  set n := Fintype.card V
  set s := sParam n
  have hs1 : 1 ≤ s := one_le_sParam (by omega)
  have hsδ : s ≤ δ := le_trans (le_max_right _ _) hδ
  have h32 : 32 ≤ δ := le_trans (le_max_left _ _) hδ
  obtain ⟨v₀, hv₀⟩ := hδv
  have hsn : s ≤ n := by
    have := natDegree_le G v₀
    omega
  have hdegS : ∀ v, s ≤ natDegree G v := fun v => hsδ.trans (hmin v)
  have hdegR : ∀ v, (δ : ℝ) ≤ G.degree v := fun v => by
    rw [degree_eq_natDegree hG]; exact_mod_cast hmin v
  have hδmin : ∃ v, G.degree v = δ := ⟨v₀, by rw [degree_eq_natDegree hG, hv₀]⟩
  -- the partition pass on the first approximation
  set H₁ := first.eval G.cut
  obtain ⟨hr₁, -, -⟩ := pass_spec hG ha₁ hq₁ (by omega) hdegR hδmin
  set p₁ := (shaveProgram (passLeaves id H₁ a₁ δ) (passTau δ)).eval G.cut
  -- pass 2
  have hq₂ := (routePass_spec hG (p := p₁) (b := s) hs1 le_rfl hsn hdegS).1
  set H₂ := (routePass p₁ s s (natDegree G)).eval G.cut
  obtain ⟨hr₂, hb₂, -⟩ := pass_spec hG (a := qualTwo n) (by unfold qualTwo; positivity) hq₂
    (by omega) hdegR hδmin
  set p₂ := (shaveProgram (passLeaves p₁ H₂ (qualTwo n) δ) (passTau δ)).eval G.cut
  -- recovery
  have hM : (∑ b, G.cut (fiber p₂ b)) ≤ 2 * (recoveryCap n : ℝ) := by
    unfold qualTwo at hb₂
    unfold recoveryCap
    push_cast
    linarith
  have hrec := recoverCapped_correct G hG p₂ (recoveryCap n) hM
  have heval : (viaHighBranch first a₁ (natDegree G) δ).eval G.cut =
      decode p₂ (fun v => (natDegree G v : ℝ)) (G.residual p₂) := by
    simp only [viaHighBranch, Prog.eval_bind, Prog.eval_map, liftDTree_eval]
    rw [hrec]
    rfl
  rw [heval]
  exact decode_correct hn (fun v => (degree_eq_natDegree hG v).symm)
    (fun S hS => residual_cut_of_respects G p₂ hS)
    (fun S hS h2 h2c => hr₂ S hS h2 h2c (hr₁ S hS h2 h2c (respects_id S)))

/-- The arithmetic of the existing high branch (`UnitGlobalMinCut.high_arith`) without its first
routing pass: the degrees, the first shaving, the second routing pass, the second shaving and the
recovery fit in `10⁶ n r L²`. -/
theorem rest_arith {n r L m T k S₂ : ℕ} (hr : 1 ≤ r) (hL : 1 ≤ L) (hm : m + 1 ≤ 2 * L)
    (hrn : r ≤ n) (hn3 : n ≤ r ^ 3) (hT : T * r ≤ 4 * n)
    (hk : k * r ≤ 16 * n + r) (hS₂ : S₂ ≤ 26657 * n * r) :
    n + (3 * n + ((T * (6 * (m + 1) ^ 2 + 3 * (m + 1)) + 3 * (m + 1) * S₂ +
        (T + k) ^ 2 * (6 * (m + 1) ^ 2)) +
      (3 * n + (n + (n + 2 * (784 * (1 + 8 * (r * L)) * n)) * (3 * (m + 1)))))) ≤
      10 ^ 6 * n * r * L ^ 2 := by
  have h := high_arith (S₁ := 0) hr hL hm hrn hn3 hT hk (Nat.zero_le _) hS₂
  omega

/-- **Cost of the high branch.** On a simple graph of minimum degree `δ ≥ max(32, s)`, if the
first pass returns a graph of quality `a₁` with `0 ≤ a₁ ≤ r²`, the degrees and the branch cost at
most the first pass plus `budget n = 10⁶ n r L²`. The partition pass at quality `a₁` leaves
boundary at most `1568 a₁ n ≤ 1568 r² n` (twice the `784 a₁ n` interblock edges of Lemma 23(ii),
`lem:pass`), so the quota sum of the second routing pass (Lemma 22, `lem:route`, `b = s`) is at
most `n + 1568 n r` (`s ≥ r`), as in the paper's step 2 (`M₁ / s = O(n r / L)`). -/
theorem viaHighBranch_cost {G : WeightedGraph V} (hG : Unweighted G)
    (hn : 2 ≤ Fintype.card V) {first : Prog (Finset V) ℝ (WeightedGraph V)} {a₁ : ℝ}
    (ha₁ : 0 ≤ a₁) (hq₁ : Quality G id (first.eval G.cut) a₁)
    (har : a₁ ≤ (cubeRoot (Fintype.card V) : ℝ) ^ 2) {δ : ℕ}
    (hδ : max 32 (sParam (Fintype.card V)) ≤ δ)
    (hmin : ∀ v, δ ≤ natDegree G v) (hδv : ∃ v, natDegree G v = δ) :
    Fintype.card V + (viaHighBranch first a₁ (natDegree G) δ).cost G.cut ≤
      first.cost G.cut + budget (Fintype.card V) := by
  set n := Fintype.card V
  set s := sParam n
  set r := cubeRoot n
  set L := logL n
  set m := searchDepth V
  set T := selFuel n s (Nat.clog 2 (2 * n))
  have hs1 : 1 ≤ s := one_le_sParam (by omega)
  have hsδ : s ≤ δ := le_trans (le_max_right _ _) hδ
  obtain ⟨v₀, hv₀⟩ := hδv
  have hsn : s ≤ n := by
    have := natDegree_le G v₀
    omega
  have hdegS : ∀ v, s ≤ natDegree G v := fun v => hsδ.trans (hmin v)
  have hdegR : ∀ v, (δ : ℝ) ≤ G.degree v := fun v => by
    rw [degree_eq_natDegree hG]; exact_mod_cast hmin v
  have hδmin : ∃ v, G.degree v = δ := ⟨v₀, by rw [degree_eq_natDegree hG, hv₀]⟩
  have hr1 : 1 ≤ r := one_le_cubeRoot (by omega)
  have hL1 : 1 ≤ L := one_le_logL (by omega)
  have hrn : r ≤ n := cubeRoot_le n
  have hn3 : n ≤ r ^ 3 := le_cubeRoot_cube n
  have hm : m + 1 ≤ 2 * L := searchDepth_succ_le V (by omega)
  have hT : T * r ≤ 4 * n := selFuel_mul_le hsn
  have hsrL : s = r * L := rfl
  -- the partition pass on the first approximation
  set H₁ := first.eval G.cut
  obtain ⟨-, hb₁, hk₁⟩ := pass_spec hG ha₁ hq₁ (by omega) hdegR hδmin
  set p₁ := (shaveProgram (passLeaves id H₁ a₁ δ) (passTau δ)).eval G.cut
  -- pass 2
  obtain ⟨-, hc₂⟩ := routePass_spec hG (p := p₁) (b := s) hs1 le_rfl hsn hdegS
  set H₂ := (routePass p₁ s s (natDegree G)).eval G.cut
  set p₂ := (shaveProgram (passLeaves p₁ H₂ (qualTwo n) δ) (passTau δ)).eval G.cut
  -- the quota sum of the second pass
  have hS₂ : ∑ v ∈ rowsOf p₁, 2 ^ quotaExp s (natDegree G v) ≤ 26657 * n * r := by
    refine (sum_quota_le _ hs1 _).trans ?_
    have hrows : (rowsOf p₁).card ≤ n := card_le_univ _
    have hreal : ((∑ v ∈ rowsOf p₁, natDegree G v : ℕ) : ℝ) ≤
        ((1568 * r ^ 2 * n : ℕ) : ℝ) := by
      push_cast
      have h1 := rows_degree_sum G p₁
      simp only [degree_eq_natDegree hG] at h1
      have h2 : 1568 * a₁ * (n : ℝ) ≤ 1568 * (r : ℝ) ^ 2 * n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left har (by norm_num))
          (Nat.cast_nonneg n)
      linarith
    have hnat : ∑ v ∈ rowsOf p₁, natDegree G v ≤ 1568 * r ^ 2 * n := by exact_mod_cast hreal
    have hdiv : (∑ v ∈ rowsOf p₁, natDegree G v) / s ≤ 1568 * (n * r) := by
      apply Nat.div_le_of_le_mul
      calc ∑ v ∈ rowsOf p₁, natDegree G v ≤ 1568 * r ^ 2 * n := hnat
        _ ≤ 1568 * r ^ 2 * n * L := Nat.le_mul_of_pos_right _ hL1
        _ = s * (1568 * (n * r)) := by rw [hsrL]; ring
    have hnr : n ≤ n * r := Nat.le_mul_of_pos_right n hr1
    have e2 : 26657 * n * r = 26657 * (n * r) := by ring
    omega
  have hk : (pinnedLabels p₁).card * r ≤ 16 * n + r := by
    rcases hk₁ with h | h
    · nlinarith
    · have hδ16 : r ≤ 16 * (δ / 16 + 1) := by
        have : r ≤ s := Nat.le_mul_of_pos_right r hL1
        omega
      calc (pinnedLabels p₁).card * r ≤ (pinnedLabels p₁).card * (16 * (δ / 16 + 1)) :=
            Nat.mul_le_mul_left _ hδ16
        _ = 16 * ((δ / 16 + 1) * (pinnedLabels p₁).card) := by ring
        _ ≤ 16 * n := Nat.mul_le_mul_left _ h
        _ ≤ 16 * n + r := Nat.le_add_right _ _
  -- the cost decomposition
  have hsh₁ := shaveProgram_cost (passLeaves id H₁ a₁ δ) (passTau δ) G.cut
  have hsh₂ := shaveProgram_cost (passLeaves p₁ H₂ (qualTwo n) δ) (passTau δ) G.cut
  have hrc := recoverCapped_cost p₂ (recoveryCap n) G.cut
  have hcost : (viaHighBranch first a₁ (natDegree G) δ).cost G.cut =
      first.cost G.cut +
        ((shaveProgram (passLeaves id H₁ a₁ δ) (passTau δ)).cost G.cut +
        ((routePass p₁ s s (natDegree G)).cost G.cut +
        ((shaveProgram (passLeaves p₁ H₂ (qualTwo n) δ) (passTau δ)).cost G.cut +
          (recoverCapped p₂ (recoveryCap n)).cost G.cut))) := by
    simp only [viaHighBranch, Prog.cost_bind, Prog.cost_map, liftDTree_cost, liftDTree_eval]
    rfl
  rw [hcost]
  have hc₂' : (routePass p₁ s s (natDegree G)).cost G.cut ≤
      T * (6 * (m + 1) ^ 2 + 3 * (m + 1)) +
        3 * (m + 1) * ∑ v ∈ rowsOf p₁, 2 ^ quotaExp s (natDegree G v) +
        (T + (pinnedLabels p₁).card) ^ 2 * (6 * (m + 1) ^ 2) := hc₂
  have hrc' : (recoverCapped p₂ (recoveryCap n)).cost G.cut ≤
      n + (n + 2 * (784 * (1 + 8 * (r * L)) * n)) * (3 * (m + 1)) :=
    le_of_le_of_eq hrc (by unfold recoveryBudget recoveryCap sParam; ring)
  have hsh₁' : (shaveProgram (passLeaves id H₁ a₁ δ) (passTau δ)).cost G.cut ≤ 3 * n := hsh₁
  have hsh₂' : (shaveProgram (passLeaves p₁ H₂ (qualTwo n) δ) (passTau δ)).cost G.cut ≤
      3 * n := hsh₂
  have hfin := rest_arith hr1 hL1 hm hrn hn3 hT hk hS₂
  have hbud : budget n = 10 ^ 6 * n * r * L ^ 2 := rfl
  rw [hbud]
  clear_value n s r L m T
  omega

end HighBranch

/-! ## The algorithm on `Fin n` -/

/-- **The algorithm** (proof of Theorem 2(a), `thm:exact`(a), with the first pass from Theorem 1).
Query all degrees; below the threshold `max(32, s)` run the forest branch (Lemma 19,
`lem:forest`), otherwise the high branch whose first pass is Theorem 1's tree at
`α₁ = n^{2/3}`. -/
def viaMainProg (hS : SparsifierTarget) (n : ℕ) :
    Prog (Finset (Fin n)) ℝ (AllMinCuts.Output (Fin n)) :=
  degreeProg.bind fun degN =>
    if h : (univ : Finset (Fin n)).Nonempty then
      if degN (minVertex degN h) < max 32 (sParam n) then
        forestBranch (degN (minVertex degN h))
      else viaHighBranch (viaFirstPass hS n) (alphaOne n) degN (degN (minVertex degN h))
    else Prog.pure defaultOutput

/-- The high branch runs only on large graphs: a vertex of degree at least `max(32, s)` forces
`n ≥ 33` (degrees are at most `n − 1`), so in particular `2 ≤ α₁ ≤ n`. -/
theorem le_card_of_high {n : ℕ} {G : WeightedGraph (Fin n)} {v : Fin n}
    (hδ : max 32 (sParam n) ≤ natDegree G v) : 33 ≤ n := by
  have h1 := natDegree_le G v
  have h2 : 32 ≤ natDegree G v := le_trans (le_max_left _ _) hδ
  rw [Fintype.card_fin] at h1
  omega

/-- **Correctness.** On every simple graph on `n ≥ 2` vertices, the program returns the
minimum-cut value and exactly the minimum-cut shores. -/
theorem viaMainProg_correct (hS : SparsifierTarget) {n : ℕ} (hn : 2 ≤ n)
    {G : WeightedGraph (Fin n)} (hG : Unweighted G) :
    AllMinCuts.Correct G (Prog.eval G.cut (viaMainProg hS n)) := by
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hn' : 2 ≤ Fintype.card (Fin n) := by rw [hcard]; exact hn
  have h : (univ : Finset (Fin n)).Nonempty :=
    univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega))
  simp only [viaMainProg, Prog.eval_bind, degreeProg_eval hG, dite_eq_left h]
  set v₀ := minVertex (natDegree G) h
  have hmin : ∀ v, natDegree G v₀ ≤ natDegree G v := minVertex_le _ h
  split_ifs with hlow
  · exact forestBranch_correct hG hn'
  · have hδ : max 32 (sParam n) ≤ natDegree G v₀ := not_lt.mp hlow
    have hδ' : max 32 (sParam (Fintype.card (Fin n))) ≤ natDegree G v₀ := by
      rw [hcard]; exact hδ
    exact viaHighBranch_correct hG hn' (alphaOne_nonneg n)
      (viaFirstPass_quality hS (by have := le_card_of_high hδ; omega) G) hδ' hmin ⟨v₀, rfl⟩

/-- **The public cap**: the cap `budget n = 10⁶ n r L²` of the existing program plus the cap
`q(n, α₁)` of Theorem 1's tree at `α₁ = n^{2/3}`. -/
def viaBudget (hS : SparsifierTarget) (n : ℕ) : ℕ := budget n + thmQ hS n (alphaOne n)

/-- **Cost.** On every simple graph on `n ≥ 2` vertices, the program uses at most
`viaBudget hS n` queries. -/
theorem viaMainProg_cost (hS : SparsifierTarget) {n : ℕ} (hn : 2 ≤ n)
    {G : WeightedGraph (Fin n)} (hG : Unweighted G) :
    Prog.cost G.cut (viaMainProg hS n) ≤ viaBudget hS n := by
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hn' : 2 ≤ Fintype.card (Fin n) := by rw [hcard]; exact hn
  have h : (univ : Finset (Fin n)).Nonempty :=
    univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega))
  simp only [viaMainProg, Prog.cost_bind, degreeProg_cost, degreeProg_eval hG, dite_eq_left h]
  set v₀ := minVertex (natDegree G) h
  have hmin : ∀ v, natDegree G v₀ ≤ natDegree G v := minVertex_le _ h
  unfold viaBudget
  split_ifs with hlow
  · have h1 := forestBranch_cost (V := Fin n) (natDegree G v₀) hn' (by rw [hcard]; exact hlow)
      G.cut
    rw [hcard] at h1
    omega
  · have hδ : max 32 (sParam n) ≤ natDegree G v₀ := not_lt.mp hlow
    have hδ' : max 32 (sParam (Fintype.card (Fin n))) ≤ natDegree G v₀ := by
      rw [hcard]; exact hδ
    have h1 := viaHighBranch_cost hG hn' (alphaOne_nonneg n)
      (viaFirstPass_quality hS (by have := le_card_of_high hδ; omega) G)
      (by rw [hcard]; exact alphaOne_le_cubeRoot_sq n) hδ' hmin ⟨v₀, rfl⟩
    have h2 := viaFirstPass_cost hS n G.cut
    rw [hcard] at h1
    omega

/-! ## The public decision tree and its cap -/

/-- **The program.** One public decision tree on `Fin n`, fixed before the graph (it depends only
on `hS` and `n`), with budget index `viaBudget hS n`. -/
def viaProgram (hS : SparsifierTarget) (n : ℕ) :
    DTree (Finset (Fin n)) ℝ (Option (AllMinCuts.Output (Fin n))) (viaBudget hS n) :=
  (viaMainProg hS n).toDTree (viaBudget hS n)

/-- **Correctness of the program.** On every simple graph on `n ≥ 2` vertices, the tree completes
with the minimum-cut value and exactly the minimum-cut shores. -/
theorem viaProgram_correct (hS : SparsifierTarget) {n : ℕ} (hn : 2 ≤ n)
    (G : WeightedGraph (Fin n)) (hG : Unweighted G) :
    ∃ out, (viaProgram hS n).eval G.cut = some out ∧ AllMinCuts.Correct G out :=
  ⟨_, Prog.toDTree_eval G.cut _ _ (viaMainProg_cost hS hn hG), viaMainProg_correct hS hn hG⟩

/-- The constant of the cap: `C' = 2·10⁶ + max(C₃, 0) + q(2, 2^{2/3})`. The last term covers
`n = 2`, where `α₁ = 2^{2/3} < 2` lies outside part (i) of Theorem 1. -/
def viaConst (hS : SparsifierTarget) : ℝ :=
  2 * budgetConst + max (firstConst hS) 0 + thmQ hS 2 (alphaOne 2)

/-- `C' > 0`. -/
theorem viaConst_pos (hS : SparsifierTarget) : 0 < viaConst hS := by
  unfold viaConst budgetConst
  have h1 : (0 : ℝ) ≤ max (firstConst hS) 0 := le_max_right _ _
  have h2 : (0 : ℝ) ≤ thmQ hS 2 (alphaOne 2) := Nat.cast_nonneg _
  push_cast
  linarith

/-- The first-pass cap in real form: `q(n, α₁) ≤ (max(C₃, 0) + q(2, 2^{2/3})) n^{4/3} L²` for
`n ≥ 2` (part (i) of Theorem 1 at `ε = 1/3` for `n ≥ 3`). -/
theorem thmQ_alphaOne_le_real (hS : SparsifierTarget) {n : ℕ} (hn : 2 ≤ n) :
    (thmQ hS n (alphaOne n) : ℝ) ≤ (max (firstConst hS) 0 + thmQ hS 2 (alphaOne 2)) *
      ((n : ℝ) ^ (4 / 3 : ℝ) * (Nat.clog 2 (2 * n) : ℝ) ^ 2) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hX : (1 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) := Real.one_le_rpow hnR (by norm_num)
  have hL : (1 : ℝ) ≤ (Nat.clog 2 (2 * n) : ℝ) := by
    exact_mod_cast one_le_logL (n := n) (by omega)
  have hL2 : (1 : ℝ) ≤ (Nat.clog 2 (2 * n) : ℝ) ^ 2 := one_le_pow₀ hL
  have hXY : (1 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) * (Nat.clog 2 (2 * n) : ℝ) ^ 2 := by nlinarith
  have hM : (0 : ℝ) ≤ max (firstConst hS) 0 := le_max_right _ _
  have hq2 : (0 : ℝ) ≤ thmQ hS 2 (alphaOne 2) := Nat.cast_nonneg _
  rcases (show n = 2 ∨ 3 ≤ n by omega) with rfl | h3
  · nlinarith
  · have hq := thmQ_alphaOne_le hS h3
    have hCX : firstConst hS * (n : ℝ) ^ (4 / 3 : ℝ) ≤
        max (firstConst hS) 0 * (n : ℝ) ^ (4 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    have hMX : max (firstConst hS) 0 * (n : ℝ) ^ (4 / 3 : ℝ) ≤
        max (firstConst hS) 0 * ((n : ℝ) ^ (4 / 3 : ℝ) * (Nat.clog 2 (2 * n) : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hM
    nlinarith

/-- **The real form of the cap**: `viaBudget hS n ≤ C' n^{4/3} L²` for `n ≥ 2`. -/
theorem viaBudget_le_real (hS : SparsifierTarget) {n : ℕ} (hn : 2 ≤ n) :
    (viaBudget hS n : ℝ) ≤ viaConst hS * (n : ℝ) ^ (4 / 3 : ℝ) * (Nat.clog 2 (2 * n) : ℝ) ^ 2 := by
  have hb : (budget n : ℝ) ≤
      2 * budgetConst * (n : ℝ) ^ (4 / 3 : ℝ) * (Nat.clog 2 (2 * n) : ℝ) ^ 2 :=
    budget_le_real (by omega)
  have hq := thmQ_alphaOne_le_real hS hn
  have e : viaConst hS * (n : ℝ) ^ (4 / 3 : ℝ) * (Nat.clog 2 (2 * n) : ℝ) ^ 2 =
      2 * budgetConst * (n : ℝ) ^ (4 / 3 : ℝ) * (Nat.clog 2 (2 * n) : ℝ) ^ 2 +
        (max (firstConst hS) 0 + thmQ hS 2 (alphaOne 2)) *
          ((n : ℝ) ^ (4 / 3 : ℝ) * (Nat.clog 2 (2 * n) : ℝ) ^ 2) := by
    unfold viaConst
    ring
  rw [e]
  unfold viaBudget
  push_cast
  linarith

end

end Proof

/-- **Theorem 2(a) from Theorem 1.** The statement of Theorem 1 implies the statement of
Theorem 2(a): one public tree per `n` with `O(n^{4/3} L²)` queries returns the minimum-cut value
and exactly the minimum-cut shores of every simple graph on `n ≥ 2` vertices. -/
theorem all_mincuts_of_sparsifier (hS : SparsifierTarget) :
    UnitGlobalMinCut.FourThirdsTarget := by
  exact ⟨viaConst hS, viaConst_pos hS, fun n hn =>
    ⟨viaBudget hS n, viaBudget_le_real hS hn, viaProgram hS n, fun read => DTree.cost_le _ read,
      fun G hG => viaProgram_correct hS hn G hG⟩⟩

/-- **Theorem 2(a) via Theorem 1** (det-sparsifier.tex, `thm:exact`(a), with the first pass from
`thm:main`): all global minimum cuts of a simple graph in `O(n^{4/3} log² n)` deterministic cut
queries. -/
theorem all_mincuts_four_thirds_via_sparsifier :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ q : ℕ, (q : ℝ) ≤ C * (n : ℝ) ^ (4 / 3 : ℝ) *
          (Nat.clog 2 (2 * n) : ℝ) ^ 2 ∧
        ∃ D : DTree (Finset (Fin n)) ℝ (Option (AllMinCuts.Output (Fin n))) q,
          (∀ read, D.cost read ≤ q) ∧
          ∀ G : WeightedGraph (Fin n), AllPairsAudit.Unweighted G →
            ∃ out, D.eval G.cut = some out ∧ AllMinCuts.Correct G out :=
  all_mincuts_of_sparsifier sparsifierTarget

end CutQueryComplexity.DeterministicSparsifier.GlobalVia
