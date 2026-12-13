import CutQueryComplexity.UnitGlobalMinCut.Budget
import CutQueryComplexity.AllPairs.Representation

/-! # All global minimum cuts of a simple graph in `O(n^{4/3} L²)` cut queries

Plan `docs/DETERMINISTIC_GLOBAL_MINCUT_PLAN.md`, the first assertion of Theorem 2 of
*Deterministic cut sparsification across the full distortion range*.

`mainProg` queries all degrees and takes the minimum `δ`. With `n = |V|`, `r = ⌈n^{1/3}⌉`,
`L = ⌈log₂(2n)⌉` and `s = r L`:

* `δ < max(32, s)`: the forest certificate at level `δ + 1` and its offline family
  (`forestBranch`, correct by `strictCertificate_family`);
* otherwise (`highBranch`): a routing pass on the identity blocks with `b₁ = max(r², s)`, a
  partition pass at quality `a₁ = 1 + 8b₁`, a routing pass on the new blocks with `b = s`, a
  partition pass at quality `a₂ = 1 + 8s`, capped recovery of all interblock edges
  (`AllPairs.recoverCapped`, cap `784 (1 + 8s) n`), and the decoder. A failed recovery returns a
  fixed default; on simple graphs the boundary bound of the second pass rules it out.

Every step reads only answers and public data. `program n` compiles `mainProg` on `Fin n` at the
public cap `budget n = 10⁶ n r L²`; `program_correct` and `program_cost` are its contracts, and
`deterministic_all_mincuts_four_thirds` is the public statement with the cap
`2·10⁶ n^{4/3} L²` (`budget_le_real`). `deterministic_mincut_four_thirds` is the single-shore
corollary: the same tree followed by an offline choice of one shore of the family
(`shoreProgram`).
-/

set_option autoImplicit false

namespace CutQueryComplexity.UnitGlobalMinCut

open WeightedGraph Finset AllPairsAudit AllPairs BoundedFlowMinCut GHReduction
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## The program -/

/-- The fixed output after an aborted recovery; never reached on simple graphs. -/
def defaultOutput : AllMinCuts.Output V := ⟨∅, 0⟩

/-- The first rerouting parameter `b₁ = max(r², s)`. -/
def bOne (n : ℕ) : ℕ := max (cubeRoot n ^ 2) (sParam n)

/-- The quality of the first routed graph, `1 + 8 b₁`. -/
def qualOne (n : ℕ) : ℝ := 1 + 8 * (bOne n : ℝ)

/-- The quality of the second routed graph, `1 + 8 s`. -/
def qualTwo (n : ℕ) : ℝ := 1 + 8 * (sParam n : ℝ)

/-- The interblock edge cap of the final recovery, `784 (1 + 8s) n`. -/
def recoveryCap (n : ℕ) : ℕ := 784 * (1 + 8 * sParam n) * n

/-- **The low-degree branch.** -/
def forestBranch (δ : ℕ) : Prog (Finset V) ℝ (AllMinCuts.Output V) :=
  (liftDTree (thresholdCertificate (V := V) (δ + 1))).map AllMinCuts.familyOf

/-- **The high-degree branch.** -/
def highBranch (degN : V → ℕ) (δ : ℕ) : Prog (Finset V) ℝ (AllMinCuts.Output V) :=
  (routePass id (bOne (Fintype.card V)) (sParam (Fintype.card V)) degN).bind fun H₁ =>
    (liftDTree (shaveProgram (passLeaves id H₁ (qualOne (Fintype.card V)) δ)
      (passTau δ))).bind fun p₁ =>
    (routePass p₁ (sParam (Fintype.card V)) (sParam (Fintype.card V)) degN).bind fun H₂ =>
    (liftDTree (shaveProgram (passLeaves p₁ H₂ (qualTwo (Fintype.card V)) δ)
      (passTau δ))).bind fun p₂ =>
    (liftDTree (recoverCapped p₂ (recoveryCap (Fintype.card V)))).map fun R =>
      R.elim defaultOutput fun R => decode p₂ (fun v => (degN v : ℝ)) R

/-- **The algorithm.** -/
def mainProg : Prog (Finset V) ℝ (AllMinCuts.Output V) :=
  degreeProg.bind fun degN =>
    if h : (univ : Finset V).Nonempty then
      if degN (minVertex degN h) < max 32 (sParam (Fintype.card V)) then
        forestBranch (degN (minVertex degN h))
      else highBranch degN (degN (minVertex degN h))
    else Prog.pure defaultOutput

/-! ## Correctness -/

omit [Fintype V] [DecidableEq V] in
theorem respects_id (S : Finset V) : Respects id S := fun u v h => by
  simp only [id] at h; subst h; rfl

theorem one_le_sParam {n : ℕ} (hn : 1 ≤ n) : 1 ≤ sParam n := by
  have := Nat.mul_le_mul (one_le_cubeRoot hn) (one_le_logL hn)
  simpa [sParam] using this

theorem forestBranch_correct {G : WeightedGraph V} (hG : Unweighted G)
    (hn : 2 ≤ Fintype.card V) {v₀ : V} :
    AllMinCuts.Correct G ((forestBranch (natDegree G v₀)).eval G.cut) := by
  simp only [forestBranch, Prog.eval_map, liftDTree_eval]
  apply strictCertificate_family G _ (natDegree G v₀ + 1)
    (thresholdCertificate_correct _ G (integral_of_unweighted hG))
  have := mincutValue_le_natDegree hG hn v₀
  push_cast
  linarith

theorem highBranch_correct {G : WeightedGraph V} (hG : Unweighted G)
    (hn : 2 ≤ Fintype.card V) {δ : ℕ} (hδ : max 32 (sParam (Fintype.card V)) ≤ δ)
    (hmin : ∀ v, δ ≤ natDegree G v) (hδv : ∃ v, natDegree G v = δ) :
    AllMinCuts.Correct G ((highBranch (natDegree G) δ).eval G.cut) := by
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
  -- pass 1
  have hq₁ := (routePass_spec hG (p := id) (b := bOne n) hs1 (le_max_right _ _) hsn hdegS).1
  set H₁ := (routePass id (bOne n) s (natDegree G)).eval G.cut
  obtain ⟨hr₁, -, -⟩ := pass_spec hG (a := qualOne n) (by unfold qualOne; positivity) hq₁
    (by omega) hdegR hδmin
  set p₁ := (shaveProgram (passLeaves id H₁ (qualOne n) δ) (passTau δ)).eval G.cut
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
  have heval : (highBranch (natDegree G) δ).eval G.cut =
      decode p₂ (fun v => (natDegree G v : ℝ)) (G.residual p₂) := by
    simp only [highBranch, Prog.eval_bind, Prog.eval_map, liftDTree_eval]
    rw [hrec]
    rfl
  rw [heval]
  exact decode_correct hn (fun v => (degree_eq_natDegree hG v).symm)
    (fun S hS => residual_cut_of_respects G p₂ hS)
    (fun S hS h2 h2c => hr₂ S hS h2 h2c (hr₁ S hS h2 h2c (respects_id S)))

/-- **Correctness.** On every simple graph with at least two vertices, the program returns the
minimum-cut value and exactly the minimum-cut shores. -/
theorem mainProg_correct {G : WeightedGraph V} (hG : Unweighted G) (hn : 2 ≤ Fintype.card V) :
    AllMinCuts.Correct G (Prog.eval G.cut (mainProg (V := V))) := by
  have h : (univ : Finset V).Nonempty :=
    univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega))
  simp only [mainProg, Prog.eval_bind, degreeProg_eval hG, dite_eq_left h]
  set v₀ := minVertex (natDegree G) h
  have hmin : ∀ v, natDegree G v₀ ≤ natDegree G v := minVertex_le _ h
  split_ifs with hlow
  · exact forestBranch_correct hG hn
  · exact highBranch_correct hG hn (not_lt.mp hlow) hmin ⟨v₀, rfl⟩

/-! ## Cost -/

theorem pinned_id : pinned (id : V → V) = ∅ := by
  ext v
  simp [pinned]

theorem pinnedLabels_id : pinnedLabels (id : V → V) = ∅ := by
  simp [pinnedLabels, pinned_id]

/-- A row is alone in its block, so its degree is boundary degree. -/
theorem rows_degree_sum (G : WeightedGraph V) (p : V → V) :
    ∑ v ∈ rowsOf p, G.degree v ≤ ∑ b, G.cut (fiber p b) := by
  rw [← boundary_degree_sum]
  calc ∑ v ∈ rowsOf p, G.degree v = ∑ v ∈ rowsOf p, incident G v (fiber p (p v))ᶜ := by
        refine sum_congr rfl fun v hv => ?_
        have hfib : fiber p (p v) = {v} := by
          ext u
          simp only [mem_fiber, mem_singleton]
          constructor
          · intro h
            by_contra hne
            exact (mem_filter.mp hv).2 (mem_filter.mpr ⟨mem_univ v, u, hne, h⟩)
          · rintro rfl; rfl
        rw [hfib]
        have h := incident_add_compl G v {v}
        have h0 : incident G v {v} = 0 := by simp [incident, G.diag]
        linarith
    _ ≤ ∑ v, incident G v (fiber p (p v))ᶜ :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => incident_nonneg G v _)

omit [Fintype V] [DecidableEq V] in
theorem sum_quota_le (rows : Finset V) {b : ℕ} (hb : 1 ≤ b) (d : V → ℕ) :
    ∑ v ∈ rows, 2 ^ quotaExp b (d v) ≤ rows.card + (∑ v ∈ rows, d v) / b := by
  have h1 : ∑ v ∈ rows, 2 ^ quotaExp b (d v) ≤ ∑ v ∈ rows, (1 + d v / b) :=
    sum_le_sum fun v _ => pow_quotaExp_le_add b (d v)
  have h2 : ∑ v ∈ rows, d v / b ≤ (∑ v ∈ rows, d v) / b := by
    rw [Nat.le_div_iff_mul_le hb, sum_mul]
    exact sum_le_sum fun v _ => Nat.div_mul_le_self _ _
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at h1
  omega

/-- **The final arithmetic.** -/
theorem high_arith {n r L m T k S₁ S₂ : ℕ} (hr : 1 ≤ r) (hL : 1 ≤ L) (hm : m + 1 ≤ 2 * L)
    (hrn : r ≤ n) (hn3 : n ≤ r ^ 3) (hT : T * r ≤ 4 * n)
    (hk : k * r ≤ 16 * n + r) (hS₁ : S₁ ≤ 2 * n * r) (hS₂ : S₂ ≤ 26657 * n * r) :
    n + ((T * (6 * (m + 1) ^ 2 + 3 * (m + 1)) + 3 * (m + 1) * S₁ +
        (T + 0) ^ 2 * (6 * (m + 1) ^ 2)) +
      (3 * n + ((T * (6 * (m + 1) ^ 2 + 3 * (m + 1)) + 3 * (m + 1) * S₂ +
        (T + k) ^ 2 * (6 * (m + 1) ^ 2)) +
      (3 * n + (n + (n + 2 * (784 * (1 + 8 * (r * L)) * n)) * (3 * (m + 1))))))) ≤
      10 ^ 6 * n * r * L ^ 2 := by
  set X := n * r * L ^ 2
  have hT4 : T ≤ 4 * n := le_trans (Nat.le_mul_of_pos_right T hr) hT
  have hsq0 := sq_add_le (k := 0) hr hrn hn3 hT (by omega)
  have hsqk := sq_add_le hr hrn hn3 hT hk
  have hm2 : (m + 1) ^ 2 ≤ 4 * L ^ 2 := by
    calc (m + 1) ^ 2 ≤ (2 * L) ^ 2 := Nat.pow_le_pow_left hm 2
      _ = 4 * L ^ 2 := by ring
  have hLL : L ≤ L ^ 2 := by nlinarith
  have hnX : n ≤ X := by
    have : 1 ≤ r * L ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc n = n * 1 := by ring
      _ ≤ n * (r * L ^ 2) := Nat.mul_le_mul_left _ this
      _ = X := by ring
  have hc : 6 * (m + 1) ^ 2 + 3 * (m + 1) ≤ 30 * L ^ 2 := by nlinarith
  have P1 : T * (6 * (m + 1) ^ 2 + 3 * (m + 1)) ≤ 120 * X := by
    calc T * (6 * (m + 1) ^ 2 + 3 * (m + 1)) ≤ (4 * n) * (30 * L ^ 2) := Nat.mul_le_mul hT4 hc
      _ = 120 * (n * L ^ 2) := by ring
      _ ≤ 120 * X := Nat.mul_le_mul_left _ (by
          calc n * L ^ 2 = n * 1 * L ^ 2 := by ring
            _ ≤ n * r * L ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr))
  have hrec : 3 * (m + 1) ≤ 6 * L ^ 2 := by nlinarith
  have P2 : 3 * (m + 1) * S₁ ≤ 12 * X := by
    calc 3 * (m + 1) * S₁ ≤ (6 * L ^ 2) * (2 * n * r) := Nat.mul_le_mul hrec hS₁
      _ = 12 * X := by ring
  have P3 : (T + 0) ^ 2 * (6 * (m + 1) ^ 2) ≤ 10584 * X := by
    calc (T + 0) ^ 2 * (6 * (m + 1) ^ 2) ≤ (441 * n * r) * (6 * (4 * L ^ 2)) :=
          Nat.mul_le_mul hsq0 (Nat.mul_le_mul_left _ hm2)
      _ = 10584 * X := by ring
  have P4 : 3 * (m + 1) * S₂ ≤ 159942 * X := by
    calc 3 * (m + 1) * S₂ ≤ (6 * L ^ 2) * (26657 * n * r) := Nat.mul_le_mul hrec hS₂
      _ = 159942 * X := by ring
  have P5 : (T + k) ^ 2 * (6 * (m + 1) ^ 2) ≤ 10584 * X := by
    calc (T + k) ^ 2 * (6 * (m + 1) ^ 2) ≤ (441 * n * r) * (6 * (4 * L ^ 2)) :=
          Nat.mul_le_mul hsqk (Nat.mul_le_mul_left _ hm2)
      _ = 10584 * X := by ring
  have hs1 : 1 ≤ r * L := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have P6 : (n + 2 * (784 * (1 + 8 * (r * L)) * n)) * (3 * (m + 1)) ≤ 84679 * X := by
    have h1 : n + 2 * (784 * (1 + 8 * (r * L)) * n) ≤ 14113 * (r * L) * n := by nlinarith
    have h2 : 3 * (m + 1) ≤ 6 * L := by omega
    calc (n + 2 * (784 * (1 + 8 * (r * L)) * n)) * (3 * (m + 1))
        ≤ (14113 * (r * L) * n) * (6 * L) := Nat.mul_le_mul h1 h2
      _ = 84678 * X := by ring
      _ ≤ 84679 * X := by omega
  rw [show 10 ^ 6 * n * r * L ^ 2 = 1000000 * X by ring]
  omega

theorem highBranch_cost {G : WeightedGraph V} (hG : Unweighted G)
    (hn : 2 ≤ Fintype.card V) {δ : ℕ} (hδ : max 32 (sParam (Fintype.card V)) ≤ δ)
    (hmin : ∀ v, δ ≤ natDegree G v) (hδv : ∃ v, natDegree G v = δ) :
    Fintype.card V + (highBranch (natDegree G) δ).cost G.cut ≤ budget (Fintype.card V) := by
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
  -- pass 1
  obtain ⟨hq₁, hc₁⟩ := routePass_spec hG (p := id) (b := bOne n) hs1 (le_max_right _ _) hsn hdegS
  set H₁ := (routePass id (bOne n) s (natDegree G)).eval G.cut
  obtain ⟨-, hb₁, hk₁⟩ := pass_spec hG (a := qualOne n) (by unfold qualOne; positivity) hq₁
    (by omega) hdegR hδmin
  set p₁ := (shaveProgram (passLeaves id H₁ (qualOne n) δ) (passTau δ)).eval G.cut
  -- pass 2
  obtain ⟨hq₂, hc₂⟩ := routePass_spec hG (p := p₁) (b := s) hs1 le_rfl hsn hdegS
  set H₂ := (routePass p₁ s s (natDegree G)).eval G.cut
  have hq₂' : Quality G p₁ H₂ (qualTwo n) := hq₂
  set p₂ := (shaveProgram (passLeaves p₁ H₂ (qualTwo n) δ) (passTau δ)).eval G.cut
  -- the quota sums
  have hS₁ : ∑ v ∈ rowsOf (id : V → V), 2 ^ quotaExp (bOne n) (natDegree G v) ≤ 2 * n * r := by
    have hb : 1 ≤ bOne n := le_trans hs1 (le_max_right _ _)
    refine (sum_quota_le _ hb _).trans ?_
    have hrows : (rowsOf (id : V → V)).card ≤ n := card_le_univ _
    have hdsum : ∑ v ∈ rowsOf (id : V → V), natDegree G v ≤ n * n :=
      (sum_le_sum fun v _ => (natDegree_le G v).trans (Nat.sub_le _ _)).trans
        (by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hrows)
    have hdiv : (∑ v ∈ rowsOf (id : V → V), natDegree G v) / bOne n ≤ n * r := by
      apply Nat.div_le_of_le_mul
      calc ∑ v ∈ rowsOf (id : V → V), natDegree G v ≤ n * n := hdsum
        _ ≤ n * r ^ 3 := Nat.mul_le_mul_left _ hn3
        _ = r ^ 2 * (n * r) := by ring
        _ ≤ bOne n * (n * r) := Nat.mul_le_mul_right _ (le_max_left _ _)
    have : n ≤ n * r := Nat.le_mul_of_pos_right n hr1
    have e2 : 2 * n * r = n * r + n * r := by ring
    omega
  have hS₂ : ∑ v ∈ rowsOf p₁, 2 ^ quotaExp s (natDegree G v) ≤ 26657 * n * r := by
    refine (sum_quota_le _ hs1 _).trans ?_
    have hrows : (rowsOf p₁).card ≤ n := card_le_univ _
    have hreal : ((∑ v ∈ rowsOf p₁, natDegree G v : ℕ) : ℝ) ≤
        1568 * (1 + 8 * (bOne n : ℝ)) * n := by
      push_cast
      have h1 := rows_degree_sum G p₁
      simp only [degree_eq_natDegree hG] at h1
      unfold qualOne at hb₁
      linarith
    have hnat : ∑ v ∈ rowsOf p₁, natDegree G v ≤ 1568 * (1 + 8 * bOne n) * n := by
      exact_mod_cast hreal
    have hbOne : 1 + 8 * bOne n ≤ 17 * r * s := by
      have hrs : r ≤ s := Nat.le_mul_of_pos_right r hL1
      have h1 : bOne n ≤ r ^ 2 + s := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      have h2 : r ^ 2 ≤ r * s := by rw [sq]; exact Nat.mul_le_mul_left _ hrs
      have h3 : s ≤ r * s := Nat.le_mul_of_pos_left s hr1
      have h4 : 1 ≤ r * s := Nat.one_le_iff_ne_zero.mpr (by positivity)
      nlinarith
    have hdiv : (∑ v ∈ rowsOf p₁, natDegree G v) / s ≤ 26656 * n * r := by
      apply Nat.div_le_of_le_mul
      calc ∑ v ∈ rowsOf p₁, natDegree G v ≤ 1568 * (1 + 8 * bOne n) * n := hnat
        _ ≤ 1568 * (17 * r * s) * n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbOne)
        _ = s * (26656 * n * r) := by ring
    have : n ≤ n * r := Nat.le_mul_of_pos_right n hr1
    have e2 : 26657 * n * r = n * r + 26656 * n * r := by ring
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
  have hsh₁ := shaveProgram_cost (passLeaves id H₁ (qualOne n) δ) (passTau δ) G.cut
  have hsh₂ := shaveProgram_cost (passLeaves p₁ H₂ (qualTwo n) δ) (passTau δ) G.cut
  have hrc := recoverCapped_cost p₂ (recoveryCap n) G.cut
  have hcost : (highBranch (natDegree G) δ).cost G.cut =
      (routePass id (bOne n) s (natDegree G)).cost G.cut +
        ((shaveProgram (passLeaves id H₁ (qualOne n) δ) (passTau δ)).cost G.cut +
        ((routePass p₁ s s (natDegree G)).cost G.cut +
        ((shaveProgram (passLeaves p₁ H₂ (qualTwo n) δ) (passTau δ)).cost G.cut +
          (recoverCapped p₂ (recoveryCap n)).cost G.cut))) := by
    simp only [highBranch, Prog.cost_bind, Prog.cost_map, liftDTree_cost, liftDTree_eval]
    rfl
  rw [hcost]
  rw [pinnedLabels_id, card_empty] at hc₁
  have hc₁' : (routePass id (bOne n) s (natDegree G)).cost G.cut ≤
      T * (6 * (m + 1) ^ 2 + 3 * (m + 1)) +
        3 * (m + 1) * ∑ v ∈ rowsOf (id : V → V), 2 ^ quotaExp (bOne n) (natDegree G v) +
        (T + 0) ^ 2 * (6 * (m + 1) ^ 2) := hc₁
  have hc₂' : (routePass p₁ s s (natDegree G)).cost G.cut ≤
      T * (6 * (m + 1) ^ 2 + 3 * (m + 1)) +
        3 * (m + 1) * ∑ v ∈ rowsOf p₁, 2 ^ quotaExp s (natDegree G v) +
        (T + (pinnedLabels p₁).card) ^ 2 * (6 * (m + 1) ^ 2) := hc₂
  have hrc' : (recoverCapped p₂ (recoveryCap n)).cost G.cut ≤
      n + (n + 2 * (784 * (1 + 8 * (r * L)) * n)) * (3 * (m + 1)) :=
    le_of_le_of_eq hrc (by unfold recoveryBudget recoveryCap sParam; ring)
  have hsh₁' : (shaveProgram (passLeaves id H₁ (qualOne n) δ) (passTau δ)).cost G.cut ≤ 3 * n :=
    hsh₁
  have hsh₂' : (shaveProgram (passLeaves p₁ H₂ (qualTwo n) δ) (passTau δ)).cost G.cut ≤ 3 * n :=
    hsh₂
  have hfin := high_arith hr1 hL1 hm hrn hn3 hT hk hS₁ hS₂
  have hbud : budget n = 10 ^ 6 * n * r * L ^ 2 := rfl
  rw [hbud]
  clear_value n s r L m T
  omega

theorem forestBranch_cost (δ : ℕ) (hn : 2 ≤ Fintype.card V)
    (hδ : δ < max 32 (sParam (Fintype.card V))) (read : Finset V → ℝ) :
    Fintype.card V + (forestBranch (V := V) δ).cost read ≤ budget (Fintype.card V) := by
  set n := Fintype.card V
  set r := cubeRoot n
  set L := logL n
  set m := searchDepth V
  have hr1 : 1 ≤ r := one_le_cubeRoot (by omega)
  have hL1 : 1 ≤ L := one_le_logL (by omega)
  have hm : m + 1 ≤ 2 * L := searchDepth_succ_le V (by omega)
  have hc : (forestBranch (V := V) δ).cost read ≤ (δ + 1) * (12 * n * (m + 1)) := by
    simp only [forestBranch, Prog.cost_map]
    exact liftDTree_cost_le _ _
  have hδ1 : δ + 1 ≤ 32 + r * L := by
    have : max 32 (sParam n) ≤ 32 + r * L := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    omega
  set X := n * r * L ^ 2
  have hnX : n ≤ X := by
    have : 1 ≤ r * L ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc n = n * 1 := by ring
      _ ≤ n * (r * L ^ 2) := Nat.mul_le_mul_left _ this
      _ = X := by ring
  have hnL : n * L ≤ X := by
    calc n * L = n * 1 * L := by ring
      _ ≤ n * r * (L * L) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hr1) (Nat.le_mul_of_pos_left L hL1)
      _ = X := by ring
  have hb : (δ + 1) * (12 * n * (m + 1)) ≤ 768 * (n * L) + 24 * X := by
    calc (δ + 1) * (12 * n * (m + 1)) ≤ (32 + r * L) * (12 * n * (2 * L)) :=
          Nat.mul_le_mul hδ1 (Nat.mul_le_mul_left _ hm)
      _ = 768 * (n * L) + 24 * X := by ring
  have hbud : budget n = 1000000 * X := by
    show budgetConst * n * r * L ^ 2 = _
    unfold budgetConst; ring
  rw [hbud]
  omega

theorem mainProg_cost {G : WeightedGraph V} (hG : Unweighted G) (hn : 2 ≤ Fintype.card V) :
    Prog.cost G.cut (mainProg (V := V)) ≤ budget (Fintype.card V) := by
  have h : (univ : Finset V).Nonempty :=
    univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega))
  simp only [mainProg, Prog.cost_bind, degreeProg_cost, degreeProg_eval hG, dite_eq_left h]
  set v₀ := minVertex (natDegree G) h
  have hmin : ∀ v, natDegree G v₀ ≤ natDegree G v := minVertex_le _ h
  split_ifs with hlow
  · exact forestBranch_cost _ hn hlow G.cut
  · exact highBranch_cost hG hn (not_lt.mp hlow) hmin ⟨v₀, rfl⟩

/-! ## The public decision tree -/

/-- **The program.** One public decision tree on `Fin n`, fixed before the graph, with budget
index `budget n`. -/
def program (n : ℕ) : DTree (Finset (Fin n)) ℝ (Option (AllMinCuts.Output (Fin n))) (budget n) :=
  (mainProg (V := Fin n)).toDTree (budget n)

/-- **Correctness of the program.** On every simple graph with at least two vertices, the tree
completes with the minimum-cut value and exactly the minimum-cut shores. -/
theorem program_correct (n : ℕ) (hn : 2 ≤ n) (G : WeightedGraph (Fin n))
    (hG : AllPairsAudit.Unweighted G) :
    ∃ out, (program n).eval G.cut = some out ∧ AllMinCuts.Correct G out := by
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hcost := mainProg_cost (V := Fin n) hG (by rw [hcard]; exact hn)
  rw [hcard] at hcost
  exact ⟨_, Prog.toDTree_eval G.cut _ _ hcost, mainProg_correct hG (by rw [hcard]; exact hn)⟩

/-- The cap holds on every answer function. -/
theorem program_cost (n : ℕ) (read : Finset (Fin n) → ℝ) : (program n).cost read ≤ budget n :=
  DTree.cost_le _ read

/-- **All global minimum cuts of a simple graph in `O(n^{4/3} log² n)` deterministic cut
queries.** -/
theorem deterministic_all_mincuts_four_thirds :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ q : ℕ, (q : ℝ) ≤ C * (n : ℝ) ^ (4 / 3 : ℝ) *
          (Nat.clog 2 (2 * n) : ℝ) ^ 2 ∧
        ∃ D : DTree (Finset (Fin n)) ℝ (Option (AllMinCuts.Output (Fin n))) q,
          (∀ read, D.cost read ≤ q) ∧
          ∀ G : WeightedGraph (Fin n), AllPairsAudit.Unweighted G →
            ∃ out, D.eval G.cut = some out ∧ AllMinCuts.Correct G out :=
  ⟨2 * budgetConst, by unfold budgetConst; positivity, fun n hn =>
    ⟨budget n, budget_le_real (by omega), program n, program_cost n,
      fun G hG => program_correct n hn G hG⟩⟩

/-- The plan's target proposition. -/
def FourThirdsTarget : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    ∃ q : ℕ, (q : ℝ) ≤ C * (n : ℝ) ^ (4 / 3 : ℝ) *
        (Nat.clog 2 (2 * n) : ℝ) ^ 2 ∧
      ∃ D : DTree (Finset (Fin n)) ℝ (Option (AllMinCuts.Output (Fin n))) q,
        (∀ read, D.cost read ≤ q) ∧
        ∀ G : WeightedGraph (Fin n), AllPairsAudit.Unweighted G →
          ∃ out, D.eval G.cut = some out ∧ AllMinCuts.Correct G out

theorem fourThirdsTarget : FourThirdsTarget := deterministic_all_mincuts_four_thirds

/-! ## The single-shore corollary -/

/-- One shore of a family, with the family's value, chosen offline. -/
def pickShore (out : AllMinCuts.Output V) : Option (AllPairs.STAnswer V) :=
  if h : out.cuts.Nonempty then some ⟨Classical.choose h, out.value⟩ else none

theorem pickShore_spec {G : WeightedGraph V} (hn : 2 ≤ Fintype.card V) {out : AllMinCuts.Output V}
    (h : AllMinCuts.Correct G out) :
    ∃ a, pickShore out = some a ∧ IsMinCut G a.shore ∧ a.value = G.cut a.shore := by
  have hne := h.nonempty hn
  have hmem := Classical.choose_spec hne
  refine ⟨⟨Classical.choose hne, out.value⟩, by simp [pickShore, hne], (h.2 _).mp hmem, ?_⟩
  exact (h.cut_eq hmem).symm

/-- The single-shore tree: the public tree followed by an offline choice of one shore. -/
def shoreProgram (n : ℕ) :
    DTree (Finset (Fin n)) ℝ (Option (AllPairs.STAnswer (Fin n))) (budget n) :=
  (program n).map fun o => o.bind pickShore

/-- **A global minimum cut of a simple graph and its exact value in `O(n^{4/3} log² n)`
deterministic cut queries.** -/
theorem deterministic_mincut_four_thirds :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ q : ℕ, (q : ℝ) ≤ C * (n : ℝ) ^ (4 / 3 : ℝ) *
          (Nat.clog 2 (2 * n) : ℝ) ^ 2 ∧
        ∃ D : DTree (Finset (Fin n)) ℝ (Option (AllPairs.STAnswer (Fin n))) q,
          (∀ read, D.cost read ≤ q) ∧
          ∀ G : WeightedGraph (Fin n), AllPairsAudit.Unweighted G →
            ∃ out, D.eval G.cut = some out ∧ IsMinCut G out.shore ∧
              out.value = G.cut out.shore := by
  refine ⟨2 * budgetConst, by unfold budgetConst; positivity, fun n hn =>
    ⟨budget n, budget_le_real (by omega), shoreProgram n, fun read => DTree.cost_le _ read,
      fun G hG => ?_⟩⟩
  obtain ⟨out, hout, hcorr⟩ := program_correct n hn G hG
  obtain ⟨a, ha, hmin, hval⟩ := pickShore_spec (by simpa using hn) hcorr
  refine ⟨a, ?_, hmin, hval⟩
  simp [shoreProgram, hout, ha]

end

end CutQueryComplexity.UnitGlobalMinCut
