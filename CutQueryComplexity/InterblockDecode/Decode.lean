import CutQueryComplexity.InterblockDecode.Separating
import CutQueryComplexity.Primitive.Learn
import CutQueryComplexity.Primitive.Residual

/-! # Decoding an interblock graph ([LS] Lemma 2)

Milestone M2, step 4 of `docs/RANDOMIZED_GOMORY_HU_PLAN.md`. The block map `p : V → B` and the
candidate family `ℱ` are public. Every candidate is a 0/1 graph with no edge inside a block, and
`log |ℱ| ≤ β`. One deterministic cut-query tree (`decoder`) does the following.

1. **Tests.** Ask the separating list `testList` of `exists_separating`, chosen by classical
   choice from `p`, `ℱ` and `β` only. Each test `e(U, Z)` costs three cut queries
   (`crossQuery`). `U` is red and `Z` is blue, so the answer is the same on `G` and on its
   interblock graph `G.residual p` (`cross_residual`).
2. **Candidate.** Take the first candidate consistent with the answers (`candidate`).
3. **Certificate.** For every vertex `v`, ask the edges from `v` to the other blocks and to the
   candidate's neighbors of `v`, and compare both with the candidate's degree (`certify`). On a
   simple graph the checks pass exactly for the true interblock graph (`certify_sound`,
   `certify_complete`).

`decoder_spec`: on every simple graph `G` the output is `none` or `some (G.residual p)`, and it is
`some (G.residual p)` whenever `G.residual p ∈ ℱ`. Edges inside blocks are arbitrary.
`interblock_decode`: the tree makes at most `2^14 (n^{5/4} + β / log 2n)` queries.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CutQueryComplexity.InterblockDecode

open Finset
noncomputable section

section Program

variable {V β : Type} [Fintype V] [DecidableEq V] [DecidableEq β]

/-! ## Parameters -/

/-- The required number of good tests per difference:
`g = 25 s n + 5 + ⌈512 (2b + 2) / log 2n⌉`. -/
def goodCount (n : ℕ) (b : ℝ) : ℕ :=
  25 * cutoff n * n + 5 + ⌈512 * (2 * b + 2) / Real.log (2 * n)⌉₊

/-- The number of rounds through the colorings, `⌈3g / 2^k⌉`: the `L` of `Separating.lean`, written
`r` in the plan, where `L` denotes `log (2n)`. -/
def rounds (n : ℕ) (b : ℝ) : ℕ := (3 * goodCount n b + 2 ^ bitCount n - 1) / 2 ^ bitCount n

theorem three_mul_goodCount_le (n : ℕ) (b : ℝ) :
    3 * goodCount n b ≤ rounds n b * 2 ^ bitCount n := by
  have hd : 0 < 2 ^ bitCount n := by positivity
  set D := 2 ^ bitCount n
  set X := 3 * goodCount n b + D - 1
  have h1 := Nat.div_add_mod X D
  have h2 := Nat.mod_lt X hd
  have h3 : X / D * D = D * (X / D) := Nat.mul_comm _ _
  show 3 * goodCount n b ≤ X / D * D
  omega

theorem rounds_mul_le (n : ℕ) (b : ℝ) :
    rounds n b * 2 ^ bitCount n ≤ 3 * goodCount n b + 2 ^ bitCount n := by
  have hd : 0 < 2 ^ bitCount n := by positivity
  set D := 2 ^ bitCount n
  set X := 3 * goodCount n b + D - 1
  have h1 := Nat.div_add_mod X D
  have h3 : X / D * D = D * (X / D) := Nat.mul_comm _ _
  show X / D * D ≤ 3 * goodCount n b + D
  omega

/-! ## The public tests -/

open Classical in
/-- The separating list, fixed by classical choice from `p`, `ℱ` and `b`. -/
def testList (p : V → β) (ℱ : Finset (WeightedGraph V)) (b : ℝ) :
    TestIdx V (rounds (Fintype.card V) b) → Finset V × Finset V :=
  if h : ∃ ω ∈ space p (rounds (Fintype.card V) b), SeparatesAll ℱ ω then Classical.choose h
  else fun _ => (∅, ∅)

theorem testList_mem (p : V → β) (ℱ : Finset (WeightedGraph V)) (b : ℝ) :
    testList p ℱ b ∈ space p (rounds (Fintype.card V) b) := by
  unfold testList
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · refine Fintype.mem_piFinset.mpr fun j => ?_
    exact mem_product.mpr ⟨empty_mem_powerset _, empty_mem_powerset _⟩

theorem testList_separates (p : V → β) (ℱ : Finset (WeightedGraph V)) (b : ℝ)
    (hn : 2 ≤ Fintype.card V)
    (hℱ : ∀ F ∈ ℱ, AllPairsAudit.Unweighted F ∧ ∀ u v, p u = p v → F.w u v = 0)
    (hb : Real.log ℱ.card ≤ b) : SeparatesAll ℱ (testList p ℱ b) := by
  set n := Fintype.card V
  have hex : ∃ ω ∈ space p (rounds n b), SeparatesAll ℱ ω := by
    refine exists_separating p ℱ b hn hℱ hb (rounds n b) (goodCount n b)
      (three_mul_goodCount_le n b) ?_ ?_
    · show 25 * cutoff n * n + 5 ≤ goodCount n b
      unfold goodCount; omega
    have hlog : 0 < Real.log (2 * n) := Real.log_pos (by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith)
    have hc := Nat.le_ceil (512 * (2 * b + 2) / Real.log (2 * n))
    have hg : (⌈512 * (2 * b + 2) / Real.log (2 * n)⌉₊ : ℝ) ≤ goodCount n b := by
      unfold goodCount; push_cast; linarith [(by positivity : (0 : ℝ) ≤ 25 * cutoff n * n + 5)]
    have := (div_le_iff₀ hlog).mp (hc.trans hg)
    linarith
  unfold testList
  split_ifs with h
  · exact (Classical.choose_spec h).2
  · exact absurd hex h

/-- An answer of a test is the same on a graph and on its interblock graph. -/
theorem cross_residual (p : V → β) {x : Coloring V} {t : Finset V × Finset V}
    (ht : t ∈ tests p x) (G : WeightedGraph V) :
    (G.residual p).cross t.1 t.2 = G.cross t.1 t.2 := by
  unfold WeightedGraph.cross
  refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
  change (if p u = p v then 0 else G.w u v) = G.w u v
  rw [ite_eq_right (block_ne_of_mem_tests ht hu hv)]

/-! ## The program -/

/-- Ask every test of a list: three cut queries each. -/
def rectTree {J : Type} [Fintype J] [DecidableEq J] (ω : J → Finset V × Finset V) :
    DTree (Finset V) ℝ (J → ℝ) (Fintype.card J * 3) :=
  (DTree.queryAll (I := J) id fun _ => (0 : ℝ)).substitute fun j => crossQuery (ω j).1 (ω j).2

theorem rectTree_eval {J : Type} [Fintype J] [DecidableEq J] (ω : J → Finset V × Finset V)
    (hω : ∀ j, Disjoint (ω j).1 (ω j).2) (G : WeightedGraph V) :
    (rectTree ω).eval G.cut = fun j => G.cross (ω j).1 (ω j).2 := by
  rw [rectTree, DTree.eval_substitute, DTree.eval, DTree.queryAll_run]
  funext j
  exact crossQuery_eval G (hω j)

/-- The first candidate consistent with the answers. -/
def candidate {J : Type} [Fintype J] (ℱ : Finset (WeightedGraph V)) (ω : J → Finset V × Finset V)
    (ans : J → ℝ) : Option (WeightedGraph V) :=
  (ℱ.filter fun F => ∀ j, F.cross (ω j).1 (ω j).2 = ans j).toList.head?

theorem candidate_mem {J : Type} [Fintype J] {ℱ : Finset (WeightedGraph V)}
    {ω : J → Finset V × Finset V} {ans : J → ℝ} {F : WeightedGraph V}
    (h : candidate ℱ ω ans = some F) : F ∈ ℱ :=
  (mem_filter.mp (mem_toList.mp (List.mem_of_head? h))).1

theorem candidate_eq {J : Type} [Fintype J] {ℱ : Finset (WeightedGraph V)}
    {ω : J → Finset V × Finset V} (hsep : SeparatesAll ℱ ω) {F : WeightedGraph V} (hF : F ∈ ℱ) :
    candidate ℱ ω (fun j => F.cross (ω j).1 (ω j).2) = some F := by
  have hc : (ℱ.filter fun F' => ∀ j, F'.cross (ω j).1 (ω j).2 = F.cross (ω j).1 (ω j).2) =
      {F} := by
    ext F'
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hF', he⟩
      by_contra hne
      obtain ⟨j, hj⟩ := hsep F' hF' F hF hne
      exact hj (he j)
    · rintro rfl
      exact ⟨hF, fun _ => rfl⟩
  simp only [candidate, hc, toList_singleton, List.head?_cons]

/-- The vertices outside the block of `v`. -/
def outside (p : V → β) (v : V) : Finset V := univ.filter fun u => p u ≠ p v

/-- The candidate's neighbors of `v`. -/
def nbrs (F : WeightedGraph V) (v : V) : Finset V := univ.filter fun u => F.w v u = 1

/-- The two certificate queries of a vertex. -/
def certQuery (p : V → β) (F : WeightedGraph V) : V ⊕ V → DTree (Finset V) ℝ ℝ 3
  | .inl v => crossQuery {v} (outside p v)
  | .inr v => crossQuery {v} (nbrs F v)

/-- The certificate checks: both counts of every vertex equal the candidate's degree. -/
def CertPasses (F : WeightedGraph V) (ans : V ⊕ V → ℝ) : Prop :=
  ∀ v, ans (.inl v) = F.degree v ∧ ans (.inr v) = F.degree v

/-- Certify a candidate with `2n` rectangle counts. -/
def certify (p : V → β) (F : WeightedGraph V) :
    DTree (Finset V) ℝ (Option (WeightedGraph V)) (Fintype.card (V ⊕ V) * 3) :=
  ((DTree.queryAll (I := V ⊕ V) id fun _ => (0 : ℝ)).substitute (certQuery p F)).map fun ans =>
    open Classical in if CertPasses F ans then some F else none

/-- The answers of the certificate. -/
def certAnswers (p : V → β) (F G : WeightedGraph V) : V ⊕ V → ℝ
  | .inl v => G.cross {v} (outside p v)
  | .inr v => G.cross {v} (nbrs F v)

theorem certify_eval (p : V → β) (F G : WeightedGraph V) :
    (certify p F).eval G.cut =
      open Classical in if CertPasses F (certAnswers p F G) then some F else none := by
  rw [certify, DTree.eval_map, DTree.eval_substitute, DTree.eval, DTree.queryAll_run]
  have h : (fun i : V ⊕ V => (certQuery p F i).eval G.cut) = certAnswers p F G := by
    funext i
    rcases i with v | v
    · refine crossQuery_eval G (disjoint_singleton_left.mpr ?_)
      simp [outside]
    · refine crossQuery_eval G (disjoint_singleton_left.mpr ?_)
      simp [nbrs, F.diag]
  simp only [id]
  classical
  exact if_congr (by rw [h]) rfl rfl

theorem cross_singleton (G : WeightedGraph V) (v : V) (S : Finset V) :
    G.cross {v} S = ∑ u ∈ S, G.w v u := by
  rw [WeightedGraph.cross, sum_singleton]

theorem degree_eq_card_nbrs {F : WeightedGraph V} (hF : AllPairsAudit.Unweighted F) (v : V) :
    F.degree v = (nbrs F v).card := by
  rw [WeightedGraph.degree, nbrs, card_filter]
  push_cast
  refine sum_congr rfl fun u _ => ?_
  rcases hF v u with h | h <;> simp [h]

/-- Passing checks identify the interblock graph of a simple graph. -/
theorem certify_sound (p : V → β) {F G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G)
    (hF : AllPairsAudit.Unweighted F) (hFb : ∀ u v, p u = p v → F.w u v = 0)
    (h : CertPasses F (certAnswers p F G)) : F = G.residual p := by
  have hone : ∀ v u, u ∈ nbrs F v → G.w v u = 1 := by
    intro v u hu
    have h2 := (h v).2
    simp only [certAnswers, cross_singleton, degree_eq_card_nbrs hF] at h2
    have hsum : ∑ u ∈ nbrs F v, (1 - G.w v u) = 0 := by
      rw [sum_sub_distrib, h2]; simp
    have hle : ∀ u, G.w v u ≤ 1 := fun u => by rcases hG v u with h | h <;> simp [h]
    have := (sum_eq_zero_iff_of_nonneg fun u _ => sub_nonneg.mpr (hle u)).mp hsum u hu
    linarith
  have hsub : ∀ v, nbrs F v ⊆ outside p v := by
    intro v u hu
    simp only [nbrs, mem_filter, mem_univ, true_and] at hu
    simp only [outside, mem_filter, mem_univ, true_and]
    intro hp
    rw [hFb v u hp.symm] at hu
    norm_num at hu
  have hzero : ∀ v u, u ∈ outside p v → u ∉ nbrs F v → G.w v u = 0 := by
    intro v u hu hn
    have h1 := (h v).1
    have h2 := (h v).2
    simp only [certAnswers, cross_singleton] at h1 h2
    have hsplit := sum_sdiff (f := fun u => G.w v u) (hsub v)
    have hrest : ∑ u ∈ outside p v \ nbrs F v, G.w v u = 0 := by linarith
    exact (sum_eq_zero_iff_of_nonneg fun u _ => G.nonneg v u).mp hrest u
      (mem_sdiff.mpr ⟨hu, hn⟩)
  ext v u
  change F.w v u = if p v = p u then 0 else G.w v u
  split_ifs with hp
  · exact hFb v u hp
  · have hu : u ∈ outside p v := by
      simp only [outside, mem_filter, mem_univ, true_and]; exact Ne.symm hp
    by_cases hn : u ∈ nbrs F v
    · rw [hone v u hn]
      simpa [nbrs] using hn
    · rw [hzero v u hu hn]
      simp only [nbrs, mem_filter, mem_univ, true_and] at hn
      rcases hF v u with h' | h'
      · exact h'
      · exact absurd h' hn

theorem residual_unweighted (p : V → β) {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G) :
    AllPairsAudit.Unweighted (G.residual p) := by
  intro u v
  change (if p u = p v then 0 else G.w u v) = 0 ∨ (if p u = p v then 0 else G.w u v) = 1
  split_ifs
  · exact Or.inl rfl
  · exact hG u v

/-- The true interblock graph passes the checks. -/
theorem certify_complete (p : V → β) {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G) :
    CertPasses (G.residual p) (certAnswers p (G.residual p) G) := by
  intro v
  have hres : ∀ u, (G.residual p).w v u = if p v = p u then 0 else G.w v u := fun u => rfl
  constructor
  · simp only [certAnswers, cross_singleton, WeightedGraph.degree, hres, outside]
    rw [sum_filter]
    refine sum_congr rfl fun u _ => ?_
    by_cases hp : p v = p u
    · simp [hp]
    · simp [hp, Ne.symm hp]
  · simp only [certAnswers, cross_singleton]
    rw [degree_eq_card_nbrs (residual_unweighted p hG), card_eq_sum_ones]
    push_cast
    refine sum_congr rfl fun u hu => ?_
    simp only [nbrs, mem_filter, mem_univ, true_and, hres] at hu
    split_ifs at hu with hp
    · norm_num at hu
    · exact hu

/-- [LS] Lemma 2: the decoder. -/
def decoder (p : V → β) (ℱ : Finset (WeightedGraph V)) (b : ℝ) :
    DTree (Finset V) ℝ (Option (WeightedGraph V))
      (Fintype.card (TestIdx V (rounds (Fintype.card V) b)) * 3 + Fintype.card (V ⊕ V) * 3) :=
  (rectTree (testList p ℱ b)).bind fun ans =>
    (candidate ℱ (testList p ℱ b) ans).elim (DTree.pure none) (certify p)

theorem decoder_eval (p : V → β) (ℱ : Finset (WeightedGraph V)) (b : ℝ) (G : WeightedGraph V) :
    (decoder p ℱ b).eval G.cut =
      ((candidate ℱ (testList p ℱ b) fun j =>
        G.cross (testList p ℱ b j).1 (testList p ℱ b j).2).elim (DTree.pure none)
          (certify p)).eval G.cut := by
  rw [decoder, DTree.eval_bind, rectTree_eval]
  intro j
  exact disjoint_of_mem_tests (Fintype.mem_piFinset.mp (testList_mem p ℱ b) j)

/-- Correctness: `none` or the true interblock graph, and the latter on every member of `ℱ`. -/
theorem decoder_spec (p : V → β) (ℱ : Finset (WeightedGraph V)) (b : ℝ)
    (hn : 2 ≤ Fintype.card V)
    (hℱ : ∀ F ∈ ℱ, AllPairsAudit.Unweighted F ∧ ∀ u v, p u = p v → F.w u v = 0)
    (hb : Real.log ℱ.card ≤ b) (G : WeightedGraph V) (hG : AllPairsAudit.Unweighted G) :
    ((decoder p ℱ b).eval G.cut = none ∨ (decoder p ℱ b).eval G.cut = some (G.residual p)) ∧
      (G.residual p ∈ ℱ → (decoder p ℱ b).eval G.cut = some (G.residual p)) := by
  classical
  constructor
  · rw [decoder_eval]
    rcases hc : candidate ℱ (testList p ℱ b) (fun j =>
        G.cross (testList p ℱ b j).1 (testList p ℱ b j).2) with _ | F
    · exact Or.inl (by simp)
    · have hF := hℱ F (candidate_mem hc)
      simp only [Option.elim, certify_eval]
      split_ifs with hpass
      · exact Or.inr (by rw [certify_sound p hG hF.1 hF.2 hpass])
      · exact Or.inl rfl
  · intro hmem
    rw [decoder_eval]
    have hans : (fun j => G.cross (testList p ℱ b j).1 (testList p ℱ b j).2) =
        fun j => (G.residual p).cross (testList p ℱ b j).1 (testList p ℱ b j).2 := by
      funext j
      exact (cross_residual p (Fintype.mem_piFinset.mp (testList_mem p ℱ b) j) G).symm
    rw [hans, candidate_eq (testList_separates p ℱ b hn hℱ hb) hmem]
    simp only [Option.elim, certify_eval]
    rw [ite_eq_left (certify_complete p hG)]

end Program

/-! ## The query bound -/

theorem one_le_log_two_mul {n : ℕ} (hn : 2 ≤ n) : 1 ≤ Real.log (2 * n) := by
  have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2); norm_num at this ⊢
    linarith
  have h4 : Real.log 4 ≤ Real.log (2 * n) := by
    apply Real.log_le_log (by norm_num)
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  linarith

theorem cutoff_mul_le (n : ℕ) :
    ((cutoff n * n : ℕ) : ℝ) ≤ (n : ℝ) ^ (5 / 4 : ℝ) + n := by
  set r := Nat.sqrt (Nat.sqrt n)
  have hr4 : r ^ 4 ≤ n := by
    have h1 : r ^ 2 ≤ Nat.sqrt n := Nat.sqrt_le' _
    have h2 : Nat.sqrt n ^ 2 ≤ n := Nat.sqrt_le' _
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ ≤ Nat.sqrt n ^ 2 := Nat.pow_le_pow_left h1 2
      _ ≤ n := h2
  have hr : (r : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h : ((r : ℝ) ^ 4) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hr4) (by norm_num)
    have h' : ((r : ℝ) ^ 4) ^ (1 / 4 : ℝ) = r := by
      rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    rw [h'] at h
    exact h
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hpos
  have h54 : (n : ℝ) ^ (5 / 4 : ℝ) = n * (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add hn0, Real.rpow_one]
  rw [h54, cutoff]
  push_cast
  nlinarith

theorem decoder_budget_le (n : ℕ) (hn : 2 ≤ n) (b : ℝ) (hb : 0 ≤ b) :
    (((rounds n b * 2 ^ bitCount n) * 3 + (n + n) * 3 : ℕ) : ℝ) ≤
      2 ^ 14 * ((n : ℝ) ^ (5 / 4 : ℝ) + b / Real.log (2 * n)) := by
  have hlog := one_le_log_two_mul hn
  have hlogpos : 0 < Real.log (2 * n) := by linarith
  have hk : 2 ^ bitCount n < 2 * n := two_pow_bitCount_lt hn
  have hL := rounds_mul_le n b
  have hq : (rounds n b * 2 ^ bitCount n) * 3 + (n + n) * 3 ≤ 9 * goodCount n b + 12 * n := by
    omega
  set x := 512 * (2 * b + 2) / Real.log (2 * n)
  have hx0 : 0 ≤ x := by positivity
  have hcx : (⌈x⌉₊ : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx0).le
  have hx : x ≤ 1024 * (b / Real.log (2 * n)) + 1024 := by
    have : x = 1024 * (b / Real.log (2 * n)) + 1024 / Real.log (2 * n) := by
      simp only [x]; field_simp; ring
    rw [this]
    have : 1024 / Real.log (2 * n) ≤ 1024 := by
      rw [div_le_iff₀ hlogpos]; nlinarith
    linarith
  have hcut := cutoff_mul_le n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
  have hn54 : (n : ℝ) ≤ (n : ℝ) ^ (5 / 4 : ℝ) := by
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hbl : 0 ≤ b / Real.log (2 * n) := by positivity
  have hg : (goodCount n b : ℝ) ≤ 25 * ((n : ℝ) ^ (5 / 4 : ℝ) + n) + 5 + (x + 1) := by
    unfold goodCount
    push_cast
    have : ((cutoff n : ℝ) * n) ≤ (n : ℝ) ^ (5 / 4 : ℝ) + n := by exact_mod_cast hcut
    linarith
  have hq' : (((rounds n b * 2 ^ bitCount n) * 3 + (n + n) * 3 : ℕ) : ℝ) ≤
      9 * (goodCount n b : ℝ) + 12 * n := by exact_mod_cast hq
  nlinarith

/-- **[LS] Lemma 2.** For every block map `p` on `n ≥ 2` vertices and every family `ℱ` of 0/1
graphs without edges inside blocks, with `log |ℱ| ≤ β`, one deterministic tree of at most
`K (n^{5/4} + β / log 2n)` cut queries returns, on every simple graph `G`, either `none` or the
interblock graph `G.residual p`, and the latter whenever `G.residual p ∈ ℱ`. -/
theorem interblock_decode :
    ∃ K : ℝ, 0 < K ∧ ∀ (V B : Type) [Fintype V] [DecidableEq V] [DecidableEq B] (p : V → B)
      (ℱ : Finset (WeightedGraph V)) (β : ℝ), 2 ≤ Fintype.card V →
      (∀ F ∈ ℱ, AllPairsAudit.Unweighted F ∧ ∀ u v, p u = p v → F.w u v = 0) →
      Real.log ℱ.card ≤ β →
      ∃ q : ℕ, (q : ℝ) ≤ K * ((Fintype.card V : ℝ) ^ (5 / 4 : ℝ) +
          β / Real.log (2 * Fintype.card V)) ∧
        ∃ T : DTree (Finset V) ℝ (Option (WeightedGraph V)) q,
          ∀ G : WeightedGraph V, AllPairsAudit.Unweighted G →
            (T.eval G.cut = none ∨ T.eval G.cut = some (G.residual p)) ∧
            (G.residual p ∈ ℱ → T.eval G.cut = some (G.residual p)) := by
  refine ⟨2 ^ 14, by norm_num, ?_⟩
  intro V B _ _ _ p ℱ β hn hℱ hβ
  have hβ0 : 0 ≤ β := (Real.log_natCast_nonneg _).trans hβ
  refine ⟨_, ?_, decoder p ℱ β, decoder_spec p ℱ β hn hℱ hβ⟩
  have hcard : Fintype.card (TestIdx V (rounds (Fintype.card V) β)) * 3 +
      Fintype.card (V ⊕ V) * 3 =
      (rounds (Fintype.card V) β * 2 ^ bitCount (Fintype.card V)) * 3 +
        (Fintype.card V + Fintype.card V) * 3 := by
    simp [TestIdx, Coloring, Fintype.card_prod, Fintype.card_sum]
  rw [hcard]
  exact decoder_budget_le _ hn β hβ0

end
end CutQueryComplexity.InterblockDecode
