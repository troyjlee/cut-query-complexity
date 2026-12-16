import CutQueryComplexity.InterblockDecode.Coloring
import CutQueryComplexity.Graph.Operations
import CutQueryComplexity.AllPairsAudit.CutAlgebra
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # A separating list of rectangle tests

Milestone M2, step 3 of `docs/RANDOMIZED_GOMORY_HU_PLAN.md`, following the proof of [LS] Lemma 2.
A test is a pair `(U, Z)` with `U` inside the red blocks and `Z` inside the blue blocks of a
coloring (`tests`); its answer on a graph `F` is `F.cross U Z`. The tests run `L` times through all
colorings (`TestIdx`), and `space p L` is the finite set of all lists of tests.

For a nonzero difference `Δ` of two candidates with a matching `M` in its support, a good coloring
(`Good`) splits `|M|/4` pairs of `M`, and the bilinear bound `level_card_le` makes the test
collide for at most a `min (3/4, 32 m^{-1/4})` fraction of its choices (`collide_card_le`). A third
of the colorings are good (`three_mul_card_good`), so a whole list collides for at most an
`ε^g` fraction of `space p L` (`bad_card_le`), where `3g ≤ L 2^k`.

A difference either has a matching of `s = ⌊n^{1/4}⌋ + 1` pairs or its support is covered by
fewer than `2s` vertices (`matching_or_cover`).

* Small covers: such differences lie in an explicit set of at most `2^n 3^{2sn}` matrices
  (`smallDiffs`). With `ε = 3/4` and `g ≥ 25 s n + 5` their bad lists are at most a quarter of
  `space p L`.
* Large matchings: there are at most `|ℱ|² ≤ e^{2β}` pairs of candidates, and
  `ε ≤ (2n)^{-1/512}` (`per_test_le_exp`). With `g log(2n) ≥ 512(2β + 2)` their bad lists are at
  most a quarter of `space p L`.

Hence some list separates every two candidates (`exists_separating`). The colorings are explicit
(`Coloring.lean`); only the sides `U, Z` come from the probabilistic method.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CutQueryComplexity.InterblockDecode

open Finset
noncomputable section

variable {V β : Type} [Fintype V] [DecidableEq V] [DecidableEq β]

/-! ## Integer differences -/

/-- The value of a test `(U, Z)` on an integer matrix. -/
def tval (Δ : V → V → ℤ) (t : Finset V × Finset V) : ℤ := ∑ u ∈ t.1, ∑ z ∈ t.2, Δ u z

/-- The integer adjacency matrix of a 0/1 graph. -/
def intAdj (F : WeightedGraph V) (u v : V) : ℤ := if F.w u v = 1 then 1 else 0

theorem intAdj_cast {F : WeightedGraph V} (hF : AllPairsAudit.Unweighted F) (u v : V) :
    ((intAdj F u v : ℤ) : ℝ) = F.w u v := by
  unfold intAdj
  rcases hF u v with h | h <;> simp [h]

/-- The difference of two candidates. -/
def diff (F F' : WeightedGraph V) (u v : V) : ℤ := intAdj F u v - intAdj F' u v

theorem cross_sub_cross {F F' : WeightedGraph V} (hF : AllPairsAudit.Unweighted F)
    (hF' : AllPairsAudit.Unweighted F') (t : Finset V × Finset V) :
    F.cross t.1 t.2 - F'.cross t.1 t.2 = ((tval (diff F F') t : ℤ) : ℝ) := by
  simp only [WeightedGraph.cross, tval, diff, Int.cast_sum, Int.cast_sub, intAdj_cast hF,
    intAdj_cast hF', ← sum_sub_distrib]

theorem diff_symm (F F' : WeightedGraph V) (u v : V) : diff F F' u v = diff F F' v u := by
  simp only [diff, intAdj, F.symm u v, F'.symm u v]

theorem diff_mem (F F' : WeightedGraph V) (u v : V) :
    diff F F' u v = -1 ∨ diff F F' u v = 0 ∨ diff F F' u v = 1 := by
  unfold diff intAdj
  split_ifs <;> simp

theorem diff_eq_zero_of_block {p : V → β} {F F' : WeightedGraph V}
    (hF : ∀ u v, p u = p v → F.w u v = 0) (hF' : ∀ u v, p u = p v → F'.w u v = 0)
    {u v : V} (h : p u = p v) : diff F F' u v = 0 := by
  simp [diff, intAdj, hF u v h, hF' u v h]

theorem exists_diff_ne {F F' : WeightedGraph V} (hF : AllPairsAudit.Unweighted F)
    (hF' : AllPairsAudit.Unweighted F') (h : F ≠ F') : ∃ u v, diff F F' u v ≠ 0 := by
  by_contra hne
  push Not at hne
  apply h
  ext u v
  rw [← intAdj_cast hF, ← intAdj_cast hF']
  have := hne u v
  simp only [diff, sub_eq_zero] at this
  rw [this]

/-! ## The tests of one coloring -/

/-- The tests of a coloring: a red side and a blue side. -/
def tests (p : V → β) (x : Coloring V) : Finset (Finset V × Finset V) :=
  (red p x).powerset ×ˢ (blue p x).powerset

theorem card_tests (p : V → β) (x : Coloring V) :
    (tests p x).card = 2 ^ ((red p x).card + (blue p x).card) := by
  rw [tests, card_product, card_powerset, card_powerset, pow_add]

theorem disjoint_of_mem_tests {p : V → β} {x : Coloring V} {t : Finset V × Finset V}
    (ht : t ∈ tests p x) : Disjoint t.1 t.2 := by
  obtain ⟨h1, h2⟩ := mem_product.mp ht
  exact (disjoint_red_blue p x).mono (mem_powerset.mp h1) (mem_powerset.mp h2)

theorem block_ne_of_mem_tests {p : V → β} {x : Coloring V} {t : Finset V × Finset V}
    (ht : t ∈ tests p x) {u v : V} (hu : u ∈ t.1) (hv : v ∈ t.2) : p u ≠ p v := by
  obtain ⟨h1, h2⟩ := mem_product.mp ht
  exact block_ne_of_red_blue p x (mem_powerset.mp h1 hu) (mem_powerset.mp h2 hv)

/-! ## Matchings -/

/-- Pairs with pairwise disjoint ends. -/
def IsMatching (M : Finset (V × V)) : Prop :=
  ∀ e ∈ M, ∀ e' ∈ M, (e.1 = e'.1 ∨ e.1 = e'.2 ∨ e.2 = e'.1 ∨ e.2 = e'.2) → e = e'

/-- The ends of a set of pairs. -/
def ends (M : Finset (V × V)) : Finset V := M.image Prod.fst ∪ M.image Prod.snd

theorem card_ends_le (M : Finset (V × V)) : (ends M).card ≤ 2 * M.card := by
  unfold ends
  calc _ ≤ (M.image Prod.fst).card + (M.image Prod.snd).card := card_union_le _ _
    _ ≤ M.card + M.card := add_le_add card_image_le card_image_le
    _ = 2 * M.card := by ring

/-- A maximum matching is large or its ends cover every edge. -/
theorem matching_or_cover (E : V → V → Prop) (s : ℕ) :
    (∃ M : Finset (V × V), IsMatching M ∧ (∀ e ∈ M, E e.1 e.2) ∧ s ≤ M.card) ∨
      ∃ C : Finset V, C.card < 2 * s ∧ ∀ u v, E u v → u ∈ C ∨ v ∈ C := by
  classical
  set 𝓜 := (univ : Finset (Finset (V × V))).filter fun M => IsMatching M ∧ ∀ e ∈ M, E e.1 e.2
  have hne : 𝓜.Nonempty := ⟨∅, by simp [𝓜, IsMatching]⟩
  obtain ⟨M, hM, hmax⟩ := exists_max_image 𝓜 Finset.card hne
  obtain ⟨hMm, hME⟩ := (mem_filter.mp hM).2
  by_cases hs : s ≤ M.card
  · exact Or.inl ⟨M, hMm, hME, hs⟩
  refine Or.inr ⟨ends M, by have := card_ends_le M; omega, ?_⟩
  intro u v huv
  by_contra hc
  push Not at hc
  obtain ⟨hu, hv⟩ := hc
  have hnot : ∀ e ∈ M, e.1 ≠ u ∧ e.1 ≠ v ∧ e.2 ≠ u ∧ e.2 ≠ v := by
    intro e he
    have h1 : e.1 ∈ ends M := mem_union_left _ (mem_image_of_mem _ he)
    have h2 : e.2 ∈ ends M := mem_union_right _ (mem_image_of_mem _ he)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> contradiction
  have hnm : (u, v) ∉ M := fun h => (hnot _ h).1 rfl
  have hins : insert (u, v) M ∈ 𝓜 := by
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · intro e he e' he' hshare
      rcases mem_insert.mp he with rfl | he <;> rcases mem_insert.mp he' with rfl | he'
      · rfl
      · obtain ⟨a, b, c, d⟩ := hnot e' he'
        rcases hshare with h | h | h | h <;> simp_all
      · obtain ⟨a, b, c, d⟩ := hnot e he
        rcases hshare with h | h | h | h <;> simp_all
      · exact hMm e he e' he' hshare
    · intro e he
      rcases mem_insert.mp he with rfl | he
      · exact huv
      · exact hME e he
  have := hmax _ hins
  rw [card_insert_of_notMem hnm] at this
  omega

/-! ## One test: transfer of the bilinear bound -/

/-- The bilinear bound on the tests of one coloring, for the split pairs of a matching. -/
theorem collide_card_le (p : V → β) (x : Coloring V) (Δ : V → V → ℤ)
    (hsymm : ∀ u v, Δ u v = Δ v u) (M : Finset (V × V)) (hM : IsMatching M)
    (hsupp : ∀ e ∈ M, Δ e.1 e.2 ≠ 0) (hm : 1 ≤ (splitPairs p x M).card) :
    (((tests p x).filter fun t => tval Δ t = 0).card : ℝ) ≤
      min (3 / 4) (32 * ((splitPairs p x M).card : ℝ) ^ (-(1 / 4 : ℝ))) *
        (tests p x).card := by
  classical
  set Rs := red p x
  set Bs := blue p x
  set S := splitPairs p x M
  let A : Rs → Bs → ℤ := fun r b => Δ r b
  have hredOf : ∀ e ∈ S, ¬IsRed p x e.1 → IsRed p x e.2 := by
    intro e he h1
    have hs := (mem_filter.mp he).2
    unfold Splits at hs
    by_contra h2
    exact h1 (hs.mpr h2)
  have hblueOf : ∀ e ∈ S, IsRed p x e.1 → ¬IsRed p x e.2 := by
    intro e he h1
    exact ((mem_filter.mp he).2).mp h1
  let row : S → Rs := fun e =>
    if h : IsRed p x e.1.1 then ⟨e.1.1, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    else ⟨e.1.2, mem_filter.mpr ⟨mem_univ _, hredOf e.1 e.2 h⟩⟩
  let col : S → Bs := fun e =>
    if h : IsRed p x e.1.1 then ⟨e.1.2, mem_filter.mpr ⟨mem_univ _, hblueOf e.1 e.2 h⟩⟩
    else ⟨e.1.1, mem_filter.mpr ⟨mem_univ _, h⟩⟩
  have hSM : ∀ e ∈ S, e ∈ M := fun e he => (mem_filter.mp he).1
  have hrowv : ∀ e : S, (row e : V) = e.1.1 ∨ (row e : V) = e.1.2 := by
    intro e
    by_cases h : IsRed p x e.1.1 <;> simp [row, h]
  have hcolv : ∀ e : S, (col e : V) = e.1.1 ∨ (col e : V) = e.1.2 := by
    intro e
    by_cases h : IsRed p x e.1.1 <;> simp [col, h]
  have hrow : Function.Injective row := by
    intro e e' h
    have hv : (row e : V) = row e' := congrArg Subtype.val h
    apply Subtype.ext
    apply hM e.1 (hSM _ e.2) e'.1 (hSM _ e'.2)
    rcases hrowv e with h1 | h1 <;> rcases hrowv e' with h2 | h2 <;>
      rw [h1, h2] at hv <;> simp [hv]
  have hcol : Function.Injective col := by
    intro e e' h
    have hv : (col e : V) = col e' := congrArg Subtype.val h
    apply Subtype.ext
    apply hM e.1 (hSM _ e.2) e'.1 (hSM _ e'.2)
    rcases hcolv e with h1 | h1 <;> rcases hcolv e' with h2 | h2 <;>
      rw [h1, h2] at hv <;> simp [hv]
  have hdiag : ∀ e, A (row e) (col e) ≠ 0 := by
    intro e
    by_cases h : IsRed p x e.1.1
    · simp only [A, row, col, h, dite_true]
      exact hsupp _ (hSM _ e.2)
    · simp only [A, row, col, h, dite_false]
      rw [hsymm]
      exact hsupp _ (hSM _ e.2)
  have hm' : 1 ≤ Fintype.card S := by rwa [Fintype.card_coe]
  have hlev := level_card_le A row col hrow hcol hdiag hm' 0
  rw [Fintype.card_coe, Fintype.card_coe, Fintype.card_coe] at hlev
  have hcard : ((tests p x).filter fun t => tval Δ t = 0).card = (level A 0).card := by
    symm
    refine card_bij' (fun q _ => (q.1.map (Function.Embedding.subtype _),
        q.2.map (Function.Embedding.subtype _)))
      (fun t _ => (t.1.subtype (· ∈ Rs), t.2.subtype (· ∈ Bs))) ?_ ?_ ?_ ?_
    · intro q hq
      have hq' := (mem_filter.mp hq).2
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr ?_, mem_powerset.mpr ?_⟩, ?_⟩
      · intro v hv
        obtain ⟨r, _, rfl⟩ := mem_map.mp hv
        exact r.2
      · intro v hv
        obtain ⟨r, _, rfl⟩ := mem_map.mp hv
        exact r.2
      · simpa only [tval, sum_map, bilin, rowSum, A, Function.Embedding.coe_subtype] using hq'
    · intro t ht
      obtain ⟨ht1, ht2⟩ := (mem_filter.mp ht)
      obtain ⟨h1, h2⟩ := mem_product.mp ht1
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have e1 : (t.1.subtype (· ∈ Rs)).map (Function.Embedding.subtype _) = t.1 :=
        subtype_map_of_mem fun v hv => mem_powerset.mp h1 hv
      have e2 : (t.2.subtype (· ∈ Bs)).map (Function.Embedding.subtype _) = t.2 :=
        subtype_map_of_mem fun v hv => mem_powerset.mp h2 hv
      have hv : tval Δ ((t.1.subtype (· ∈ Rs)).map (Function.Embedding.subtype _),
          (t.2.subtype (· ∈ Bs)).map (Function.Embedding.subtype _)) = 0 := by
        rw [e1, e2]; exact ht2
      simpa only [tval, sum_map, bilin, rowSum, A, Function.Embedding.coe_subtype] using hv
    · intro q _
      ext <;> simp
    · intro t ht
      obtain ⟨h1, h2⟩ := mem_product.mp (mem_filter.mp ht).1
      ext v
      · simp only [mem_map, mem_subtype, Function.Embedding.coe_subtype]
        constructor
        · rintro ⟨r, hr, rfl⟩; exact hr
        · intro hv; exact ⟨⟨v, mem_powerset.mp h1 hv⟩, hv, rfl⟩
      · simp only [mem_map, mem_subtype, Function.Embedding.coe_subtype]
        constructor
        · rintro ⟨r, hr, rfl⟩; exact hr
        · intro hv; exact ⟨⟨v, mem_powerset.mp h2 hv⟩, hv, rfl⟩
  rw [hcard, card_tests]
  push_cast
  exact hlev

/-! ## Lists of tests -/

/-- Test indices: `L` rounds through all colorings. -/
abbrev TestIdx (V : Type) [Fintype V] (L : ℕ) := Fin L × Coloring V

/-- All lists of tests. -/
def space (p : V → β) (L : ℕ) : Finset (TestIdx V L → Finset V × Finset V) :=
  Fintype.piFinset fun j => tests p j.2

/-- The lists on which every test gives the value `0` on `Δ`. -/
def bad (p : V → β) (L : ℕ) (Δ : V → V → ℤ) : Finset (TestIdx V L → Finset V × Finset V) :=
  (space p L).filter fun ω => ∀ j, tval Δ (ω j) = 0

theorem card_space_pos (p : V → β) (L : ℕ) : 0 < (space p L).card := by
  refine card_pos.mpr ⟨fun _ => (∅, ∅), Fintype.mem_piFinset.mpr fun j => ?_⟩
  exact mem_product.mpr ⟨empty_mem_powerset _, empty_mem_powerset _⟩

theorem card_good_idx (p : V → β) (L : ℕ) (M : Finset (V × V)) :
    ((univ : Finset (TestIdx V L)).filter fun j => Good p M j.2).card =
      L * (univ.filter fun x : Coloring V => Good p M x).card := by
  have : ((univ : Finset (TestIdx V L)).filter fun j => Good p M j.2) =
      (univ : Finset (Fin L)) ×ˢ (univ.filter fun x : Coloring V => Good p M x) := by
    ext j; simp
  rw [this, card_product, card_univ, Fintype.card_fin]

/-- A whole list collides on a difference with a matching for at most an `ε^g` fraction. -/
theorem bad_card_le (p : V → β) (L : ℕ) (Δ : V → V → ℤ) (hsymm : ∀ u v, Δ u v = Δ v u)
    (M : Finset (V × V)) (hM : IsMatching M) (hsupp : ∀ e ∈ M, Δ e.1 e.2 ≠ 0)
    (hblock : ∀ e ∈ M, p e.1 ≠ p e.2) (hne : M.Nonempty) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hε : ∀ m : ℕ, 1 ≤ m → M.card ≤ 4 * m →
      min (3 / 4 : ℝ) (32 * (m : ℝ) ^ (-(1 / 4 : ℝ))) ≤ ε)
    (g : ℕ) (hg : 3 * g ≤ L * 2 ^ bitCount (Fintype.card V)) :
    ((bad p L Δ).card : ℝ) ≤ ε ^ g * (space p L).card := by
  classical
  set f : TestIdx V L → Finset (Finset V × Finset V) := fun j =>
    if Good p M j.2 then (tests p j.2).filter fun t => tval Δ t = 0 else tests p j.2
  have hsub : bad p L Δ ⊆ Fintype.piFinset f := by
    intro ω hω
    obtain ⟨hω1, hω2⟩ := mem_filter.mp hω
    refine Fintype.mem_piFinset.mpr fun j => ?_
    have hj := Fintype.mem_piFinset.mp hω1 j
    simp only [f]
    split_ifs
    · exact mem_filter.mpr ⟨hj, hω2 j⟩
    · exact hj
  have hle : ∀ j : TestIdx V L, ((f j).card : ℝ) ≤
      (if Good p M j.2 then ε else 1) * (tests p j.2).card := by
    intro j
    simp only [f]
    split_ifs with hg'
    · have hm : 1 ≤ (splitPairs p j.2 M).card := by
        have := card_pos.mpr hne
        unfold Good at hg'
        omega
      refine (collide_card_le p j.2 Δ hsymm M hM hsupp hm).trans ?_
      gcongr
      exact hε _ hm hg'
    · simp
  have hcard : ((bad p L Δ).card : ℝ) ≤ ∏ j, ((f j).card : ℝ) := by
    have := card_le_card hsub
    rw [Fintype.card_piFinset] at this
    exact_mod_cast this
  have hprod : ∏ j, ((f j).card : ℝ) ≤
      ∏ j : TestIdx V L, ((if Good p M j.2 then ε else 1) * (tests p j.2).card) :=
    prod_le_prod₀ (fun _ _ => by positivity) fun j _ => hle j
  have hsplit : ∏ j : TestIdx V L, ((if Good p M j.2 then ε else 1) * ((tests p j.2).card : ℝ)) =
      ε ^ ((univ : Finset (TestIdx V L)).filter fun j => Good p M j.2).card *
        (space p L).card := by
    rw [prod_mul_distrib, space, Fintype.card_piFinset, prod_ite, prod_const_one, mul_one,
      prod_const]
    push_cast
    rfl
  have hgood : g ≤ ((univ : Finset (TestIdx V L)).filter fun j => Good p M j.2).card := by
    rw [card_good_idx]
    have h3 := three_mul_card_good p M hblock hne
    have : 3 * g ≤ 3 * (L * (univ.filter fun x : Coloring V => Good p M x).card) := by
      calc 3 * g ≤ L * 2 ^ bitCount (Fintype.card V) := hg
        _ ≤ L * (3 * (univ.filter fun x : Coloring V => Good p M x).card) :=
          Nat.mul_le_mul_left _ h3
        _ = _ := by ring
    omega
  calc ((bad p L Δ).card : ℝ) ≤ _ := hcard
    _ ≤ _ := hprod
    _ = _ := hsplit
    _ ≤ ε ^ g * (space p L).card :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hε0 hε1 hgood) (by positivity)

/-! ## Differences with a small cover -/

/-- Code `0, 1, 2` for the entries `-1, 0, 1`. -/
def enc (i : Fin 3) : ℤ := (i : ℤ) - 1

/-- The inverse code on `{-1, 0, 1}`. -/
def dec (z : ℤ) : Fin 3 := if z = -1 then 0 else if z = 0 then 1 else 2

theorem enc_dec {z : ℤ} (hz : z = -1 ∨ z = 0 ∨ z = 1) : enc (dec z) = z := by
  rcases hz with rfl | rfl | rfl <;> rfl

/-- The matrix with the given rows on `C`, its transpose on `C`, and zeros elsewhere. -/
def fill (C : Finset V) (g : V → V → Fin 3) (u v : V) : ℤ :=
  if u ∈ C then enc (g u v) else if v ∈ C then enc (g v u) else 0

/-- Row data supported on `C`. -/
def rowsOn (C : Finset V) : Finset (V → V → Fin 3) :=
  Fintype.piFinset fun u => if u ∈ C then univ else {fun _ => 1}

theorem card_rowsOn (C : Finset V) :
    (rowsOn C).card = 3 ^ (Fintype.card V * C.card) := by
  rw [rowsOn, Fintype.card_piFinset]
  have : ∀ u : V, ((if u ∈ C then (univ : Finset (V → Fin 3)) else {fun _ => 1}).card) =
      if u ∈ C then 3 ^ Fintype.card V else 1 := by
    intro u
    split_ifs
    · rw [card_univ, Fintype.card_fun, Fintype.card_fin]
    · rfl
  rw [Fintype.prod_congr _ _ this, prod_ite_mem, univ_inter, prod_const, ← pow_mul]

/-- Every symmetric `{-1, 0, 1}` matrix whose support is covered by fewer than `2s` vertices. -/
def smallDiffs (V : Type) [Fintype V] [DecidableEq V] (s : ℕ) : Finset (V → V → ℤ) :=
  ((univ : Finset (Finset V)).filter fun C => C.card < 2 * s).biUnion fun C =>
    (rowsOn C).image (fill C)

theorem card_smallDiffs_le (s : ℕ) :
    (smallDiffs V s).card ≤ 2 ^ Fintype.card V * 3 ^ (Fintype.card V * (2 * s)) := by
  unfold smallDiffs
  refine card_biUnion_le.trans ?_
  calc _ ≤ ∑ C ∈ (univ : Finset (Finset V)).filter (fun C => C.card < 2 * s),
        3 ^ (Fintype.card V * (2 * s)) := by
        refine sum_le_sum fun C hC => card_image_le.trans ?_
        rw [card_rowsOn]
        exact Nat.pow_le_pow_right (by norm_num)
          (Nat.mul_le_mul_left _ (le_of_lt (mem_filter.mp hC).2))
    _ ≤ ∑ _C : Finset V, 3 ^ (Fintype.card V * (2 * s)) :=
        sum_le_sum_of_subset (filter_subset _ _)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_finset, smul_eq_mul]

theorem mem_smallDiffs {s : ℕ} {Δ : V → V → ℤ} (hsymm : ∀ u v, Δ u v = Δ v u)
    (hval : ∀ u v, Δ u v = -1 ∨ Δ u v = 0 ∨ Δ u v = 1) {C : Finset V} (hC : C.card < 2 * s)
    (hcov : ∀ u v, Δ u v ≠ 0 → u ∈ C ∨ v ∈ C) : Δ ∈ smallDiffs V s := by
  refine mem_biUnion.mpr ⟨C, mem_filter.mpr ⟨mem_univ _, hC⟩, mem_image.mpr ?_⟩
  refine ⟨fun u v => if u ∈ C then dec (Δ u v) else 1, ?_, ?_⟩
  · refine Fintype.mem_piFinset.mpr fun u => ?_
    by_cases hu : u ∈ C
    · simp [hu]
    · simp only [hu, ite_false, mem_singleton]
  · funext u v
    unfold fill
    by_cases hu : u ∈ C
    · simp only [hu, ite_true, enc_dec (hval u v)]
    · by_cases hv : v ∈ C
      · simp only [hu, hv, ite_true, ite_false]
        rw [enc_dec (hval v u)]
        exact hsymm v u
      · simp only [hu, hv, ite_false]
        by_contra h
        rcases hcov u v (Ne.symm h) with h' | h'
        · exact hu h'
        · exact hv h'

/-- `2^n 3^{2sn}` small differences against `(3/4)^g`: at most a quarter. -/
theorem small_count_le (n s g : ℕ) (hs : 1 ≤ s) (hg : 25 * s * n + 5 ≤ g) :
    ((2 ^ n * 3 ^ (n * (2 * s)) : ℕ) : ℝ) * (3 / 4 : ℝ) ^ g ≤ 1 / 4 := by
  obtain ⟨a, ha⟩ : ∃ a, a = 5 * s * n + 1 := ⟨_, rfl⟩
  have hga : 5 * a ≤ g := by rw [ha]; nlinarith
  have hna : 1 + n + n * (2 * s) ≤ a := by rw [ha]; nlinarith
  obtain ⟨t, rfl⟩ : ∃ t, g = 5 * a + t := ⟨g - 5 * a, by omega⟩
  have h1 : 4 * (2 ^ n * 3 ^ (n * (2 * s))) ≤ 4 ^ a := by
    calc 4 * (2 ^ n * 3 ^ (n * (2 * s))) ≤ 4 * (4 ^ n * 4 ^ (n * (2 * s))) := by
          gcongr <;> norm_num
      _ = 4 ^ (1 + n + n * (2 * s)) := by rw [pow_add, pow_add, pow_one]; ring
      _ ≤ 4 ^ a := Nat.pow_le_pow_right (by norm_num) hna
  have e1 : (3 : ℕ) ^ (5 * a + t) = 243 ^ a * 3 ^ t := by
    rw [pow_add, pow_mul]; norm_num
  have e2 : (4 : ℕ) ^ (5 * a + t) = 1024 ^ a * 4 ^ t := by
    rw [pow_add, pow_mul]; norm_num
  have h2 : 4 * (2 ^ n * 3 ^ (n * (2 * s))) * 3 ^ (5 * a + t) ≤ 4 ^ (5 * a + t) := by
    rw [e1, e2]
    calc 4 * (2 ^ n * 3 ^ (n * (2 * s))) * (243 ^ a * 3 ^ t)
        ≤ 4 ^ a * (243 ^ a * 4 ^ t) := by
          apply Nat.mul_le_mul h1
          apply Nat.mul_le_mul_left
          exact Nat.pow_le_pow_left (by norm_num) t
      _ = 972 ^ a * 4 ^ t := by rw [← mul_assoc, ← mul_pow]; norm_num
      _ ≤ 1024 ^ a * 4 ^ t := by
          apply Nat.mul_le_mul_right
          exact Nat.pow_le_pow_left (by norm_num) a
  have h2' : (4 : ℝ) * ((2 ^ n * 3 ^ (n * (2 * s)) : ℕ) : ℝ) * 3 ^ (5 * a + t) ≤
      4 ^ (5 * a + t) := by exact_mod_cast h2
  rw [div_pow]
  have h4 : (0 : ℝ) < 4 ^ (5 * a + t) := by positivity
  rw [mul_div_assoc', div_le_iff₀ h4]
  linarith

/-! ## Differences with a large matching -/

/-- With `s ≥ n^{1/4}` and `4m ≥ s`, the bilinear bound is at most `(2n)^{-1/512}`. -/
theorem per_test_le_exp {n s m : ℕ} (hn : 2 ≤ n) (hs : n ≤ s ^ 4) (hm : 1 ≤ m)
    (hsm : s ≤ 4 * m) :
    min (3 / 4 : ℝ) (32 * (m : ℝ) ^ (-(1 / 4 : ℝ))) ≤
      Real.exp (-(Real.log (2 * n) / 512)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2n : Real.log (2 * n) = Real.log 2 + Real.log n := Real.log_mul (by norm_num) hn0.ne'
  by_cases hsmall : Real.log (2 * n) ≤ 128
  · refine (min_le_left _ _).trans ?_
    have h34 : Real.log (3 / 4) ≤ -(1 / 4) := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4); linarith
    have : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4)) := by
      rw [← Real.log_le_iff_le_exp (by norm_num)]; exact h34
    refine this.trans (Real.exp_le_exp.mpr ?_)
    linarith
  · push Not at hsmall
    refine (min_le_right _ _).trans ?_
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hs1 : 1 ≤ s := by
      by_contra h
      have : s = 0 := by omega
      subst this
      simp at hs; omega
    have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
    have hpos : (0 : ℝ) < 32 * (m : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
    rw [← Real.log_le_iff_le_exp hpos, Real.log_mul (by norm_num) (by positivity),
      Real.log_rpow hm0]
    have h32 : Real.log 32 = 5 * Real.log 2 := by
      rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
    have hlm : Real.log s ≤ 2 * Real.log 2 + Real.log m := by
      have h4m : (s : ℝ) ≤ 4 * m := by exact_mod_cast hsm
      have := Real.log_le_log hs0 h4m
      rw [Real.log_mul (by norm_num) hm0.ne', show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.log_pow] at this
      push_cast at this
      linarith
    have hln : Real.log n ≤ 4 * Real.log s := by
      have h4 : (n : ℝ) ≤ (s : ℝ) ^ 4 := by exact_mod_cast hs
      have := Real.log_le_log hn0 h4
      rw [Real.log_pow] at this
      push_cast at this
      linarith
    rw [hlog2n] at hsmall ⊢
    nlinarith

/-! ## Some list separates every two candidates -/

/-- The cutoff `s = ⌊n^{1/4}⌋ + 1` between small covers and large matchings. -/
def cutoff (n : ℕ) : ℕ := Nat.sqrt (Nat.sqrt n) + 1

theorem le_cutoff_pow_four (n : ℕ) : n ≤ cutoff n ^ 4 := by
  have h1 := Nat.lt_succ_sqrt' n
  have h2 := Nat.lt_succ_sqrt' (Nat.sqrt n)
  unfold cutoff
  set a := Nat.sqrt n
  set b := Nat.sqrt a
  have : a + 1 ≤ (b + 1) ^ 2 := h2
  calc n ≤ (a + 1) ^ 2 := le_of_lt h1
    _ ≤ ((b + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left this 2
    _ = (b + 1) ^ 4 := by ring

theorem one_le_cutoff (n : ℕ) : 1 ≤ cutoff n := Nat.le_add_left _ _

/-- The separation property of a list of tests. -/
def SeparatesAll (ℱ : Finset (WeightedGraph V)) {J : Type} (ω : J → Finset V × Finset V) : Prop :=
  ∀ F ∈ ℱ, ∀ F' ∈ ℱ, F ≠ F' → ∃ j, F.cross (ω j).1 (ω j).2 ≠ F'.cross (ω j).1 (ω j).2

/-- [LS] Lemma 2, existence part: a separating list of `L 2^k` tests. -/
theorem exists_separating (p : V → β) (ℱ : Finset (WeightedGraph V)) (b : ℝ)
    (hn : 2 ≤ Fintype.card V)
    (hℱ : ∀ F ∈ ℱ, AllPairsAudit.Unweighted F ∧ ∀ u v, p u = p v → F.w u v = 0)
    (hb : Real.log ℱ.card ≤ b) (L g : ℕ) (hLg : 3 * g ≤ L * 2 ^ bitCount (Fintype.card V))
    (hg1 : 25 * cutoff (Fintype.card V) * Fintype.card V + 5 ≤ g)
    (hg2 : 512 * (2 * b + 2) ≤ g * Real.log (2 * Fintype.card V)) :
    ∃ ω ∈ space p L, SeparatesAll ℱ ω := by
  classical
  set n := Fintype.card V
  set s := cutoff n
  set εL := Real.exp (-(Real.log (2 * n) / 512))
  -- the two index sets of the union bound
  set Dsmall := (smallDiffs V s).filter fun Δ : V → V → ℤ =>
    (∀ u v, Δ u v = Δ v u) ∧ (∀ u v, Δ u v ≠ 0 → p u ≠ p v) ∧ ∃ u v, Δ u v ≠ 0
  set Plarge := (ℱ ×ˢ ℱ).filter fun P : WeightedGraph V × WeightedGraph V =>
    ∃ M : Finset (V × V), IsMatching M ∧ (∀ e ∈ M, diff P.1 P.2 e.1 e.2 ≠ 0) ∧ s ≤ M.card
  set Bad := (space p L).filter fun ω => ¬SeparatesAll ℱ ω
  -- every non-separating list is bad for a small difference or a large pair
  have hcover : Bad ⊆ Dsmall.biUnion (bad p L) ∪
      Plarge.biUnion fun P => bad p L (diff P.1 P.2) := by
    intro ω hω
    obtain ⟨hωs, hω⟩ := mem_filter.mp hω
    unfold SeparatesAll at hω
    push Not at hω
    obtain ⟨F, hF, F', hF', hne, hall⟩ := hω
    have hbad : ω ∈ bad p L (diff F F') := by
      refine mem_filter.mpr ⟨hωs, fun j => ?_⟩
      have := cross_sub_cross (hℱ F hF).1 (hℱ F' hF').1 (ω j)
      rw [hall j, sub_self] at this
      exact_mod_cast this.symm
    rcases matching_or_cover (fun u v => diff F F' u v ≠ 0) s with
      ⟨M, hM, hME, hMs⟩ | ⟨C, hC, hcov⟩
    · refine mem_union_right _ (mem_biUnion.mpr ⟨(F, F'), ?_, hbad⟩)
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hF, hF'⟩, M, hM, hME, hMs⟩
    · refine mem_union_left _ (mem_biUnion.mpr ⟨diff F F', ?_, hbad⟩)
      refine mem_filter.mpr ⟨mem_smallDiffs (diff_symm F F') (diff_mem F F') hC hcov,
        diff_symm F F', ?_, exists_diff_ne (hℱ F hF).1 (hℱ F' hF').1 hne⟩
      intro u v huv hp
      exact huv (diff_eq_zero_of_block (hℱ F hF).2 (hℱ F' hF').2 hp)
  have hΩ : (0 : ℝ) < (space p L).card := by exact_mod_cast card_space_pos p L
  -- small differences
  have hsmallBad : ∀ Δ ∈ Dsmall, ((bad p L Δ).card : ℝ) ≤ (3 / 4) ^ g * (space p L).card := by
    intro Δ hΔ
    obtain ⟨_, hsymm, hblk, u, v, huv⟩ := mem_filter.mp hΔ
    refine bad_card_le p L Δ hsymm {(u, v)} ?_ (by simpa using huv) (by simpa using hblk u v huv)
      (singleton_nonempty _) (3 / 4) (by norm_num) (by norm_num)
      (fun m _ _ => min_le_left _ _) g hLg
    intro e he e' he' _
    rw [mem_singleton.mp he, mem_singleton.mp he']
  have hsmallSum : ∑ Δ ∈ Dsmall, ((bad p L Δ).card : ℝ) ≤ (space p L).card / 4 := by
    calc ∑ Δ ∈ Dsmall, ((bad p L Δ).card : ℝ)
        ≤ ∑ _Δ ∈ Dsmall, (3 / 4 : ℝ) ^ g * ((space p L).card : ℝ) := sum_le_sum hsmallBad
      _ = (Dsmall.card : ℝ) * (3 / 4) ^ g * (space p L).card := by
          rw [sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ ((2 ^ n * 3 ^ (n * (2 * s)) : ℕ) : ℝ) * (3 / 4) ^ g * (space p L).card := by
          gcongr
          exact_mod_cast (card_filter_le _ _).trans (card_smallDiffs_le s)
      _ ≤ (1 / 4) * (space p L).card := by
          gcongr
          exact small_count_le n s g (one_le_cutoff n) hg1
      _ = (space p L).card / 4 := by ring
  -- large pairs
  have hεL0 : 0 ≤ εL := (Real.exp_pos _).le
  have hεL1 : εL ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ Real.log (2 * n) :=
      Real.log_nonneg (by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                          linarith)
    linarith
  have hlargeBad : ∀ P ∈ Plarge, ((bad p L (diff P.1 P.2)).card : ℝ) ≤
      εL ^ g * (space p L).card := by
    intro P hP
    obtain ⟨hPP, M, hM, hME, hMs⟩ := mem_filter.mp hP
    obtain ⟨h1, h2⟩ := mem_product.mp hPP
    have hMne : M.Nonempty := card_pos.mp (lt_of_lt_of_le (one_le_cutoff n) hMs)
    refine bad_card_le p L _ (diff_symm _ _) M hM hME ?_ hMne εL hεL0 hεL1 ?_ g hLg
    · intro e he hp
      exact hME e he (diff_eq_zero_of_block (hℱ _ h1).2 (hℱ _ h2).2 hp)
    · intro m hm hMm
      exact per_test_le_exp hn (le_cutoff_pow_four n) hm (hMs.trans hMm)
  have hεLg : εL ^ g ≤ Real.exp (-(2 * b + 2)) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have : (g : ℝ) * -(Real.log (2 * n) / 512) = -((g * Real.log (2 * n)) / 512) := by ring
    rw [this]
    linarith
  have hcardℱ : (ℱ.card : ℝ) ≤ Real.exp b := by
    rcases Nat.eq_zero_or_pos ℱ.card with h | h
    · rw [h]; simp [(Real.exp_pos b).le]
    · have hpos : (0 : ℝ) < ℱ.card := by exact_mod_cast h
      rw [← Real.exp_log hpos]
      exact Real.exp_le_exp.mpr hb
  have hlargeSum : ∑ P ∈ Plarge, ((bad p L (diff P.1 P.2)).card : ℝ) ≤ (space p L).card / 4 := by
    have hPc : (Plarge.card : ℝ) ≤ Real.exp b * Real.exp b := by
      have : Plarge.card ≤ ℱ.card * ℱ.card := (card_filter_le _ _).trans (card_product _ _).le
      calc (Plarge.card : ℝ) ≤ (ℱ.card : ℝ) * ℱ.card := by exact_mod_cast this
        _ ≤ _ := mul_le_mul hcardℱ hcardℱ (by positivity) (Real.exp_pos b).le
    have he2 : Real.exp b * Real.exp b * Real.exp (-(2 * b + 2)) ≤ 1 / 4 := by
      rw [← Real.exp_add, ← Real.exp_add]
      have : b + b + -(2 * b + 2) = -2 := by ring
      rw [this]
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [Real.exp_neg, h2]
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    calc ∑ P ∈ Plarge, ((bad p L (diff P.1 P.2)).card : ℝ)
        ≤ ∑ _P ∈ Plarge, εL ^ g * (space p L).card := sum_le_sum hlargeBad
      _ = (Plarge.card : ℝ) * εL ^ g * (space p L).card := by
          rw [sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ (Real.exp b * Real.exp b) * Real.exp (-(2 * b + 2)) * (space p L).card := by
          gcongr
      _ ≤ (1 / 4) * (space p L).card := by gcongr
      _ = (space p L).card / 4 := by ring
  -- the union bound
  have hBad : (Bad.card : ℝ) < (space p L).card := by
    have h1 : Bad.card ≤ ∑ Δ ∈ Dsmall, (bad p L Δ).card +
        ∑ P ∈ Plarge, (bad p L (diff P.1 P.2)).card :=
      (card_le_card hcover).trans ((card_union_le _ _).trans
        (add_le_add card_biUnion_le card_biUnion_le))
    have h1' : (Bad.card : ℝ) ≤ ∑ Δ ∈ Dsmall, ((bad p L Δ).card : ℝ) +
        ∑ P ∈ Plarge, ((bad p L (diff P.1 P.2)).card : ℝ) := by exact_mod_cast h1
    linarith
  have hlt : Bad.card < (space p L).card := by exact_mod_cast hBad
  obtain ⟨ω, hω, hωB⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨ω, hω, ?_⟩
  by_contra h
  exact hωB (mem_filter.mpr ⟨hω, h⟩)

end
end CutQueryComplexity.InterblockDecode
