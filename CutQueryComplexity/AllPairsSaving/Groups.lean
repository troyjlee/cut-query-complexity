import CutQueryComplexity.AllPairsSaving.UpperTable

/-! # Groups of high-degree vertices ([LS] pp. 7–8)

Milestone M5 of `docs/RANDOMIZED_GOMORY_HU_PLAN.md`, step 4. On `V` with `n` vertices, from an
explicit graph `H'` with `c_G ≤ c_{H'} ≤ 3 c_G` (`UnitGlobalMinCut.Quality G id H' 3`), a part size
`z` and a leaf threshold `θ₂` (the endpoint takes `θ₂ = 3n`):

* `gLeaves H' z θ₂`: the offline leaves `leafMap id H' z θ₂`;
* `groupStats`: each vertex's degree (`degreeQ`) and its number of neighbours outside its leaf
  (`rectQ`), validated, `4n` queries;
* a vertex is *high* if `w < d(v) + 2` (its padded degree exceeds `w`); a high vertex with more
  than `z` neighbours outside its leaf is *exceptional* and is its own group; the other high
  vertices are grouped by leaf (`groupsOf`).

`card_groupsOf_le` (for `0 ≤ θ₂ ≤ 3n`): on the true statistics there are at most `groupCap n z = ⌊6n²/(z+1)²⌋ +
⌊n/(z+1)⌋ + 1` groups: exceptional vertices number at most `2θ₂n/(z+1)²` (`leaf_boundary_le`,
`boundary_degree_sum`), and leaves at most `max(1, n/(z+1))` (`card_leaves`).

`groupInv_groupsOf` (**the group property**, [LS] p. 7; for `θ₂ ≥ 3n`): if `6(k + 2) ≤ w` and
`2z ≤ k`, then for
every pair of high vertices whose upper-table entry is not exact, every minimum shore respects
every group. By the fixed-cut property (`upperTable_exact_of_own`) both terminals have more than
`k` neighbours on their own side; a nonterminal has at least half its degree there
(`nonterminal_half`), and a high degree exceeds `2k`. Exceptional singletons are respected by
every shore. So each member of a non-exceptional group has
more than `k − z ≥ z` own-side neighbours in its leaf, and a leaf has a side of at most `z` vertices
on every shore of `H'`-value at most `θ₂` (`leaf_side_small`), while `c_{H'}(S) ≤ 3λ ≤ 3n`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CutQueryComplexity.AllPairsSaving

open WeightedGraph Finset AllPairsAudit AllPairs UnitGlobalMinCut GHReduction Search
open UnitAllPairsMinCut (degreeQ rectQ degreeQ_eval degreeQ_cost rectQ_eval rectQ_cost
  crossNat_singleton)
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The offline leaves of the group partition. -/
def gLeaves (H' : WeightedGraph V) (z : ℕ) (θ₂ : ℝ) : V → V := leafMap id H' z θ₂

/-- Validated degree and outside-of-leaf degree of every vertex; `4n` queries. -/
def groupStats (ℓ : V → V) : Comp (Finset V) ℝ (V → ℕ × ℕ) :=
  (Comp.tabulate (fun v => (degreeQ v).bind fun d =>
      (rectQ {v} (fiber ℓ (ℓ v))ᶜ).map fun e => (d, e)) univ.toList).map fun tab v =>
    (tab v).getD (0, 0)

theorem groupStats_cost (ℓ : V → V) (o : Finset V → ℝ) :
    (groupStats ℓ).cost o = 4 * Fintype.card V := by
  simp only [groupStats, Comp.cost_map, Comp.cost_tabulate, Comp.cost_bind, degreeQ_cost,
    rectQ_cost, sum_map_toList, sum_const, card_univ, smul_eq_mul]
  ring

/-- On a simple graph the statistics are the degree and the outside degree. -/
theorem groupStats_eval {G : WeightedGraph V} (hG : Unweighted G) (ℓ : V → V) (v : V) :
    (((groupStats ℓ).eval G.cut v).1 : ℝ) = G.degree v ∧
      (((groupStats ℓ).eval G.cut v).2 : ℝ) = incident G v (fiber ℓ (ℓ v))ᶜ := by
  simp only [groupStats, Comp.eval_map, Comp.eval_tabulate,
    UnitAllPairsMinCut.ite_true_of (mem_toList.mpr (mem_univ _)), Option.getD_some,
    Comp.eval_bind]
  refine ⟨degreeQ_eval hG v, ?_⟩
  rw [rectQ_eval hG (disjoint_singleton_left.mpr (by simp)), crossNat_singleton,
    UnitAllPairsMinCut.incident_eq_card hG]

/-- The high vertices: padded degree above `w`. -/
def highSet (st : V → ℕ × ℕ) (w : ℝ) : Finset V := univ.filter fun u => w < (st u).1 + 2

/-- The group of a vertex: itself if exceptional, otherwise the non-exceptional high vertices of
its leaf. -/
def groupOf (ℓ : V → V) (st : V → ℕ × ℕ) (w : ℝ) (z : ℕ) (v : V) : Finset V :=
  if z < (st v).2 then {v}
  else univ.filter fun u => w < (st u).1 + 2 ∧ (st u).2 ≤ z ∧ ℓ u = ℓ v

/-- **The groups.** -/
def groupsOf (ℓ : V → V) (st : V → ℕ × ℕ) (w : ℝ) (z : ℕ) : Finset (Finset V) :=
  (highSet st w).image (groupOf ℓ st w z)

/-- The public cap on the number of groups. -/
def groupCap (n z : ℕ) : ℕ := 6 * n ^ 2 / (z + 1) ^ 2 + n / (z + 1) + 1

theorem mem_groupOf_self (ℓ : V → V) (st : V → ℕ × ℕ) {w : ℝ} (z : ℕ) {v : V}
    (hv : v ∈ highSet st w) : v ∈ groupOf ℓ st w z v := by
  have hv' : w < (st v).1 + 2 := by simpa [highSet] using hv
  unfold groupOf
  split_ifs with h
  · exact mem_singleton_self v
  · simp [hv', not_lt.mp h]

theorem groupOf_subset (ℓ : V → V) (st : V → ℕ × ℕ) {w : ℝ} (z : ℕ) {v : V}
    (hv : v ∈ highSet st w) : groupOf ℓ st w z v ⊆ highSet st w := by
  unfold groupOf
  split_ifs
  · simpa using hv
  · intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu
    simp [highSet, hu.1]

/-- The terminals of the groups are the high vertices. -/
theorem terminals_groupsOf (ℓ : V → V) (st : V → ℕ × ℕ) (w : ℝ) (z : ℕ) :
    terminals (groupsOf ℓ st w z) = highSet st w := by
  ext x
  simp only [mem_terminals, groupsOf, mem_image]
  constructor
  · rintro ⟨g, ⟨v, hv, rfl⟩, hx⟩
    exact groupOf_subset ℓ st z hv hx
  · intro hx
    exact ⟨_, ⟨x, hx, rfl⟩, mem_groupOf_self ℓ st z hx⟩

/-- The groups are at most the exceptional vertices plus the leaves. -/
theorem card_groupsOf_le_aux (ℓ : V → V) (st : V → ℕ × ℕ) (w : ℝ) (z : ℕ) :
    (groupsOf ℓ st w z).card ≤
      ((highSet st w).filter fun v => z < (st v).2).card + (univ.image ℓ).card := by
  have hsub : groupsOf ℓ st w z ⊆
      (((highSet st w).filter fun v => z < (st v).2).image fun v => ({v} : Finset V)) ∪
        ((univ.image ℓ).image fun b =>
          univ.filter fun u => w < (st u).1 + 2 ∧ (st u).2 ≤ z ∧ ℓ u = b) := by
    intro g hg
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hg
    unfold groupOf
    split_ifs with h
    · exact mem_union_left _ (mem_image.mpr ⟨v, mem_filter.mpr ⟨hv, h⟩, rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨ℓ v, mem_image_of_mem _ (mem_univ v), rfl⟩)
  calc (groupsOf ℓ st w z).card ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := add_le_add card_image_le card_image_le

/-- **The group count** on the true statistics. -/
theorem card_groupsOf_le {G H' : WeightedGraph V} (hG : Unweighted G) (hH' : Quality G id H' 3)
    {z : ℕ} {θ₂ : ℝ} (hθ₂ : θ₂ ≤ 3 * Fintype.card V) (hθ0 : 0 ≤ θ₂) (w : ℝ) :
    (groupsOf (gLeaves H' z θ₂) ((groupStats (gLeaves H' z θ₂)).eval G.cut) w z).card ≤
      groupCap (Fintype.card V) z := by
  set n := Fintype.card V
  set ℓ := gLeaves H' z θ₂
  set st := (groupStats ℓ).eval G.cut
  have haux := card_groupsOf_le_aux ℓ st w z
  set X := (highSet st w).filter fun v => z < (st v).2 with hXdef
  -- exceptional vertices
  have hX : X.card ≤ 6 * n ^ 2 / (z + 1) ^ 2 := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have huniv : H'.cut ((univ : Finset V).image id) ≤ 0 := by
      have h := (hH' ((univ : Finset V).image id)).2
      rwa [pull_image_of_respects (respects_univ id), G.cut_univ, mul_zero] at h
    have hleaf : ∑ b, G.cut (fiber ℓ b) ≤ 2 * θ₂ * n / (z + 1) :=
      leaf_boundary_le (t := z) (θ := θ₂) hθ0 (fun T => (hH' T).1) huniv
    have hsum := boundary_degree_sum G ℓ
    have hXsum : (X.card : ℝ) * (z + 1) ≤ ∑ v, incident G v (fiber ℓ (ℓ v))ᶜ := by
      calc (X.card : ℝ) * (z + 1) = ∑ _v ∈ X, ((z : ℝ) + 1) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ X, incident G v (fiber ℓ (ℓ v))ᶜ := by
            apply sum_le_sum
            intro v hv
            have h1 : z < (st v).2 := (mem_filter.mp hv).2
            have h2 : ((z : ℝ) + 1) ≤ (st v).2 := by exact_mod_cast h1
            rw [← (groupStats_eval hG ℓ v).2]
            exact h2
        _ ≤ ∑ v, incident G v (fiber ℓ (ℓ v))ᶜ :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => incident_nonneg G v _
    have hz : (0 : ℝ) < z + 1 := by positivity
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hmain : (X.card : ℝ) * ((z : ℝ) + 1) ^ 2 ≤ 6 * (n : ℝ) ^ 2 := by
      have h1 : (X.card : ℝ) * (z + 1) ≤ 2 * θ₂ * n / (z + 1) := by
        rw [← hsum] at hleaf; linarith
      rw [le_div_iff₀ hz] at h1
      nlinarith
    exact_mod_cast hmain
  -- leaves
  have hL : (univ.image ℓ).card ≤ n / (z + 1) + 1 := by
    have hcl : (univ.image ℓ).card ≤ 1 ∨ (z + 1) * (univ.image ℓ).card ≤ n :=
      card_leaves id H' z θ₂
    rcases hcl with h | h
    · exact h.trans (Nat.le_add_left 1 _)
    · have : (univ.image ℓ).card ≤ n / (z + 1) := by
        rw [Nat.le_div_iff_mul_le (by omega)]; rw [mul_comm]; exact h
      omega
  unfold groupCap
  omega

/-! ## The group property -/

/-- Own-side neighbours of a vertex of a minimum shore: more than `k` for every high vertex
when the pair is not exact. -/
theorem own_side_gt {G : WeightedGraph V} {x y u : V} {C : Finset V} (hC : IsSTMinCut G x y C)
    {k : ℝ} (hdeg : 2 * k < G.degree u) (hx : u = x → k < incident G x C)
    (hy : u = y → k < incident G y Cᶜ) :
    (u ∈ C → k < incident G u C) ∧ (u ∉ C → k < incident G u Cᶜ) := by
  have hsplit := incident_add_compl G u C
  constructor
  · intro huC
    by_cases hux : u = x
    · subst hux; exact hx rfl
    have huy : u ≠ y := fun h => hC.2.1 (h ▸ huC)
    have h := nonterminal_half G hC hux huy
    simp only [crossing, huC, ite_true] at h
    linarith
  · intro huC
    by_cases huy : u = y
    · subst huy; exact hy rfl
    have hux : u ≠ x := fun h => huC (h ▸ hC.1)
    have h := nonterminal_half G hC hux huy
    simp only [crossing, huC, ite_false] at h
    linarith

/-- **The group property.** -/
theorem groupInv_groupsOf {G H' : WeightedGraph V} (hG : Unweighted G)
    (hH' : Quality G id H' 3) {z : ℕ} {θ₂ : ℝ} (hθ₂ : 3 * Fintype.card V ≤ θ₂)
    {q : Padded V → Padded V} {w : ℝ} (hp : PreservesFriendlyUpTo (paddedGraph G) q w)
    {k : ℕ} (hk : 6 * ((k : ℝ) + 2) ≤ w) (hkz : 2 * z ≤ k) :
    GroupInv G (upperTable (star (paddedGraph G) q))
      (groupsOf (gLeaves H' z θ₂) ((groupStats (gLeaves H' z θ₂)).eval G.cut) w z) := by
  set ℓ := gLeaves H' z θ₂
  set st := (groupStats ℓ).eval G.cut
  have hstat := groupStats_eval hG ℓ
  intro x hx y hy hxy hne C hC g hg
  rw [terminals_groupsOf] at hx hy
  -- the fixed-cut property, contrapositive
  have hxk : (k : ℝ) < incident G x C := by
    by_contra h
    exact hne (upperTable_exact_of_own hG hp hk hxy hC (Or.inl (not_lt.mp h)))
  have hyk : (k : ℝ) < incident G y Cᶜ := by
    by_contra h
    exact hne (upperTable_exact_of_own hG hp hk hxy hC (Or.inr (not_lt.mp h)))
  have hhigh : ∀ u ∈ highSet st w, 2 * (k : ℝ) < G.degree u := by
    intro u hu
    have h1 : w < (st u).1 + 2 := by simpa [highSet] using hu
    have h2 := (hstat u).1
    have h3 : ((st u).1 : ℝ) + 2 = G.degree u + 2 := by rw [h2]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hown : ∀ u ∈ highSet st w,
      (u ∈ C → (k : ℝ) < incident G u C) ∧ (u ∉ C → (k : ℝ) < incident G u Cᶜ) :=
    fun u hu => own_side_gt hC (hhigh u hu) (fun h => h ▸ hxk) (fun h => h ▸ hyk)
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hg
  unfold groupOf
  split_ifs with hexc
  · by_cases hvC : v ∈ C
    · exact Or.inl (singleton_subset_iff.mpr hvC)
    · exact Or.inr (disjoint_singleton_left.mpr hvC)
  · set P := fiber ℓ (ℓ v) with hP
    -- each member has more than `z` own-side vertices in the leaf
    have hmember : ∀ u ∈ univ.filter (fun u => w < (st u).1 + 2 ∧ (st u).2 ≤ z ∧ ℓ u = ℓ v),
        ∀ X : Finset V, (X = C ∧ u ∈ C) ∨ (X = Cᶜ ∧ u ∉ C) → z < (P ∩ X).card := by
      intro u hu X hX
      simp only [mem_filter, mem_univ, true_and] at hu
      obtain ⟨hhu, hez, hℓ⟩ := hu
      have huH : u ∈ highSet st w := by simp [highSet, hhu]
      have hPu : fiber ℓ (ℓ u) = P := by rw [hℓ]
      have hgt : (k : ℝ) < incident G u X := by
        rcases hX with ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact (hown u huH).1 h
        · exact (hown u huH).2 h
      have hsplit := incident_inter_bound G u X P
      have hcard := incident_le_card hG u (X ∩ P)
      have he : incident G u Pᶜ ≤ z := by
        rw [← hPu, ← (hstat u).2]; exact_mod_cast hez
      have hkz' : (2 * z : ℝ) ≤ k := by exact_mod_cast hkz
      have : (z : ℝ) < ((X ∩ P).card : ℝ) := by linarith
      rw [inter_comm]
      exact_mod_cast this
    by_contra hresp
    simp only [RespectsGroup, not_or, not_subset, not_disjoint_iff] at hresp
    obtain ⟨⟨u₂, hu₂, hu₂C⟩, ⟨u₁, hu₁, hu₁C⟩⟩ := hresp
    have h1 := hmember u₁ hu₁ C (Or.inl ⟨rfl, hu₁C⟩)
    have h2 := hmember u₂ hu₂ Cᶜ (Or.inr ⟨rfl, hu₂C⟩)
    have hleaf : Respects id P ∧ ¬ Splittable id H' z θ₂ P := leafMap_leaf id H' z θ₂ v
    have hCid : Respects (id : V → V) C := fun a b h => by rw [show a = b from h]
    have hcut : H'.cut (C.image id) ≤ θ₂ := by
      rw [image_id]
      have h3 := (hH' C).2
      rw [pull_id_shore] at h3
      have h4 := st_cut_le_degree G hC
      have h5 := unweighted_degree_le_card hG x
      linarith
    rcases leaf_side_small hleaf.1 hleaf.2 hCid hcut with h | h
    · omega
    · have : P \ C = P ∩ Cᶜ := by ext; simp
      rw [this] at h
      omega

end

end CutQueryComplexity.AllPairsSaving
