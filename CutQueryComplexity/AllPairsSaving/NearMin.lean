import CutQueryComplexity.Problem.Basic

/-! # Near-minimum cuts and the refinement ([LS] p. 3)

Milestone M4, step 1 of `docs/RANDOMIZED_GOMORY_HU_PLAN.md`. Fix terminals `s ≠ t` and a weighted
graph `H` with `(1 − ε) c_G ≤ c_H ≤ (1 + ε) c_G` for the input `G` (on the good event, a `(1 ± ε)`
cut sparsifier; the support condition of `IsCutSparsifier` is not needed).

* `nearMin H s t ε` is the family `𝒞` of source shores `S` with `(1 − ε) c_H(S) ≤ (1 + ε) c_H(T)` for
  every source shore `T`, that is `c_H(S) ≤ (1 + ε) μ / (1 − ε)` with `μ = λ_H(s, t)`. It is
  computed from `H` alone. Every minimum shore of `G` belongs to it (`mem_nearMin_of_min`), and every
  member costs at most `(1 + 8ε) λ_G(s, t)` in `G` for `ε ≤ 1/4` (`cut_le_of_mem_nearMin`).
* A selection `sel` of shores induces blocks: the classes of the membership vector `key sel v`, the
  set of selected shores containing `v`. `Fine 𝒞 sel t₀` says that every member of `𝒞` has a side
  of at most `t₀` vertices in every block.
* `exists_refinement`: for `t₀ ≥ 1` some `sel ⊆ 𝒞` with `|sel| · t₀ ≤ n` is fine. While some member
  of `𝒞` splits a block with more than `t₀` vertices on both sides, add it to the selection. The
  potential `∑_W max(|W| − t₀, 0)` (`pot`) is at most `n` and drops by at least `t₀` each time
  (`pot_insert_add_le`). `refineSel` is a choice of such a selection.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CutQueryComplexity.AllPairsSaving

open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## The near-minimum family -/

/-- **The near-minimum family** `𝒞`: source shores within a factor `(1 + ε)/(1 − ε)` of the minimum
`s`–`t` cut of `H`. -/
def nearMin (H : WeightedGraph V) (s t : V) (ε : ℝ) : Finset (Finset V) :=
  univ.filter fun S => s ∈ S ∧ t ∉ S ∧
    ∀ T : Finset V, s ∈ T → t ∉ T → (1 - ε) * H.cut S ≤ (1 + ε) * H.cut T

theorem mem_nearMin {H : WeightedGraph V} {s t : V} {ε : ℝ} {S : Finset V} :
    S ∈ nearMin H s t ε ↔ s ∈ S ∧ t ∉ S ∧
      ∀ T : Finset V, s ∈ T → t ∉ T → (1 - ε) * H.cut S ≤ (1 + ε) * H.cut T := by
  simp [nearMin]

/-- Every minimum `s`–`t` shore of `G` is near-minimum in every `H` with
`(1 − ε) c_G ≤ c_H ≤ (1 + ε) c_G` (no support condition). -/
theorem mem_nearMin_of_min {G H : WeightedGraph V} {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hH : ∀ S : Finset V, (1 - ε) * G.cut S ≤ H.cut S ∧ H.cut S ≤ (1 + ε) * G.cut S)
    {s t : V} {S : Finset V} (hS : IsSTMinCut G s t S) :
    S ∈ nearMin H s t ε := by
  refine mem_nearMin.mpr ⟨hS.1, hS.2.1, fun T hs ht => ?_⟩
  have h1 := (hH S).2
  have h2 := (hH T).1
  have hST := hS.2.2 T hs ht
  have ha : 0 ≤ 1 - ε := by linarith
  have hb : 0 ≤ 1 + ε := by linarith
  calc (1 - ε) * H.cut S ≤ (1 - ε) * ((1 + ε) * G.cut S) := mul_le_mul_of_nonneg_left h1 ha
    _ = (1 + ε) * ((1 - ε) * G.cut S) := by ring
    _ ≤ (1 + ε) * ((1 - ε) * G.cut T) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hST ha) hb
    _ ≤ (1 + ε) * H.cut T := mul_le_mul_of_nonneg_left h2 hb

/-- `((1 + ε)/(1 − ε))² ≤ 1 + 8ε` for `0 ≤ ε ≤ 1/4`. -/
theorem sq_ratio_le (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) :
    (1 + ε) ^ 2 ≤ (1 + 8 * ε) * (1 - ε) ^ 2 := by
  have h : (1 + 8 * ε) * (1 - ε) ^ 2 - (1 + ε) ^ 2 = 4 * ε * (1 - 4 * ε + 2 * ε ^ 2) := by ring
  have h2 : 0 ≤ 1 - 4 * ε + 2 * ε ^ 2 := by nlinarith
  nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hε) h2]

/-- **Near-minimum shores are near-minimum in `G`**: `c_G(S) ≤ (1 + 8ε) λ_G(s, t)`, for every `H`
with `(1 − ε) c_G ≤ c_H ≤ (1 + ε) c_G` (no support condition). -/
theorem cut_le_of_mem_nearMin {G H : WeightedGraph V} {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
    (hH : ∀ S : Finset V, (1 - ε) * G.cut S ≤ H.cut S ∧ H.cut S ≤ (1 + ε) * G.cut S)
    {s t : V} {S S' : Finset V} (hS : S ∈ nearMin H s t ε)
    (hS' : IsSTMinCut G s t S') : G.cut S ≤ (1 + 8 * ε) * G.cut S' := by
  obtain ⟨-, -, hmin⟩ := mem_nearMin.mp hS
  have h0 := hmin S' hS'.1 hS'.2.1
  have hlow := (hH S).1
  have hup := (hH S').2
  have ha : 0 < 1 - ε := by linarith
  have hb : 0 ≤ 1 + ε := by linarith
  have hg := G.cut_nonneg S'
  -- `(1 − ε)² c_G(S) ≤ (1 + ε)² c_G(S')`.
  have hkey : (1 - ε) ^ 2 * G.cut S ≤ (1 + ε) ^ 2 * G.cut S' := by
    calc (1 - ε) ^ 2 * G.cut S = (1 - ε) * ((1 - ε) * G.cut S) := by ring
      _ ≤ (1 - ε) * H.cut S := mul_le_mul_of_nonneg_left hlow ha.le
      _ ≤ (1 + ε) * H.cut S' := h0
      _ ≤ (1 + ε) * ((1 + ε) * G.cut S') := mul_le_mul_of_nonneg_left hup hb
      _ = (1 + ε) ^ 2 * G.cut S' := by ring
  have hsq := sq_ratio_le ε hε hε1
  have hpos : 0 < (1 - ε) ^ 2 := by positivity
  have h3 : (1 - ε) ^ 2 * G.cut S ≤ (1 - ε) ^ 2 * ((1 + 8 * ε) * G.cut S') := by
    calc (1 - ε) ^ 2 * G.cut S ≤ (1 + ε) ^ 2 * G.cut S' := hkey
      _ ≤ (1 + 8 * ε) * (1 - ε) ^ 2 * G.cut S' := mul_le_mul_of_nonneg_right hsq hg
      _ = (1 - ε) ^ 2 * ((1 + 8 * ε) * G.cut S') := by ring
  exact le_of_mul_le_mul_left h3 hpos

/-! ## Blocks of a selection -/

/-- The membership vector of `v`: the selected shores containing it. -/
def key (sel : Finset (Finset V)) (v : V) : Finset (Finset V) := sel.filter (v ∈ ·)

/-- The block with membership vector `k`. -/
def blockOf (sel : Finset (Finset V)) (k : Finset (Finset V)) : Finset V :=
  univ.filter fun v => key sel v = k

theorem mem_key {sel : Finset (Finset V)} {v : V} {S : Finset V} :
    S ∈ key sel v ↔ S ∈ sel ∧ v ∈ S := by
  simp [key]

theorem key_subset (sel : Finset (Finset V)) (v : V) : key sel v ⊆ sel := filter_subset _ _

@[simp] theorem mem_blockOf {sel : Finset (Finset V)} {k : Finset (Finset V)} {v : V} :
    v ∈ blockOf sel k ↔ key sel v = k := by
  simp [blockOf]

/-- **Fine**: every member of `𝒞` has a side of at most `t₀` vertices in every block. -/
def Fine (𝒞 sel : Finset (Finset V)) (t₀ : ℕ) : Prop :=
  ∀ C ∈ 𝒞, ∀ k : Finset (Finset V),
    (blockOf sel k ∩ C).card ≤ t₀ ∨ (blockOf sel k \ C).card ≤ t₀

/-- The potential `∑_W max(|W| − t₀, 0)` over the blocks. -/
def pot (sel : Finset (Finset V)) (t₀ : ℕ) : ℕ :=
  ∑ k ∈ univ.image (key sel), ((blockOf sel k).card - t₀)

theorem pot_le (sel : Finset (Finset V)) (t₀ : ℕ) : pot sel t₀ ≤ Fintype.card V := by
  unfold pot
  calc ∑ k ∈ univ.image (key sel), ((blockOf sel k).card - t₀)
      ≤ ∑ k ∈ univ.image (key sel), (blockOf sel k).card :=
        sum_le_sum fun _ _ => Nat.sub_le _ _
    _ = Fintype.card V := by
        rw [← card_univ, card_eq_sum_card_image (key sel) univ]
        rfl

/-- Adding a shore `C ∉ sel` replaces each block `W` by `W \ C` and `W ∩ C`. -/
theorem key_insert {sel : Finset (Finset V)} {C : Finset V} (v : V) :
    key (insert C sel) v = if v ∈ C then insert C (key sel v) else key sel v := by
  unfold key
  rw [filter_insert]

theorem not_mem_key {sel : Finset (Finset V)} {C : Finset V} (hC : C ∉ sel) (v : V) :
    C ∉ key sel v := fun h => hC (key_subset sel v h)

theorem blockOf_insert_of_not_mem {sel : Finset (Finset V)} {C : Finset V}
    {k : Finset (Finset V)} (hk : C ∉ k) : blockOf (insert C sel) k = blockOf sel k \ C := by
  ext v
  simp only [mem_blockOf, mem_sdiff, key_insert v]
  by_cases hv : v ∈ C
  · simp only [hv, ↓reduceIte, not_true_eq_false, and_false, iff_false]
    intro h
    exact hk (h ▸ mem_insert_self C _)
  · simp [hv]

theorem blockOf_insert_insert {sel : Finset (Finset V)} {C : Finset V} (hC : C ∉ sel)
    {k : Finset (Finset V)} (hk : C ∉ k) :
    blockOf (insert C sel) (insert C k) = blockOf sel k ∩ C := by
  ext v
  simp only [mem_blockOf, mem_inter, key_insert v]
  by_cases hv : v ∈ C
  · simp only [hv, ↓reduceIte, and_true]
    constructor
    · intro h
      have := congrArg (fun x => x.erase C) h
      simpa [erase_insert (not_mem_key hC v), erase_insert hk] using this
    · rintro rfl
      rfl
  · simp only [hv, ↓reduceIte, and_false, iff_false]
    intro h
    exact not_mem_key hC v (h ▸ mem_insert_self C k)

/-- **The potential drops**: adding a shore that splits a block into two parts of more than `t₀`
vertices lowers the potential by at least `t₀`. -/
theorem pot_insert_add_le {sel : Finset (Finset V)} {C : Finset V} (hC : C ∉ sel) (t₀ : ℕ)
    (k₀ : Finset (Finset V)) (hk₀ : k₀ ∈ univ.image (key sel))
    (h1 : t₀ < (blockOf sel k₀ ∩ C).card) (h2 : t₀ < (blockOf sel k₀ \ C).card) :
    pot (insert C sel) t₀ + t₀ ≤ pot sel t₀ := by
  set I := univ.image (key sel)
  set I' := univ.image (key (insert C sel))
  set F' : Finset (Finset V) → ℕ := fun k => (blockOf (insert C sel) k).card - t₀
  have hmaps : ∀ k' ∈ I', k'.erase C ∈ I := by
    intro k' hk'
    obtain ⟨v, -, rfl⟩ := mem_image.mp hk'
    refine mem_image.mpr ⟨v, mem_univ _, ?_⟩
    rw [key_insert v]
    split_ifs
    · exact (erase_insert (not_mem_key hC v)).symm
    · exact (erase_eq_of_notMem (not_mem_key hC v)).symm
  have hsplit : pot (insert C sel) t₀ = ∑ k ∈ I, ∑ k' ∈ I'.filter (fun k' => k'.erase C = k), F' k' :=
    (sum_fiberwise_of_maps_to hmaps F').symm
  -- Each block contributes at most its two parts.
  have hinner : ∀ k ∈ I, ∑ k' ∈ I'.filter (fun k' => k'.erase C = k), F' k' ≤
      ((blockOf sel k \ C).card - t₀) + ((blockOf sel k ∩ C).card - t₀) := by
    intro k hk
    obtain ⟨v, -, rfl⟩ := mem_image.mp hk
    have hCk : C ∉ key sel v := not_mem_key hC v
    have hsub : I'.filter (fun k' => k'.erase C = key sel v) ⊆
        {key sel v, insert C (key sel v)} := by
      intro k' hk'
      obtain ⟨hk'I, hk'e⟩ := mem_filter.mp hk'
      obtain ⟨u, -, rfl⟩ := mem_image.mp hk'I
      rw [key_insert u] at hk'e ⊢
      simp only [mem_insert, mem_singleton]
      split_ifs at hk'e ⊢ with hu
      · rw [erase_insert (not_mem_key hC u)] at hk'e
        exact Or.inr (by rw [hk'e])
      · rw [erase_eq_of_notMem (not_mem_key hC u)] at hk'e
        exact Or.inl hk'e
    have hne : key sel v ≠ insert C (key sel v) := fun h => hCk (h ▸ mem_insert_self C _)
    calc ∑ k' ∈ I'.filter (fun k' => k'.erase C = key sel v), F' k'
        ≤ ∑ k' ∈ ({key sel v, insert C (key sel v)} : Finset _), F' k' :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
      _ = F' (key sel v) + F' (insert C (key sel v)) := sum_pair hne
      _ = _ := by
          simp only [F', blockOf_insert_of_not_mem hCk, blockOf_insert_insert hC hCk]
  have hcard : ∀ k : Finset (Finset V),
      (blockOf sel k \ C).card + (blockOf sel k ∩ C).card = (blockOf sel k).card :=
    fun k => card_sdiff_add_card_inter _ _
  rw [hsplit]
  unfold pot
  rw [← add_sum_erase I _ hk₀, ← add_sum_erase I _ hk₀]
  have hrest : ∑ k ∈ I.erase k₀, ∑ k' ∈ I'.filter (fun k' => k'.erase C = k), F' k' ≤
      ∑ k ∈ I.erase k₀, ((blockOf sel k).card - t₀) := by
    apply sum_le_sum
    intro k hk
    have := hinner k (mem_of_mem_erase hk)
    have := hcard k
    omega
  have h0 := hinner k₀ hk₀
  have hc0 := hcard k₀
  omega

/-- A selected shore never splits a block. -/
theorem not_split_of_mem {sel : Finset (Finset V)} {C : Finset V} (hC : C ∈ sel)
    (k : Finset (Finset V)) : blockOf sel k ∩ C = ∅ ∨ blockOf sel k \ C = ∅ := by
  by_cases h : C ∈ k
  · right
    ext v
    simp only [mem_sdiff, mem_blockOf, notMem_empty, iff_false, not_and, not_not]
    rintro rfl
    exact (mem_key.mp h).2
  · left
    ext v
    simp only [mem_inter, mem_blockOf, notMem_empty, iff_false, not_and]
    rintro rfl hv
    exact h (mem_key.mpr ⟨hC, hv⟩)

/-- **The refinement exists**: for `t₀ ≥ 1` some fine selection from `𝒞` has `|sel| · t₀ ≤ n`. -/
theorem exists_refinement (𝒞 : Finset (Finset V)) {t₀ : ℕ} (ht : 1 ≤ t₀) :
    ∃ sel ⊆ 𝒞, sel.card * t₀ ≤ Fintype.card V ∧ Fine 𝒞 sel t₀ := by
  suffices h : ∀ N : ℕ, ∀ sel ⊆ 𝒞, pot sel t₀ ≤ N →
      pot sel t₀ + sel.card * t₀ ≤ Fintype.card V →
      ∃ sel' ⊆ 𝒞, sel'.card * t₀ ≤ Fintype.card V ∧ Fine 𝒞 sel' t₀ by
    refine h _ ∅ (empty_subset _) le_rfl ?_
    simpa using pot_le (∅ : Finset (Finset V)) t₀
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro sel hsel hN hbud
    by_cases hfine : Fine 𝒞 sel t₀
    · exact ⟨sel, hsel, by omega, hfine⟩
    · simp only [Fine, not_forall, not_or, not_le] at hfine
      obtain ⟨C, hC𝒞, k, h1, h2⟩ := hfine
      have hCsel : C ∉ sel := by
        intro hC
        rcases not_split_of_mem hC k with h | h
        · rw [h] at h1; simp at h1
        · rw [h] at h2; simp at h2
      have hk : k ∈ univ.image (key sel) := by
        obtain ⟨v, hv⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h1)
        exact mem_image.mpr ⟨v, mem_univ _, (mem_blockOf.mp (mem_inter.mp hv).1)⟩
      have hdrop := pot_insert_add_le hCsel t₀ k hk h1 h2
      have hcard : (insert C sel).card = sel.card + 1 := card_insert_of_notMem hCsel
      exact ih (pot (insert C sel) t₀) (by omega) (insert C sel)
        (insert_subset hC𝒞 hsel) le_rfl (by rw [hcard]; nlinarith)

/-- **The selection**: a fine selection with `|sel| · t₀ ≤ n`, chosen from `𝒞` and `t₀` alone. -/
def refineSel (𝒞 : Finset (Finset V)) (t₀ : ℕ) : Finset (Finset V) :=
  if h : 1 ≤ t₀ then Classical.choose (exists_refinement 𝒞 h) else ∅

theorem refineSel_spec (𝒞 : Finset (Finset V)) {t₀ : ℕ} (ht : 1 ≤ t₀) :
    refineSel 𝒞 t₀ ⊆ 𝒞 ∧ (refineSel 𝒞 t₀).card * t₀ ≤ Fintype.card V ∧
      Fine 𝒞 (refineSel 𝒞 t₀) t₀ := by
  rw [refineSel, dite_eq_left ht]
  exact Classical.choose_spec (exists_refinement 𝒞 ht)

end

end CutQueryComplexity.AllPairsSaving
