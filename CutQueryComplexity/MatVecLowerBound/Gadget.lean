import CutQueryComplexity.MatVecLowerBound.Relabel

/-!
# The hard graphs and their cuts

The graphs of the reduction from set disjointness (Theorem 45 of the quantum cut-query paper). Fix
`m` and a matrix `P : Matrix (Fin m) (Fin m) ℕ` whose row sums `ρ_i` and column sums `ρ'_j` are at
most `m²` (`Admissible m P`), and put `Δ = 100 m²`. The vertex type `GV m e` is
`Fin m ⊕ Fin m ⊕ Option (Fin e)`:

* `Sum.inl i` is `u_i`, and `Sum.inr (Sum.inl j)` is `v_j`;
* `Sum.inr (Sum.inr none)` is the anchor `z`;
* `Sum.inr (Sum.inr (some k))` is a pendant vertex `y_k`. The paper uses one pendant when `n` is even.

The edges of positive weight are among `w(u_i, v_j) = P_ij` for `i ≠ j`, `w(u_i, v_i) = P_ii + 3Δ`,
`w(z, u_i) = Δ − ρ_i`, `w(z, v_j) = Δ − ρ'_j` and `w(z, y_k) = 3Δ`. Capacities are at most `301 m²`.
The graph `H` is the gadget of `P = 0`.

For a shore `X` omitting `z`, let `I`, `J` and `K` be the indices of its vertices `u_i`, `v_j` and
`y_k`. The cut identity (`cut_add_twice_sum`) is

`c(X) + 2 ∑_{i ∈ I, j ∈ J} P_ij = Δ(|I| + |J|) + 3Δ(|I \ J| + |J \ I|) + 3Δ|K|`.

It gives, for `m ≥ 1`, the minimum cut value `2Δ − 2 max_i P_ii` (`mincutValue_gadget`), and that
every minimum shore is a pair `{u_i, v_i}` or the complement of one (`isMinCut_gadget`). Since
`c({u_i, v_i}) = 2Δ − 2 P_ii` (`cut_pair`), the minimizing pairs are exactly those with
`P_ii = max_i P_ii`; the others are in the list but not minimum. It also gives `c_G ≤ c_H` and
`99 c_H ≤ 100 c_G` on every shore (`gadget_cut_approx`). The support is connected (`connected_gadget`), and `H` has at
most twice as many edges as vertices (`edgeCount_gadget_zero_le`).

Only the bounds on the row and column sums of `P` are used.
-/

namespace CutQueryComplexity.MatVecLowerBound

open Finset

/-- The vertices of the gadget: `u_i`, `v_j`, the anchor `z = Sum.inr (Sum.inr none)` and the
pendants `y_k`. -/
abbrev GV (m e : ℕ) := Fin m ⊕ Fin m ⊕ Option (Fin e)

variable {m e : ℕ}

/-- The row sum `ρ_i = ∑_j P_ij`. -/
def rowSum (P : Matrix (Fin m) (Fin m) ℕ) (i : Fin m) : ℕ := ∑ j, P i j

/-- The column sum `ρ'_j = ∑_i P_ij`. -/
def colSum (P : Matrix (Fin m) (Fin m) ℕ) (j : Fin m) : ℕ := ∑ i, P i j

/-- The matrices the construction accepts: row and column sums at most `m²`. -/
def Admissible (m : ℕ) (P : Matrix (Fin m) (Fin m) ℕ) : Prop :=
  (∀ i, rowSum P i ≤ m ^ 2) ∧ ∀ j, colSum P j ≤ m ^ 2

/-- `Δ = 100 m²`. -/
def delta (m : ℕ) : ℕ := 100 * m ^ 2

/-- The largest diagonal entry `max_i P_ii` (`0` when `m = 0`). -/
def maxDiag (P : Matrix (Fin m) (Fin m) ℕ) : ℕ := univ.sup fun i => P i i

/-- One direction of each edge: `u_i → v_j`, `u_i → z`, `v_j → z` and `z → y_k`. -/
def half (P : Matrix (Fin m) (Fin m) ℕ) : GV m e → GV m e → ℕ
  | Sum.inl i, Sum.inr (Sum.inl j) => P i j + if i = j then 3 * delta m else 0
  | Sum.inl i, Sum.inr (Sum.inr none) => delta m - rowSum P i
  | Sum.inr (Sum.inl j), Sum.inr (Sum.inr none) => delta m - colSum P j
  | Sum.inr (Sum.inr none), Sum.inr (Sum.inr (some _)) => 3 * delta m
  | _, _ => 0

/-- The edge weights, symmetric by construction. -/
def wt (P : Matrix (Fin m) (Fin m) ℕ) (a b : GV m e) : ℕ := half P a b + half P b a

theorem admissible_zero (m : ℕ) : Admissible m 0 :=
  ⟨fun i => by simp [rowSum], fun j => by simp [colSum]⟩

theorem entry_le {P : Matrix (Fin m) (Fin m) ℕ} (hP : Admissible m P) (i j : Fin m) :
    P i j ≤ m ^ 2 :=
  (Finset.single_le_sum (f := fun j => P i j) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
    (hP.1 i)

theorem diag_le_maxDiag (P : Matrix (Fin m) (Fin m) ℕ) (i : Fin m) : P i i ≤ maxDiag P :=
  Finset.le_sup (f := fun i => P i i) (mem_univ i)

theorem maxDiag_le {P : Matrix (Fin m) (Fin m) ℕ} (hP : Admissible m P) : maxDiag P ≤ m ^ 2 :=
  Finset.sup_le fun i _ => entry_le hP i i

theorem wt_le {P : Matrix (Fin m) (Fin m) ℕ} (hP : Admissible m P) (a b : GV m e) :
    wt P a b ≤ 301 * m ^ 2 := by
  have hE := entry_le hP
  rcases a with i | j | _ | k <;> rcases b with i' | j' | _ | k' <;>
    simp only [wt, half, delta] <;> (try split_ifs) <;> (try have := hE i j') <;>
    (try have := hE i' j) <;> omega

/-- The gadget `G_P`, with capacities at most `301 m²`. -/
def gadget (P : Matrix (Fin m) (Fin m) ℕ) (hP : Admissible m P) :
    CapacityGraph (GV m e) (301 * m ^ 2) where
  w a b := ⟨wt P a b, Nat.lt_succ_of_le (wt_le hP a b)⟩
  symm a b := by ext; simp [wt, add_comm]
  diag a := by
    ext
    rcases a with i | j | _ | k <;> simp [wt, half]

@[simp] theorem gadget_w (P : Matrix (Fin m) (Fin m) ℕ) (hP : Admissible m P) (a b : GV m e) :
    ((gadget P hP).w a b : ℕ) = wt P a b := rfl

/-! ### Degrees -/

theorem rowSum_le_delta {P : Matrix (Fin m) (Fin m) ℕ} (hP : Admissible m P) (i : Fin m) :
    rowSum P i ≤ delta m := by
  have := hP.1 i; unfold delta; omega

theorem colSum_le_delta {P : Matrix (Fin m) (Fin m) ℕ} (hP : Admissible m P) (j : Fin m) :
    colSum P j ≤ delta m := by
  have := hP.2 j; unfold delta; omega

theorem degree_u {P : Matrix (Fin m) (Fin m) ℕ} (hP : Admissible m P) (i : Fin m) :
    ∑ b : GV m e, wt P (Sum.inl i) b = 4 * delta m := by
  simp only [Fintype.sum_sum_type, Fintype.sum_option, wt, half, add_zero, zero_add,
    Finset.sum_const_zero, Finset.sum_add_distrib, Finset.sum_ite_eq, mem_univ, ite_true]
  have h1 : ∑ j, P i j = rowSum P i := rfl
  have h2 := rowSum_le_delta hP i
  rw [h1]
  omega

theorem degree_v {P : Matrix (Fin m) (Fin m) ℕ} (hP : Admissible m P) (j : Fin m) :
    ∑ b : GV m e, wt P (Sum.inr (Sum.inl j)) b = 4 * delta m := by
  simp only [Fintype.sum_sum_type, Fintype.sum_option, wt, half, add_zero, zero_add,
    Finset.sum_const_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true]
  have h1 : ∑ i, P i j = colSum P j := rfl
  have h2 := colSum_le_delta hP j
  rw [h1]
  omega

theorem degree_y (P : Matrix (Fin m) (Fin m) ℕ) (k : Fin e) :
    ∑ b : GV m e, wt P (Sum.inr (Sum.inr (some k))) b = 3 * delta m := by
  simp [Fintype.sum_sum_type, Fintype.sum_option, wt, half]

/-! ### Shores omitting the anchor -/

/-- The indices `i` with `u_i ∈ X`. -/
def sU (X : Finset (GV m e)) : Finset (Fin m) := univ.filter fun i => Sum.inl i ∈ X

/-- The indices `j` with `v_j ∈ X`. -/
def sV (X : Finset (GV m e)) : Finset (Fin m) := univ.filter fun j => Sum.inr (Sum.inl j) ∈ X

/-- The indices `k` with `y_k ∈ X`. -/
def sY (X : Finset (GV m e)) : Finset (Fin e) :=
  univ.filter fun k => Sum.inr (Sum.inr (some k)) ∈ X

@[simp] theorem mem_sU (X : Finset (GV m e)) (i : Fin m) : i ∈ sU X ↔ Sum.inl i ∈ X := by
  simp [sU]

@[simp] theorem mem_sV (X : Finset (GV m e)) (j : Fin m) :
    j ∈ sV X ↔ Sum.inr (Sum.inl j) ∈ X := by
  simp [sV]

@[simp] theorem mem_sY (X : Finset (GV m e)) (k : Fin e) :
    k ∈ sY X ↔ Sum.inr (Sum.inr (some k)) ∈ X := by
  simp [sY]

/-- A sum over a shore omitting the anchor splits into its `u`-, `v`- and pendant parts. -/
theorem sum_shore {M : Type*} [AddCommMonoid M] (X : Finset (GV m e))
    (hz : Sum.inr (Sum.inr none) ∉ X) (f : GV m e → M) :
    ∑ a ∈ X, f a = ∑ i ∈ sU X, f (Sum.inl i) + ∑ j ∈ sV X, f (Sum.inr (Sum.inl j)) +
      ∑ k ∈ sY X, f (Sum.inr (Sum.inr (some k))) := by
  classical
  have h : ∑ a ∈ X, f a = ∑ a, if a ∈ X then f a else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [h, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_option]
  simp only [hz, ↓reduceIte, zero_add]
  rw [sU, sV, sY, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, add_assoc]

theorem sum_inter_ite (I J : Finset (Fin m)) (c : ℕ) :
    ∑ i ∈ I, ∑ j ∈ J, (if i = j then c else 0) = c * (I ∩ J).card := by
  classical
  simp only [Finset.sum_ite_eq]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, smul_eq_mul, mul_comm]

theorem sum_inter_ite' (I J : Finset (Fin m)) (c : ℕ) :
    ∑ j ∈ J, ∑ i ∈ I, (if i = j then c else 0) = c * (I ∩ J).card := by
  rw [Finset.sum_comm]; exact sum_inter_ite I J c

/-- The weight inside a shore omitting the anchor. -/
theorem internal_eq (P : Matrix (Fin m) (Fin m) ℕ) (X : Finset (GV m e))
    (hz : Sum.inr (Sum.inr none) ∉ X) :
    ∑ a ∈ X, ∑ b ∈ X, wt P a b =
      2 * ∑ i ∈ sU X, ∑ j ∈ sV X, P i j + 6 * delta m * (sU X ∩ sV X).card := by
  rw [sum_shore X hz]
  simp only [sum_shore X hz (wt P _)]
  simp only [wt, half, add_zero, zero_add, Finset.sum_const_zero, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := sV X) (t := sU X), sum_inter_ite, sum_inter_ite']
  ring

/-- The degree mass of a shore omitting the anchor. -/
theorem degreeMass_eq {P : Matrix (Fin m) (Fin m) ℕ} (hP : Admissible m P) (X : Finset (GV m e))
    (hz : Sum.inr (Sum.inr none) ∉ X) :
    ∑ a ∈ X, ∑ b, wt P a b =
      4 * delta m * (sU X).card + 4 * delta m * (sV X).card + 3 * delta m * (sY X).card := by
  rw [sum_shore X hz]
  simp only [degree_u hP, degree_v hP, degree_y, Finset.sum_const, smul_eq_mul]
  ring

/-- The cut identity in the form `c(X) + 2 ∑ P + 6Δ|I ∩ J| = 4Δ(|I| + |J|) + 3Δ|K|`. -/
theorem cut_add_internal_gadget {P : Matrix (Fin m) (Fin m) ℕ} (hP : Admissible m P)
    (X : Finset (GV m e)) (hz : Sum.inr (Sum.inr none) ∉ X) :
    (gadget P hP).cut X + (2 * ∑ i ∈ sU X, ∑ j ∈ sV X, P i j +
        6 * delta m * (sU X ∩ sV X).card) =
      4 * delta m * (sU X).card + 4 * delta m * (sV X).card + 3 * delta m * (sY X).card := by
  have h := (gadget P hP).cut_add_internal X
  simp only [gadget_w] at h
  rw [internal_eq P X hz, degreeMass_eq hP X hz] at h
  exact h

/-- **The cut identity.** For a shore `X` omitting the anchor `z`, with `I`, `J`, `K` the indices of
its vertices `u_i`, `v_j`, `y_k`:
`c(X) + 2 ∑_{I × J} P = Δ(|I| + |J|) + 3Δ(|I \ J| + |J \ I|) + 3Δ|K|`. -/
theorem cut_add_twice_sum {P : Matrix (Fin m) (Fin m) ℕ} (hP : Admissible m P)
    (X : Finset (GV m e)) (hz : Sum.inr (Sum.inr none) ∉ X) :
    (gadget P hP).cut X + 2 * ∑ i ∈ sU X, ∑ j ∈ sV X, P i j =
      delta m * ((sU X).card + (sV X).card) +
        3 * delta m * ((sU X \ sV X).card + (sV X \ sU X).card) +
        3 * delta m * (sY X).card := by
  have h := cut_add_internal_gadget hP X hz
  have ha := Finset.card_sdiff_add_card_inter (sU X) (sV X)
  have hb := Finset.card_sdiff_add_card_inter (sV X) (sU X)
  rw [Finset.inter_comm] at hb
  have ha' : delta m * ((sU X \ sV X).card + (sU X ∩ sV X).card) = delta m * (sU X).card := by
    rw [ha]
  have hb' : delta m * ((sV X \ sU X).card + (sU X ∩ sV X).card) = delta m * (sV X).card := by
    rw [hb]
  nlinarith

/-! ### Bounds on the weight between `I` and `J` -/

theorem sum_le_card_left {P : Matrix (Fin m) (Fin m) ℕ} (hP : Admissible m P)
    (I J : Finset (Fin m)) : ∑ i ∈ I, ∑ j ∈ J, P i j ≤ m ^ 2 * I.card := by
  calc ∑ i ∈ I, ∑ j ∈ J, P i j ≤ ∑ i ∈ I, rowSum P i :=
        Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ J) fun _ _ _ => Nat.zero_le _
    _ ≤ ∑ _i ∈ I, m ^ 2 := Finset.sum_le_sum fun i _ => hP.1 i
    _ = m ^ 2 * I.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

theorem sum_le_card_right {P : Matrix (Fin m) (Fin m) ℕ} (hP : Admissible m P)
    (I J : Finset (Fin m)) : ∑ i ∈ I, ∑ j ∈ J, P i j ≤ m ^ 2 * J.card := by
  calc ∑ i ∈ I, ∑ j ∈ J, P i j = ∑ j ∈ J, ∑ i ∈ I, P i j := Finset.sum_comm
    _ ≤ ∑ j ∈ J, colSum P j :=
        Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ I) fun _ _ _ => Nat.zero_le _
    _ ≤ ∑ _j ∈ J, m ^ 2 := Finset.sum_le_sum fun j _ => hP.2 j
    _ = m ^ 2 * J.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### The pairs `{u_i, v_i}` -/

/-- The shore `{u_i, v_i}`. -/
def pair (i : Fin m) : Finset (GV m e) := {Sum.inl i, Sum.inr (Sum.inl i)}

theorem anchor_not_mem_pair (i : Fin m) : (Sum.inr (Sum.inr none) : GV m e) ∉ pair i := by
  simp [pair]

theorem card_pair (i : Fin m) : (pair (e := e) i).card = 2 := by
  simp [pair]

theorem properShore_pair (i : Fin m) : ProperShore (pair (e := e) i) := by
  refine ⟨⟨Sum.inl i, by simp [pair]⟩, fun h => anchor_not_mem_pair (e := e) i ?_⟩
  rw [h]; exact mem_univ _

theorem cut_pair {P : Matrix (Fin m) (Fin m) ℕ} (hP : Admissible m P) (i : Fin m) :
    (gadget (e := e) P hP).cut (pair i) + 2 * P i i = 2 * delta m := by
  have h := cut_add_twice_sum hP (pair (e := e) i) (anchor_not_mem_pair i)
  have hU : sU (pair (e := e) i) = {i} := by ext; simp [pair]
  have hV : sV (pair (e := e) i) = {i} := by ext; simp [pair]
  have hY : sY (pair (e := e) i) = ∅ := by ext; simp [pair]
  rw [hU, hV, hY] at h
  simp only [Finset.sum_singleton, Finset.card_singleton, Finset.sdiff_self, Finset.card_empty]
    at h
  linarith

/-- A nonempty shore omitting the anchor that is not a pair cuts at least `3Δ`. -/
theorem three_delta_le_cut {P : Matrix (Fin m) (Fin m) ℕ} (hP : Admissible m P)
    (X : Finset (GV m e)) (hz : Sum.inr (Sum.inr none) ∉ X) (hne : X.Nonempty)
    (hnp : ∀ i, X ≠ pair i) : 3 * delta m ≤ (gadget P hP).cut X := by
  have h := cut_add_twice_sum hP X hz
  have hl := sum_le_card_left hP (sU X) (sV X)
  have hr := sum_le_card_right hP (sU X) (sV X)
  have hd : delta m = 100 * m ^ 2 := rfl
  by_cases hrest : (sU X \ sV X).card + (sV X \ sU X).card + (sY X).card = 0
  · -- `X` is a union of pairs.
    have h1 : sU X \ sV X = ∅ := by
      rw [← Finset.card_eq_zero]; omega
    have h2 : sV X \ sU X = ∅ := by
      rw [← Finset.card_eq_zero]; omega
    have h3 : sY X = ∅ := by
      rw [← Finset.card_eq_zero]; omega
    have hUV : sU X = sV X :=
      le_antisymm (Finset.sdiff_eq_empty_iff_subset.mp h1) (Finset.sdiff_eq_empty_iff_subset.mp h2)
    have hmem : ∀ a ∈ X, ∃ i ∈ sU X, a = Sum.inl i ∨ a = Sum.inr (Sum.inl i) := by
      intro a ha
      rcases a with i | j | _ | k
      · exact ⟨i, (mem_sU X i).mpr ha, Or.inl rfl⟩
      · exact ⟨j, hUV ▸ (mem_sV X j).mpr ha, Or.inr rfl⟩
      · exact absurd ha hz
      · have : k ∈ sY X := (mem_sY X k).mpr ha
        rw [h3] at this; simp at this
    obtain ⟨a, ha⟩ := hne
    obtain ⟨i, hi, -⟩ := hmem a ha
    have hcard : 2 ≤ (sU X).card := by
      by_contra hlt
      have h1c : (sU X).card = 1 := by
        have := Finset.card_pos.mpr ⟨i, hi⟩; omega
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1c
      refine hnp i₀ (Finset.ext fun b => ?_)
      constructor
      · intro hb
        obtain ⟨i', hi', hb'⟩ := hmem b hb
        rw [hi₀, Finset.mem_singleton] at hi'
        subst hi'
        rcases hb' with rfl | rfl <;> simp [pair]
      · intro hb
        simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact (mem_sU X i₀).mp (by rw [hi₀]; exact Finset.mem_singleton_self _)
        · exact (mem_sV X i₀).mp (by rw [← hUV, hi₀]; exact Finset.mem_singleton_self _)
    simp only [h1, h2, h3, Finset.card_empty, add_zero, mul_zero] at h
    rw [hUV] at h hl hcard
    rw [hd] at h ⊢
    have hmul := Nat.mul_le_mul_left (m ^ 2) hcard
    linarith
  · have hpos : 1 ≤ (sU X \ sV X).card + (sV X \ sU X).card + (sY X).card := by omega
    rw [hd] at h ⊢
    have hmul := Nat.mul_le_mul_left (300 * m ^ 2) hpos
    have h0a := Nat.zero_le (m ^ 2 * (sU X).card)
    have h0b := Nat.zero_le (m ^ 2 * (sV X).card)
    linarith

/-! ### The minimum cut -/

theorem cut_compl_gadget {P : Matrix (Fin m) (Fin m) ℕ} (hP : Admissible m P)
    (X : Finset (GV m e)) : (gadget P hP).cut Xᶜ = (gadget P hP).cut X :=
  (gadget P hP).cut_compl X

/-- Every proper shore cuts at least `2Δ − 2 max_i P_ii`. -/
theorem le_cut_of_properShore {P : Matrix (Fin m) (Fin m) ℕ} (hP : Admissible m P)
    (X : Finset (GV m e)) (hX : ProperShore X) :
    2 * delta m - 2 * maxDiag P ≤ (gadget P hP).cut X := by
  have key : ∀ Y : Finset (GV m e), Sum.inr (Sum.inr none) ∉ Y → Y.Nonempty →
      2 * delta m - 2 * maxDiag P ≤ (gadget P hP).cut Y := by
    intro Y hz hne
    by_cases hp : ∃ i, Y = pair i
    · obtain ⟨i, rfl⟩ := hp
      have := cut_pair (e := e) hP i
      have := diag_le_maxDiag P i
      omega
    · push Not at hp
      have := three_delta_le_cut hP Y hz hne hp
      omega
  by_cases hz : Sum.inr (Sum.inr none) ∈ X
  · rw [← cut_compl_gadget]
    refine key Xᶜ (by simpa using hz) ?_
    obtain ⟨b, hb⟩ : ∃ b, b ∉ X := by
      by_contra h; push Not at h; exact hX.2 (Finset.eq_univ_iff_forall.mpr h)
    exact ⟨b, by simpa using hb⟩
  · exact key X hz hX.1

theorem exists_pair_maxDiag (hm : 1 ≤ m) (P : Matrix (Fin m) (Fin m) ℕ) :
    ∃ i, P i i = maxDiag P := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup univ univ_nonempty fun i => P i i
  exact ⟨i, hi.symm⟩

/-- **The minimum cut value** of the gadget is `2Δ − 2 max_i P_ii`. -/
theorem mincutValue_gadget (hm : 1 ≤ m) {P : Matrix (Fin m) (Fin m) ℕ} (hP : Admissible m P) :
    mincutValue (gadget (e := e) P hP).toWeighted = ((2 * delta m - 2 * maxDiag P : ℕ) : ℝ) := by
  obtain ⟨i, hi⟩ := exists_pair_maxDiag hm P
  have hpair := cut_pair (e := e) hP i
  refine le_antisymm ?_ ?_
  · calc mincutValue (gadget (e := e) P hP).toWeighted
        ≤ (gadget (e := e) P hP).toWeighted.cut (pair i) := mincutValue_le _ (properShore_pair i)
      _ = _ := by rw [CapacityGraph.toWeighted_cut]; congr 1; omega
  · obtain ⟨S, hS, hval⟩ := exists_isMinCut (gadget (e := e) P hP).toWeighted
      ⟨pair i, (mem_properShores _).mpr (properShore_pair i)⟩
    rw [← hval, CapacityGraph.toWeighted_cut]
    exact_mod_cast le_cut_of_properShore hP S hS.1

/-- **Every minimum cut** of the gadget has a shore `{u_i, v_i}`. -/
theorem isMinCut_gadget (hm : 1 ≤ m) {P : Matrix (Fin m) (Fin m) ℕ} (hP : Admissible m P)
    (S : Finset (GV m e)) (hS : IsMinCut (gadget P hP).toWeighted S) :
    (∃ i, S = pair i) ∨ ∃ i, Sᶜ = pair i := by
  obtain ⟨i, hi⟩ := exists_pair_maxDiag hm P
  have hpair := cut_pair (e := e) hP i
  have hle : (gadget P hP).cut S ≤ (gadget P hP).cut (pair (e := e) i) := by
    have := hS.2 (pair i) (properShore_pair i)
    rwa [CapacityGraph.toWeighted_cut, CapacityGraph.toWeighted_cut, Nat.cast_le] at this
  have hΔ : 0 < delta m := by unfold delta; positivity
  have hlt : (gadget P hP).cut S < 3 * delta m := by omega
  by_cases hz : Sum.inr (Sum.inr none) ∈ S
  · right
    by_contra hnp
    push Not at hnp
    have hne : Sᶜ.Nonempty := by
      obtain ⟨b, hb⟩ : ∃ b, b ∉ S := by
        by_contra h; push Not at h; exact hS.1.2 (Finset.eq_univ_iff_forall.mpr h)
      exact ⟨b, by simpa using hb⟩
    have := three_delta_le_cut hP Sᶜ (by simpa using hz) hne hnp
    rw [cut_compl_gadget] at this
    omega
  · left
    by_contra hnp
    push Not at hnp
    have := three_delta_le_cut hP S hz hS.1.1 hnp
    omega

/-! ### The approximation by `H` -/

/-- `c_G(X) + 2 ∑_{I × J} P = c_H(X)` for a shore omitting the anchor. -/
theorem cut_add_twice_sum_eq_zero {P : Matrix (Fin m) (Fin m) ℕ} (hP : Admissible m P)
    (X : Finset (GV m e)) (hz : Sum.inr (Sum.inr none) ∉ X) :
    (gadget P hP).cut X + 2 * ∑ i ∈ sU X, ∑ j ∈ sV X, P i j =
      (gadget (0 : Matrix (Fin m) (Fin m) ℕ) (admissible_zero m)).cut X := by
  have h0 := cut_add_twice_sum (admissible_zero m) X hz
  simp only [Matrix.zero_apply, Finset.sum_const_zero, mul_zero, add_zero] at h0
  rw [h0]
  exact cut_add_twice_sum hP X hz

/-- **The common approximation.** `c_G(X) ≤ c_H(X)` and `99 c_H(X) ≤ 100 c_G(X)` for every shore. -/
theorem gadget_cut_approx {P : Matrix (Fin m) (Fin m) ℕ} (hP : Admissible m P)
    (X : Finset (GV m e)) :
    99 * (gadget (0 : Matrix (Fin m) (Fin m) ℕ) (admissible_zero m)).cut X ≤
        100 * (gadget P hP).cut X ∧
      (gadget P hP).cut X ≤ (gadget (0 : Matrix (Fin m) (Fin m) ℕ) (admissible_zero m)).cut X := by
  have key : ∀ Y : Finset (GV m e), Sum.inr (Sum.inr none) ∉ Y →
      99 * (gadget (0 : Matrix (Fin m) (Fin m) ℕ) (admissible_zero m)).cut Y ≤
          100 * (gadget P hP).cut Y ∧
        (gadget P hP).cut Y ≤ (gadget (0 : Matrix (Fin m) (Fin m) ℕ) (admissible_zero m)).cut Y := by
    intro Y hz
    have h := cut_add_twice_sum_eq_zero hP Y hz
    have h0 := cut_add_twice_sum (admissible_zero m) Y hz
    simp only [Matrix.zero_apply, Finset.sum_const_zero, mul_zero, add_zero] at h0
    have hl := sum_le_card_left hP (sU Y) (sV Y)
    have hr := sum_le_card_right hP (sU Y) (sV Y)
    have hd : delta m = 100 * m ^ 2 := rfl
    constructor
    · nlinarith
    · omega
  by_cases hz : Sum.inr (Sum.inr none) ∈ X
  · have := key Xᶜ (by simpa using hz)
    rwa [cut_compl_gadget, cut_compl_gadget] at this
  · exact key X hz

/-! ### Connectivity and the edges of `H` -/

theorem adj_support_iff {P : Matrix (Fin m) (Fin m) ℕ} (hP : Admissible m P) (a b : GV m e) :
    (gadget P hP).toWeighted.support.Adj a b ↔ wt P a b ≠ 0 := by
  simp [WeightedGraph.support, CapacityGraph.toWeighted]

/-- The support of the gadget is connected: every vertex is joined to the anchor. -/
theorem connected_gadget (hm : 1 ≤ m) {P : Matrix (Fin m) (Fin m) ℕ} (hP : Admissible m P) :
    (gadget (e := e) P hP).toWeighted.support.Connected := by
  have hm2 : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm
  have hd : 99 * m ^ 2 < delta m - m ^ 2 + 1 := by
    unfold delta; omega
  have hz : ∀ a : GV m e, (gadget P hP).toWeighted.support.Reachable a (Sum.inr (Sum.inr none)) := by
    intro a
    rcases a with i | j | _ | k
    · refine SimpleGraph.Adj.reachable ((adj_support_iff hP _ _).mpr ?_)
      have := hP.1 i
      simp only [wt, half, add_zero]
      omega
    · refine SimpleGraph.Adj.reachable ((adj_support_iff hP _ _).mpr ?_)
      have := hP.2 j
      simp only [wt, half, add_zero]
      omega
    · exact SimpleGraph.Reachable.refl _
    · refine SimpleGraph.Adj.reachable ((adj_support_iff hP _ _).mpr ?_)
      simp only [wt, half, zero_add]
      unfold delta
      omega
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

/-- `H` has at most `2 |V|` edges: every vertex other than the anchor has at most two
neighbours. -/
theorem edgeCount_gadget_zero_le :
    (gadget (e := e) (0 : Matrix (Fin m) (Fin m) ℕ) (admissible_zero m)).toWeighted.edgeCount ≤
      2 * (2 * m + 1 + e) := by
  classical
  set G := (gadget (e := e) (0 : Matrix (Fin m) (Fin m) ℕ) (admissible_zero m)).toWeighted.support
  have hcard : Fintype.card (GV m e) = 2 * m + 1 + e := by
    simp [Fintype.card_sum, Fintype.card_option]; ring
  have hdeg : ∀ a : GV m e,
      G.degree a ≤ 2 + if a = Sum.inr (Sum.inr none) then Fintype.card (GV m e) else 0 := by
    intro a
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hadj : ∀ b, G.Adj a b ↔ wt (0 : Matrix (Fin m) (Fin m) ℕ) a b ≠ 0 :=
      adj_support_iff (admissible_zero m) a
    rcases a with i | j | _ | k
    · have hsub : G.neighborFinset (Sum.inl i) ⊆ {Sum.inr (Sum.inl i), Sum.inr (Sum.inr none)} := by
        intro b hb
        rw [SimpleGraph.mem_neighborFinset, hadj] at hb
        rcases b with i' | j' | _ | k' <;> simp [wt, half] at hb ⊢
        exact hb.1.symm
      simpa using (Finset.card_le_card hsub).trans Finset.card_le_two
    · have hsub : G.neighborFinset (Sum.inr (Sum.inl j)) ⊆
          {Sum.inl j, Sum.inr (Sum.inr none)} := by
        intro b hb
        rw [SimpleGraph.mem_neighborFinset, hadj] at hb
        rcases b with i' | j' | _ | k' <;> simp [wt, half] at hb ⊢
        exact hb.1
      simpa using (Finset.card_le_card hsub).trans Finset.card_le_two
    · simp only [↓reduceIte]
      have := Finset.card_le_univ (G.neighborFinset (Sum.inr (Sum.inr none)))
      omega
    · have hsub : G.neighborFinset (Sum.inr (Sum.inr (some k))) ⊆ {Sum.inr (Sum.inr none)} := by
        intro b hb
        rw [SimpleGraph.mem_neighborFinset, hadj] at hb
        rcases b with i' | j' | _ | k' <;> simp [wt, half] at hb ⊢
      have := (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
      have hne : (Sum.inr (Sum.inr (some k)) : GV m e) ≠ Sum.inr (Sum.inr none) := by simp
      simp only [hne, ↓reduceIte]
      omega
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hle : ∑ a, G.degree a ≤ ∑ a : GV m e,
      (2 + if a = Sum.inr (Sum.inr none) then Fintype.card (GV m e) else 0) :=
    Finset.sum_le_sum fun a _ => hdeg a
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq'] at hle
  simp only [mem_univ, ↓reduceIte, Finset.card_univ, smul_eq_mul] at hle
  unfold WeightedGraph.edgeCount
  have : 2 * G.edgeFinset.card ≤ 3 * (2 * m + 1 + e) := by
    rw [← hsum, ← hcard]; linarith
  convert (show G.edgeFinset.card ≤ 2 * (2 * m + 1 + e) by omega)

end CutQueryComplexity.MatVecLowerBound
