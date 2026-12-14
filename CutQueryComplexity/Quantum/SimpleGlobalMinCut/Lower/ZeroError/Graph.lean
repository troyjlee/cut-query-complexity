import CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower.ZeroError.HardFamily

set_option autoImplicit false

/-! # The graphs of the regular hard family: cuts, degrees and minimum cuts

`zgraph h S` is the graph on groups and extra vertices with the blocks `h` and the switch set `S`.

* `graph_cut_eq`: the capacity cut of a graph transported to `Fin N` as a quadratic form;
* `zcut_eq`: the cut as the cut at `B₀` without switches, plus one term for every unprotected pair,
  which depends on its own block only, plus `-2 u_i v_i` for every switched group `i`, where
  `u_i = x_i - z_i` and `v_i = x_i - y_i`;
* `pairCoef_Bp`, `pairCoef_Bm`: at the two distinguished blocks the term of the pair `i < j` is
  `2 u_i v_j` and `2 u_j v_i`;
* `zgraph_degree_old`, `zgraph_degree_extra`: every degree is `d`, except `d - 2` at the roots of the
  switched groups.
-/

open CutQueryComplexity QuantumQueryComplexity

namespace CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower.ZeroError

noncomputable section

/-- The vertices: four per group, and the extra ones. -/
abbrev ZV (k r : ℕ) := (Fin (2 * k) × Fin 4) ⊕ Fin r

section Graph

variable {k r : ℕ}

/-- The block on a pair `i < j`: the block of the input on an unprotected pair, `K_{4,4}` on a
protected one, with `cnt` perfect matchings deleted when the two positions agree. -/
def blk (r : ℕ) (h : Noise k) (i j : Fin (2 * k)) : Fin 4 → Fin 4 → Bool :=
  if hp : i < j ∧ ¬ prot i j then (h ⟨(i, j), hp⟩).1
  else if pos i = pos j then cutMatch (cnt r (pos i)) else fun _ _ => true

/-- The adjacency of the hard graph. -/
def zadj (h : Noise k) (S : Finset (Fin (2 * k))) : ZV k r → ZV k r → Bool
  | .inl (i, p), .inl (j, q) =>
      if i = j then inner (decide (i ∈ S)) p q
      else if i < j then blk r h i j p q else blk r h j i q p
  | .inl (i, _), .inr x => alloc x (pos i)
  | .inr x, .inl (j, _) => alloc x (pos j)
  | .inr _, .inr _ => false

theorem zadj_symm (h : Noise k) (S : Finset (Fin (2 * k))) (u v : ZV k r) :
    zadj h S u v = zadj h S v u := by
  rcases u with ⟨i, p⟩ | x <;> rcases v with ⟨j, q⟩ | y
  · by_cases hij : i = j
    · subst hij
      simp only [zadj, ite_true]
      exact inner_symm _ _ _
    · have hji : ¬ j = i := fun e => hij e.symm
      simp only [zadj, hij, hji, ite_false]
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · simp [hlt, not_lt_of_gt hlt]
      · simp [hlt, not_lt_of_gt hlt]
  · rfl
  · rfl
  · rfl

theorem zadj_self (h : Noise k) (S : Finset (Fin (2 * k))) (u : ZV k r) :
    zadj h S u u = false := by
  rcases u with ⟨i, p⟩ | x
  · simp only [zadj, ite_true]
    exact inner_self _ _
  · rfl

/-- **The hard graph** on groups and extra vertices. -/
def zgraph (h : Noise k) (S : Finset (Fin (2 * k))) : SimpleGraph (ZV k r) where
  Adj u v := zadj h S u v = true
  symm := ⟨fun u v huv => by rw [zadj_symm]; exact huv⟩
  loopless := ⟨fun u hu => by rw [zadj_self] at hu; exact absurd hu (by simp)⟩

theorem zgraph_adj (h : Noise k) (S : Finset (Fin (2 * k))) (u v : ZV k r) :
    (zgraph h S).Adj u v ↔ zadj h S u v = true := Iff.rfl

/-! ### Cuts as quadratic forms -/

/-- The cut of the shore with indicator `X` for the adjacency `a`. -/
def cutQ {V : Type} [Fintype V] (X : V → ℤ) (a : V → V → Bool) : ℤ :=
  ∑ u, ∑ v, X u * (1 - X v) * b2z (a u v)

/-- The undirected contribution of one block to a cut. -/
def pairTerm (X : ZV k r → ℤ) (i j : Fin (2 * k)) (M : Fin 4 → Fin 4 → Bool) : ℤ :=
  ∑ p, ∑ q, b2z (M p q) * (X (.inl (i, p)) * (1 - X (.inl (j, q))) +
    X (.inl (j, q)) * (1 - X (.inl (i, p))))

/-- The contribution of the inside of one group. -/
def innerTerm (X : ZV k r → ℤ) (i : Fin (2 * k)) (s : Bool) : ℤ :=
  ∑ p, ∑ q, X (.inl (i, p)) * (1 - X (.inl (i, q))) * b2z (inner s p q)

/-- The contribution of the extra vertices. -/
def extraTerm (X : ZV k r → ℤ) : ℤ :=
  ∑ g : Fin (2 * k) × Fin 4, ∑ x : Fin r, b2z (alloc x (pos g.1)) *
    (X (.inl g) * (1 - X (.inr x)) + X (.inr x) * (1 - X (.inl g)))

/-- A double sum over distinct indices is a sum over ordered pairs `i < j` of both orders. -/
theorem sum_offdiag {n : ℕ} {R : Type} [AddCommMonoid R] (F : Fin n → Fin n → R) :
    ∑ i, ∑ j, (if i = j then 0 else F i j) =
      ∑ i, ∑ j, if i < j then F i j + F j i else 0 := by
  have h₁ : ∀ i j : Fin n, (if i = j then 0 else F i j) =
      (if i < j then F i j else 0) + (if j < i then F i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, ne_of_lt h, not_lt_of_gt h]
    · simp [h]
    · simp [h, (ne_of_lt h).symm, not_lt_of_gt h]
  simp only [h₁, Finset.sum_add_distrib]
  have h₂ : ∑ i, ∑ j, (if j < i then F i j else 0) = ∑ i, ∑ j, if i < j then F j i else 0 :=
    Finset.sum_comm
  rw [h₂, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- **The cut as a sum over groups, pairs of groups and extra vertices.** -/
theorem cutQ_zadj (X : ZV k r → ℤ) (h : Noise k) (S : Finset (Fin (2 * k))) :
    cutQ X (zadj h S) = ∑ i, innerTerm X i (decide (i ∈ S)) +
      (∑ i, ∑ j, if i < j then pairTerm X i j (blk r h i j) else 0) + extraTerm X := by
  -- the ordered contribution of a pair of groups
  set F : Fin (2 * k) → Fin (2 * k) → ℤ := fun i j => ∑ p, ∑ q,
    X (.inl (i, p)) * (1 - X (.inl (j, q))) *
      b2z (if i < j then blk r h i j p q else blk r h j i q p) with hF
  have hold : ∑ u : Fin (2 * k) × Fin 4, ∑ v : Fin (2 * k) × Fin 4,
      X (.inl u) * (1 - X (.inl v)) * b2z (zadj (r := r) h S (.inl u) (.inl v)) =
      ∑ i, innerTerm X i (decide (i ∈ S)) + ∑ i, ∑ j, (if i = j then 0 else F i j) := by
    rw [Fintype.sum_prod_type]
    have hi : ∀ i, ∑ p, ∑ v : Fin (2 * k) × Fin 4,
        X (.inl (i, p)) * (1 - X (.inl v)) * b2z (zadj (r := r) h S (.inl (i, p)) (.inl v)) =
        innerTerm X i (decide (i ∈ S)) + ∑ j, (if i = j then 0 else F i j) := by
      intro i
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      have hj : ∀ j, ∑ p, ∑ q, X (.inl (i, p)) * (1 - X (.inl (j, q))) *
          b2z (zadj (r := r) h S (.inl (i, p)) (.inl (j, q))) =
          (if j = i then innerTerm X i (decide (i ∈ S)) else 0) +
            (if i = j then 0 else F i j) := by
        intro j
        by_cases hij : i = j
        · subst hij
          simp [zadj, innerTerm]
        · have hji : ¬ j = i := fun e => hij e.symm
          simp [zadj, hij, hji, hF]
      simp only [hj, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [hi, Finset.sum_add_distrib]
  have hpair : ∀ i j, (if i < j then F i j + F j i else 0) =
      if i < j then pairTerm X i j (blk r h i j) else 0 := by
    intro i j
    by_cases hij : i < j
    · simp only [hij, ite_true, hF, not_lt_of_gt hij, ite_false, pairTerm]
      rw [Finset.sum_comm (f := fun p q => X (.inl (j, p)) * (1 - X (.inl (i, q))) *
        b2z (blk r h i j q p)), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => by ring
    · simp [hij]
  have hextra : (∑ u : Fin (2 * k) × Fin 4, ∑ x : Fin r,
        X (.inl u) * (1 - X (.inr x)) * b2z (zadj (r := r) h S (.inl u) (.inr x))) +
      (∑ x : Fin r, ∑ u : Fin (2 * k) × Fin 4,
        X (.inr x) * (1 - X (.inl u)) * b2z (zadj (r := r) h S (.inr x) (.inl u))) =
      extraTerm X := by
    rw [Finset.sum_comm (f := fun (x : Fin r) (u : Fin (2 * k) × Fin 4) =>
      X (.inr x) * (1 - X (.inl u)) * b2z (zadj (r := r) h S (.inr x) (.inl u))),
      ← Finset.sum_add_distrib, extraTerm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    change X (.inl u) * (1 - X (.inr x)) * b2z (alloc x (pos u.1)) +
      X (.inr x) * (1 - X (.inl u)) * b2z (alloc x (pos u.1)) = _
    ring
  have hxx : ∑ x : Fin r, ∑ y : Fin r,
      X (.inr x) * (1 - X (.inr y)) * b2z (zadj (k := k) h S (.inr x) (.inr y)) = 0 := by
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    change _ * b2z false = 0
    rw [b2z_false, mul_zero]
  rw [cutQ]
  simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]
  rw [hxx, hold, sum_offdiag]
  simp only [hpair]
  rw [← hextra]
  ring

/-- The relative contribution of a block on a pair. -/
def pairCoef (X : ZV k r → ℤ) (i j : Fin (2 * k)) (B : Block) : ℤ :=
  pairTerm X i j B.1 - pairTerm X i j B₀.1

theorem pairCoef_zero (X : ZV k r → ℤ) (i j : Fin (2 * k)) : pairCoef X i j B₀ = 0 := sub_self _

/-- The first switch coordinate `x_i - z_i` of a group. -/
def uC (X : ZV k r → ℤ) (i : Fin (2 * k)) : ℤ := X (.inl (i, 0)) - X (.inl (i, 2))

/-- The second switch coordinate `x_i - y_i` of a group. -/
def vC (X : ZV k r → ℤ) (i : Fin (2 * k)) : ℤ := X (.inl (i, 0)) - X (.inl (i, 1))

/-- **The distinguished block `B₊`** changes the cut by `2 u_i v_j`. -/
theorem pairCoef_Bp (X : ZV k r → ℤ) (i j : Fin (2 * k)) :
    pairCoef X i j Bp = 2 * uC X i * vC X j := by
  simp only [pairCoef, pairTerm, Bp, B₀, Fin.sum_univ_four, uC, vC]
  simp
  ring

/-- **The distinguished block `B₋`** changes the cut by `2 u_j v_i`. -/
theorem pairCoef_Bm (X : ZV k r → ℤ) (i j : Fin (2 * k)) :
    pairCoef X i j Bm = 2 * uC X j * vC X i := by
  simp only [pairCoef, pairTerm, Bm, B₀, Fin.sum_univ_four, uC, vC]
  simp
  ring

/-- **A switch** changes the cut by `-2 u_i v_i`. -/
theorem innerTerm_switch (X : ZV k r → ℤ) (hX : ∀ u, X u = 0 ∨ X u = 1) (i : Fin (2 * k)) :
    innerTerm X i true - innerTerm X i false = -2 * uC X i * vC X i := by
  have hsq : X (.inl (i, 0)) * X (.inl (i, 0)) = X (.inl (i, 0)) := by
    rcases hX (.inl (i, 0)) with h | h <;> simp [h]
  simp only [innerTerm, inner, Fin.sum_univ_four, uC, vC]
  simp
  linear_combination 2 * hsq

/-- The known part of a cut: all blocks `B₀`, no switch. -/
def zbase (X : ZV k r → ℤ) : ℤ := cutQ X (zadj (fun _ => B₀) ∅)

/-- **The cut on every shore**: the known part, plus one term per unprotected pair that depends on
its own block only, plus `-2 u_i v_i` for every switched group. -/
theorem zcut_eq (X : ZV k r → ℤ) (hX : ∀ u, X u = 0 ∨ X u = 1) (h : Noise k)
    (S : Finset (Fin (2 * k))) :
    cutQ X (zadj h S) = zbase X + ∑ e : UPairs k, pairCoef X e.1.1 e.1.2 (h e) +
      ∑ i, if i ∈ S then -2 * uC X i * vC X i else 0 := by
  have hpairs : (∑ i, ∑ j, if i < j then pairTerm X i j (blk r h i j) else 0) =
      (∑ i, ∑ j, if i < j then pairTerm X i j (blk r (fun _ => B₀) i j) else 0) +
        ∑ e : UPairs k, pairCoef X e.1.1 e.1.2 (h e) := by
    have hsub : ∑ e : UPairs k, pairCoef X e.1.1 e.1.2 (h e) =
        ∑ i, ∑ j, if hp : i < j ∧ ¬ prot i j then pairCoef X i j (h ⟨(i, j), hp⟩) else 0 := by
      rw [← Fintype.sum_prod_type' (f := fun i j =>
        if hp : i < j ∧ ¬ prot i j then pairCoef X i j (h ⟨(i, j), hp⟩) else 0)]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p : Fin (2 * k) × Fin (2 * k) => p.1 < p.2 ∧ ¬ prot p.1 p.2)]
      have hz : ∑ p ∈ Finset.univ.filter
          (fun p : Fin (2 * k) × Fin (2 * k) => ¬ (p.1 < p.2 ∧ ¬ prot p.1 p.2)),
          (if hp : p.1 < p.2 ∧ ¬ prot p.1 p.2 then
            pairCoef X p.1 p.2 (h ⟨(p.1, p.2), hp⟩) else 0) = 0 :=
        Finset.sum_eq_zero fun p hp => dite_eq_right (Finset.mem_filter.mp hp).2
      rw [hz, add_zero]
      symm
      refine (Finset.sum_subtype (F := (inferInstance : Fintype (UPairs k))) (Finset.univ.filter
        (fun p : Fin (2 * k) × Fin (2 * k) => p.1 < p.2 ∧ ¬ prot p.1 p.2))
        (p := fun p => p.1 < p.2 ∧ ¬ prot p.1 p.2) (by simp)
        (fun p => if hp : p.1 < p.2 ∧ ¬ prot p.1 p.2 then
          pairCoef X p.1 p.2 (h ⟨(p.1, p.2), hp⟩) else 0)).trans ?_
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [dite_eq_left e.2]
    rw [hsub, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · by_cases hp : prot i j
      · simp [blk, hij, hp]
      · simp [blk, hij, hp, pairCoef]
    · simp [hij]
  have hinner : ∑ i, innerTerm X i (decide (i ∈ S)) =
      ∑ i, innerTerm X i (decide (i ∈ (∅ : Finset (Fin (2 * k))))) +
        ∑ i, if i ∈ S then -2 * uC X i * vC X i else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · have := innerTerm_switch X hX i
      simp only [hi, decide_true, ite_true, Finset.notMem_empty, decide_false]
      linarith
    · simp [hi]
  rw [zbase, cutQ_zadj, cutQ_zadj, hpairs, hinner]
  ring

/-! ### Degrees -/

/-- The degree of a vertex. -/
theorem zgraph_degree_old (hk : 34 ≤ k) (hr : r ≤ 7) (h : Noise k) (S : Finset (Fin (2 * k)))
    (i : Fin (2 * k)) (p : Fin 4) :
    ∑ v, b2z (zadj (r := r) h S (.inl (i, p)) v) =
      dP k - (if i ∈ S ∧ p = 0 then 2 else 0) := by
  have hc := cnt_le hk hr (pos i)
  have hpair : ∀ j, j ≠ i → ∑ q, b2z (zadj (r := r) h S (.inl (i, p)) (.inl (j, q))) =
      2 + (if prot i j ∨ prot j i then 2 else 0) -
        (if (prot i j ∨ prot j i) ∧ pos i = pos j then (cnt r (pos i) : ℤ) else 0) := by
    intro j hji
    have hij : ¬ i = j := fun e => hji e.symm
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hnp : ¬ prot j i := fun hp => absurd (prot_lt hp) (not_lt_of_gt hlt)
      have hz : ∀ q, zadj (r := r) h S (.inl (i, p)) (.inl (j, q)) = blk r h i j p q := fun q => by
        simp [zadj, hij, hlt]
      simp only [hz, hnp, or_false]
      by_cases hp : prot i j
      · by_cases hps : pos i = pos j
        · have hb : blk r h i j = cutMatch (cnt r (pos i)) := by simp [blk, hp, hps]
          rw [hb, cutMatch_row _ hc]
          simp [hp, hps]
        · have hb : blk r h i j = fun _ _ => true := by simp [blk, hp, hps]
          rw [hb]
          simp [hp, hps]
      · have hb : blk r h i j = (h ⟨(i, j), hlt, hp⟩).1 := by simp [blk, hlt, hp]
        rw [hb, (h ⟨(i, j), hlt, hp⟩).2.1 p]
        simp [hp]
    · have hnp : ¬ prot i j := fun hp => absurd (prot_lt hp) (not_lt_of_gt hlt)
      have hz : ∀ q, zadj (r := r) h S (.inl (i, p)) (.inl (j, q)) = blk r h j i q p := fun q => by
        simp [zadj, hij, not_lt_of_gt hlt]
      simp only [hz, hnp, false_or]
      by_cases hp : prot j i
      · by_cases hps : pos i = pos j
        · have hb : blk r h j i = cutMatch (cnt r (pos i)) := by simp [blk, hp, hps]
          rw [hb, cutMatch_col _ hc]
          simp [hp, hps]
        · have hps' : ¬ pos j = pos i := fun e => hps e.symm
          have hb : blk r h j i = fun _ _ => true := by simp [blk, hp, hps']
          rw [hb]
          simp [hp, hps]
      · have hb : blk r h j i = (h ⟨(j, i), hlt, hp⟩).1 := by simp [blk, hlt, hp]
        rw [hb, (h ⟨(j, i), hlt, hp⟩).2.2 p]
        simp [hp]
  have hself : ∑ q, b2z (zadj (r := r) h S (.inl (i, p)) (.inl (i, q))) =
      2 - (if i ∈ S ∧ p = 0 then 2 else 0) := by
    simp only [zadj, ite_true]
    rw [inner_sum]
    simp
  have hext : ∑ x : Fin r, b2z (zadj (r := r) h S (.inl (i, p)) (.inr x)) = cnt r (pos i) :=
    sum_alloc_extra (pos i)
  have hnot : ¬ prot i i := fun hp => absurd (prot_lt hp) (lt_irrefl _)
  have hsum : ∑ j ∈ Finset.univ.erase i,
      ∑ q, b2z (zadj (r := r) h S (.inl (i, p)) (.inl (j, q))) =
      2 * (2 * (k : ℤ) - 1) + 2 * DP k - cnt r (pos i) := by
    rw [Finset.sum_congr rfl fun j hj => hpair j (Finset.ne_of_mem_erase hj),
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have e₁ : ∑ j ∈ Finset.univ.erase i, (if prot i j ∨ prot j i then (2 : ℤ) else 0) =
        2 * DP k := by
      rw [Finset.sum_erase _ (by simp [hnot]), ← Finset.sum_filter, Finset.sum_const,
        card_prot hk i, nsmul_eq_mul, mul_comm]
    have e₂ : ∑ j ∈ Finset.univ.erase i,
        (if (prot i j ∨ prot j i) ∧ pos i = pos j then (cnt r (pos i) : ℤ) else 0) =
        cnt r (pos i) := by
      rw [Finset.sum_erase _ (by simp [hnot]), ← Finset.sum_filter, Finset.sum_const,
        card_prot_same i, one_smul]
    rw [e₁, e₂, nsmul_eq_mul]
    have hk1 : 1 ≤ 2 * k := by omega
    push_cast [Nat.cast_sub hk1]
    ring
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    hself, hsum, hext]
  have hd := dP_eq k
  have hd' : (dP k : ℤ) = 4 * k + 2 * DP k := by exact_mod_cast hd
  rw [hd']
  ring

/-- The degree of an extra vertex. -/
theorem zgraph_degree_extra (hk : 34 ≤ k) (h : Noise k) (S : Finset (Fin (2 * k)))
    (x : Fin r) : ∑ v, b2z (zadj (k := k) h S (.inr x) v) = dP k := by
  have h₁ : ∑ u : Fin (2 * k) × Fin 4, b2z (zadj (k := k) h S (.inr x) (.inl u)) =
      ∑ u : Fin (2 * k) × Fin 4, b2z (alloc x (pos u.1)) := rfl
  have h₂ : ∑ y : Fin r, b2z (zadj (k := k) h S (.inr x) (.inr y)) = 0 :=
    Finset.sum_eq_zero fun y _ => rfl
  rw [Fintype.sum_sum_type, h₁, h₂, add_zero, Fintype.sum_prod_type]
  have h₃ : ∑ i : Fin (2 * k), b2z (alloc x (pos i)) = 2 * hP k := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have e : ∀ (s : Fin 2) (a : Fin k), pos (finProdFinEquiv (s, a)) = a := fun s a =>
      pos_grp s a
    simp only [e, sum_alloc hk x]
    simp
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, h₃, dP]
  push_cast
  ring

end Graph

end

end CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower.ZeroError
