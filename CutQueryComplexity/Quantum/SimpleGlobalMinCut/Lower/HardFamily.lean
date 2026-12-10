import CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower.Basic
import CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower.Basic

set_option autoImplicit false

/-! # The three-layer hard graphs

Write `n = ⌊N/6⌋` and `r = N mod 6`. The vertices are `(a, i)` with `a ∈ ℤ/3`, `i < n`, and a public
clique of size `3n + r`. An input `H` gives each pair `i < j` one of three symbols (no move, `i → j`,
`j → i`), which define the off-diagonal entries of a Boolean matrix `B` with `B_ij B_ji = 0`; the
diagonal of `B` is one except at the mark `c`.

Start with a clique on each layer. For `B_ij = 1`, `i ≠ j`, delete `{(a,i), (a,j)}` from every layer
and add `{(a,i), (a+1,j)}` for every `a`. For `B_ii = 1` add `{(a,i), (a+1,i)}`. Join everything to
the public clique.

* `hardGraph_cut`: the exact signed cut identity on every shore;
* `hardInput_mincutValue`, `hardInput_isMinCut_value`: for `N ≥ 6` (that is, `n ≥ 1`), the minimum
  cut is `4n + r + 1` unmarked and `4n + r - 1` marked.
-/

open CutQueryComplexity QuantumQueryComplexity

namespace CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower

noncomputable section
open scoped Classical

/-- Unordered pairs of logical indices, as `i < j`. -/
abbrev UPair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- The vertices: three layers and a public clique. -/
abbrev Vtx (n r : ℕ) := (Fin 3 × Fin n) ⊕ Fin (3 * n + r)

theorem card_Vtx (N : ℕ) : Fintype.card (Vtx (N / 6) (N % 6)) = N := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

/-- The identification of the vertices with `Fin N`. -/
def vEquiv (N : ℕ) : Vtx (N / 6) (N % 6) ≃ Fin N := Fintype.equivFinOfCardEq (card_Vtx N)

section Matrix

variable {n : ℕ}

/-- The off-diagonal entries chosen by an input. -/
def offB (H : UPair n → Fin 3) (i j : Fin n) : ℤ :=
  if h : i < j then (if H ⟨(i, j), h⟩ = 1 then 1 else 0)
  else if h' : j < i then (if H ⟨(j, i), h'⟩ = 2 then 1 else 0) else 0

theorem offB_zero_or_one (H : UPair n → Fin 3) (i j : Fin n) :
    offB H i j = 0 ∨ offB H i j = 1 := by
  unfold offB
  split_ifs <;> simp

theorem offB_mul_swap (H : UPair n → Fin 3) (i j : Fin n) :
    offB H i j * offB H j i = 0 := by
  unfold offB
  rcases lt_trichotomy i j with h | h | h
  · have h' : ¬ j < i := not_lt_of_gt h
    simp only [h, h', dite_true, dite_false]
    by_cases h₁ : H ⟨(i, j), h⟩ = 1
    · have h₂ : H ⟨(i, j), h⟩ ≠ 2 := by rw [h₁]; decide
      simp [h₂]
    · simp [h₁]
  · subst h
    simp
  · have h' : ¬ i < j := not_lt_of_gt h
    simp only [h, h', dite_true, dite_false]
    by_cases h₁ : H ⟨(j, i), h⟩ = 1
    · have h₂ : H ⟨(j, i), h⟩ ≠ 2 := by rw [h₁]; decide
      simp [h₂]
    · simp [h₁]

/-- The matrix `B` of an input and a mark: the diagonal is one except at the mark. -/
def Bmat (H : UPair n → Fin 3) (c : Option (Fin n)) (i j : Fin n) : ℤ :=
  if i = j then (if c = some i then 0 else 1) else offB H i j

theorem Bmat_zero_or_one (H : UPair n → Fin 3) (c : Option (Fin n)) (i j : Fin n) :
    Bmat H c i j = 0 ∨ Bmat H c i j = 1 := by
  unfold Bmat
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact offB_zero_or_one H i j

theorem Bmat_mul_swap (H : UPair n → Fin 3) (c : Option (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    Bmat H c i j * Bmat H c j i = 0 := by
  simp only [Bmat, hij, Ne.symm hij, ite_false]
  exact offB_mul_swap H i j

/-- Adjacency between layer vertices for a Boolean matrix `B`. -/
def layerAdj (B : Fin n → Fin n → ℤ) (u v : Fin 3 × Fin n) : Prop :=
  if u.1 = v.1 then u.2 ≠ v.2 ∧ B u.2 v.2 = 0 ∧ B v.2 u.2 = 0
  else if v.1 = u.1 + 1 then B u.2 v.2 = 1
  else B v.2 u.2 = 1

theorem layerAdj_symm (B : Fin n → Fin n → ℤ) {u v : Fin 3 × Fin n} (h : layerAdj B u v) :
    layerAdj B v u := by
  obtain ⟨a, i⟩ := u
  obtain ⟨b, j⟩ := v
  unfold layerAdj at h ⊢
  simp only at h ⊢
  by_cases hab : a = b
  · subst hab
    simp only [ite_true] at h ⊢
    exact ⟨Ne.symm h.1, h.2.2, h.2.1⟩
  · have hba : b ≠ a := Ne.symm hab
    simp only [hab, hba, ite_false] at h ⊢
    have key : ∀ x y : Fin 3, x ≠ y → (y = x + 1 ↔ ¬ x = y + 1) := by decide
    by_cases h₁ : b = a + 1
    · have h₂ : ¬ a = b + 1 := (key a b hab).mp h₁
      simp only [h₁, ite_true] at h
      simp only [h₂, ite_false]
      exact h
    · have h₂ : a = b + 1 := by
        by_contra h₂
        exact h₁ ((key a b hab).mpr h₂)
      simp only [h₁, ite_false] at h
      simp only [h₂, ite_true]
      exact h

theorem layerAdj_irrefl (B : Fin n → Fin n → ℤ) (u : Fin 3 × Fin n) : ¬ layerAdj B u u := by
  simp [layerAdj]

variable {r : ℕ}

/-- The gadget on the internal vertex type. -/
def gadget (B : Fin n → Fin n → ℤ) : SimpleGraph (Vtx n r) where
  Adj p q := match p, q with
    | .inl u, .inl v => layerAdj B u v
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr x, .inr y => x ≠ y
  symm := ⟨by
    rintro (u | x) (v | y) h
    · exact layerAdj_symm B h
    · trivial
    · trivial
    · exact Ne.symm h⟩
  loopless := ⟨by
    rintro (u | x) h
    · exact layerAdj_irrefl B u h
    · exact h rfl⟩

/-- The edge indicator of the gadget. -/
def wt (B : Fin n → Fin n → ℤ) (p q : Vtx n r) : ℤ := if (gadget B).Adj p q then 1 else 0

/-- The cut of the shore with indicator `X` in the gadget. -/
def cutForm (X : Vtx n r → ℤ) (B : Fin n → Fin n → ℤ) : ℤ :=
  ∑ p, ∑ q, X p * (1 - X q) * wt B p q

/-- The change of a layer edge indicator from the zero matrix. -/
theorem wt_gap (B : Fin n → Fin n → ℤ) (hB : ∀ i j, B i j = 0 ∨ B i j = 1)
    (hx : ∀ i j, i ≠ j → B i j * B j i = 0) (a b : Fin 3) (i j : Fin n) :
    wt (r := r) B (.inl (a, i)) (.inl (b, j)) - wt (r := r) 0 (.inl (a, i)) (.inl (b, j)) =
      if a = b then (if i = j then 0 else -(B i j + B j i))
      else if b = a + 1 then B i j else B j i := by
  have hw : ∀ B' : Fin n → Fin n → ℤ, wt (r := r) B' (.inl (a, i)) (.inl (b, j)) =
      if layerAdj B' (a, i) (b, j) then 1 else 0 := fun _ => rfl
  rw [hw, hw]
  by_cases hab : a = b
  · subst hab
    by_cases hij : i = j
    · subst hij
      simp [layerAdj]
    · have h₁ := hB i j
      have h₂ := hB j i
      have h₃ := hx i j hij
      simp only [layerAdj, ite_true, Pi.zero_apply, hij, ite_false]
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> simp_all
  · simp only [layerAdj, hab, ite_false, Pi.zero_apply]
    by_cases hb : b = a + 1
    · simp only [hb, ite_true]
      rcases hB i j with h | h <;> simp [h]
    · simp only [hb, ite_false]
      rcases hB j i with h | h <;> simp [h]

/-- **The signed cut identity for the gadget.** For a shore indicator `X` and a Boolean matrix `B`
with `B_ij B_ji = 0` off the diagonal. -/
theorem cutForm_eq (X : Vtx n r → ℤ) (hX : ∀ p, X p = 0 ∨ X p = 1) (B : Fin n → Fin n → ℤ)
    (hB : ∀ i j, B i j = 0 ∨ B i j = 1) (hx : ∀ i j, i ≠ j → B i j * B j i = 0) :
    cutForm X B = cutForm X 0 + 2 * ∑ i, ∑ j, B i j *
      ∑ a : Fin 3, X (.inl (a, i)) * (X (.inl (a, j)) - X (.inl (a + 1, j))) := by
  set y : Fin 3 → Fin n → ℤ := fun a i => X (.inl (a, i)) with hy
  have hsq : ∀ a i, y a i * y a i = y a i := by
    intro a i
    rcases hX (.inl (a, i)) with h | h <;> simp [hy, h]
  -- only the layer block depends on `B`
  have hgap : cutForm X B - cutForm X 0 =
      ∑ a, ∑ i, ∑ b, ∑ j, y a i * (1 - y b j) *
        (if a = b then (if i = j then 0 else -(B i j + B j i))
          else if b = a + 1 then B i j else B j i) := by
    have hsplit : ∀ B' : Fin n → Fin n → ℤ, cutForm X B' =
        (∑ u : Fin 3 × Fin n, ∑ v : Fin 3 × Fin n, X (.inl u) * (1 - X (.inl v)) *
            wt (r := r) B' (.inl u) (.inl v)) +
          ((∑ u : Fin 3 × Fin n, ∑ x, X (.inl u) * (1 - X (.inr x)) * 1) +
            (∑ x, ∑ v : Fin 3 × Fin n, X (.inr x) * (1 - X (.inl v)) * 1) +
            (∑ x, ∑ z, X (.inr x) * (1 - X (.inr z)) * (if x ≠ z then 1 else 0))) := by
      intro B'
      have h₁ : ∀ (u : Fin 3 × Fin n) (x : Fin (3 * n + r)),
          wt B' (.inl u) (.inr x) = 1 := fun _ _ => ite_eq_left trivial
      have h₂ : ∀ (x : Fin (3 * n + r)) (v : Fin 3 × Fin n),
          wt B' (.inr x) (.inl v) = 1 := fun _ _ => ite_eq_left trivial
      have h₃ : ∀ (x z : Fin (3 * n + r)),
          wt B' (.inr x) (.inr z) = if x ≠ z then 1 else 0 := by
        intro x z
        by_cases h : x = z
        · subst h
          simp [wt]
        · have hadj : (gadget (r := r) B').Adj (.inr x) (.inr z) := h
          simp [wt, hadj, h]
      simp only [cutForm, Fintype.sum_sum_type, Finset.sum_add_distrib, h₁, h₂, h₃]
      ring
    rw [hsplit B, hsplit 0, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
    rw [wt_gap B hB hx]
  -- the per-pair expansion
  set Y : Fin n → Fin n → ℤ := fun i j => ∑ a, y a i * (1 - y a j) with hY
  set Ψ : Fin n → Fin n → ℤ := fun i j => ∑ a : Fin 3, y a i * (1 - y (a + 1) j) with hΨ
  set Φ : Fin n → Fin n → ℤ := fun i j => ∑ a : Fin 3, y a i * (1 - y (a + 2) j) with hΦ
  have hT : ∀ i j, ∑ a, ∑ b, y a i * (1 - y b j) *
      (if a = b then (if i = j then 0 else -(B i j + B j i))
        else if b = a + 1 then B i j else B j i) =
      (if i = j then 0 else -(B i j + B j i)) * Y i j + B i j * Ψ i j + B j i * Φ i j := by
    intro i j
    have e01 : (0 : Fin 3) + 1 = 1 := by decide
    have e11 : (1 : Fin 3) + 1 = 2 := by decide
    have e21 : (2 : Fin 3) + 1 = 0 := by decide
    have e02 : (0 : Fin 3) + 2 = 2 := by decide
    have e12 : (1 : Fin 3) + 2 = 0 := by decide
    have e22 : (2 : Fin 3) + 2 = 1 := by decide
    simp only [hY, hΨ, hΦ, Fin.sum_univ_three, e01, e11, e21, e02, e12, e22]
    have n01 : ¬ (0 : Fin 3) = 1 := by decide
    have n02 : ¬ (0 : Fin 3) = 2 := by decide
    have n10 : ¬ (1 : Fin 3) = 0 := by decide
    have n12 : ¬ (1 : Fin 3) = 2 := by decide
    have n20 : ¬ (2 : Fin 3) = 0 := by decide
    have n21 : ¬ (2 : Fin 3) = 1 := by decide
    simp only [n01, n02, n10, n12, n20, n21, ite_true, ite_false]
    ring
  have hreorder : ∑ a, ∑ i, ∑ b, ∑ j, y a i * (1 - y b j) *
      (if a = b then (if i = j then 0 else -(B i j + B j i))
        else if b = a + 1 then B i j else B j i) =
      ∑ i, ∑ j, ∑ a, ∑ b, y a i * (1 - y b j) *
        (if a = b then (if i = j then 0 else -(B i j + B j i))
          else if b = a + 1 then B i j else B j i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc ∑ a, ∑ b, ∑ j, y a i * (1 - y b j) *
          (if a = b then (if i = j then 0 else -(B i j + B j i))
            else if b = a + 1 then B i j else B j i)
        = ∑ a, ∑ j, ∑ b, y a i * (1 - y b j) *
          (if a = b then (if i = j then 0 else -(B i j + B j i))
            else if b = a + 1 then B i j else B j i) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hswap : ∀ F : Fin n → Fin n → ℤ, ∑ i, ∑ j, B j i * F i j = ∑ i, ∑ j, B i j * F j i := by
    intro F
    exact Finset.sum_comm
  have hd : ∑ i, ∑ j, (if i = j then 0 else -(B i j + B j i)) * Y i j =
      ∑ i, ∑ j, B i j * (if i = j then 0 else -Y i j - Y j i) := by
    have h₁ : ∀ i j, (if i = j then 0 else -(B i j + B j i)) * Y i j =
        B i j * (if i = j then 0 else -Y i j) + B j i * (if i = j then 0 else -Y i j) := by
      intro i j
      split_ifs <;> ring
    simp only [h₁, Finset.sum_add_distrib]
    rw [hswap (fun i j => if i = j then 0 else -Y i j), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      simp
    · have hji : ¬ j = i := fun h => hij h.symm
      simp only [hij, hji, ite_false]
      ring
  have hcoef : ∀ i j, (if i = j then 0 else -Y i j - Y j i) + Ψ i j + Φ j i =
      2 * ∑ a : Fin 3, y a i * (y a j - y (a + 1) j) := by
    intro i j
    have e01 : (0 : Fin 3) + 1 = 1 := by decide
    have e11 : (1 : Fin 3) + 1 = 2 := by decide
    have e21 : (2 : Fin 3) + 1 = 0 := by decide
    have e02 : (0 : Fin 3) + 2 = 2 := by decide
    have e12 : (1 : Fin 3) + 2 = 0 := by decide
    have e22 : (2 : Fin 3) + 2 = 1 := by decide
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, hΨ, hΦ, Fin.sum_univ_three, e01, e11, e21, e02, e12, e22]
      linear_combination (-2) * hsq 0 i - 2 * hsq 1 i - 2 * hsq 2 i
    · simp only [hij, ite_false, hY, hΨ, hΦ, Fin.sum_univ_three, e01, e11, e21, e02, e12, e22]
      ring
  have htotal : cutForm X B - cutForm X 0 = 2 * ∑ i, ∑ j, B i j *
      ∑ a : Fin 3, y a i * (y a j - y (a + 1) j) := by
    rw [hgap, hreorder]
    simp only [hT, Finset.sum_add_distrib]
    rw [hd, hswap Φ, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hcoef i j
    calc B i j * (if i = j then 0 else -Y i j - Y j i) + B i j * Ψ i j + B i j * Φ j i
        = B i j * ((if i = j then 0 else -Y i j - Y j i) + Ψ i j + Φ j i) := by ring
      _ = 2 * (B i j * ∑ a : Fin 3, y a i * (y a j - y (a + 1) j)) := by rw [this]; ring
  linarith

end Matrix

section Graph

variable (N : ℕ)

/-- **The hard simple graph** of an input and a mark, on `Fin N`. -/
def hardSimple (H : UPair (N / 6) → Fin 3) (c : Option (Fin (N / 6))) : SimpleGraph (Fin N) :=
  SimpleGraph.comap (vEquiv N).symm (gadget (Bmat H c))

variable {N}

theorem hardSimple_adj (H : UPair (N / 6) → Fin 3) (c : Option (Fin (N / 6)))
    (p q : Vtx (N / 6) (N % 6)) :
    (hardSimple N H c).Adj (vEquiv N p) (vEquiv N q) ↔ (gadget (Bmat H c)).Adj p q := by
  simp [hardSimple]

/-- The hard graph is connected: a public vertex is adjacent to every other vertex. -/
theorem hardSimple_connected (hN : 1 ≤ N / 6) (H : UPair (N / 6) → Fin 3)
    (c : Option (Fin (N / 6))) : (hardSimple N H c).Connected := by
  set x₀ : Fin (3 * (N / 6) + N % 6) := ⟨0, by omega⟩ with hx₀
  set p₀ : Fin N := vEquiv N (.inr x₀) with hp₀
  have hreach : ∀ s, (hardSimple N H c).Reachable s p₀ := by
    intro s
    by_cases hs : s = p₀
    · rw [hs]
    · refine SimpleGraph.Adj.reachable ?_
      obtain ⟨p, rfl⟩ := (vEquiv N).surjective s
      rw [hp₀, hardSimple_adj]
      rcases p with u | x
      · trivial
      · intro h
        apply hs
        rw [hp₀, show x = x₀ from h]
  have : Nonempty (Fin N) := ⟨p₀⟩
  exact { preconnected := fun u v => (hreach u).trans (hreach v).symm }

/-- **A hard input**: the hard graph as a connected input. -/
def hardInput (hN : 1 ≤ N / 6) (H : UPair (N / 6) → Fin 3) (c : Option (Fin (N / 6))) :
    ConnectedInput N :=
  ⟨hardSimple N H c, hardSimple_connected hN H c⟩

/-- The membership bits of a shore on the internal vertices. -/
def xbit (S : Finset (Fin N)) (p : Vtx (N / 6) (N % 6)) : ℤ := if vEquiv N p ∈ S then 1 else 0

theorem xbit_zero_or_one (S : Finset (Fin N)) (p : Vtx (N / 6) (N % 6)) :
    xbit S p = 0 ∨ xbit S p = 1 := by
  unfold xbit
  split_ifs <;> simp

/-- The known part of a cut: the cut of the gadget at the zero matrix. -/
def baseCut (S : Finset (Fin N)) : ℤ := cutForm (xbit S) 0

/-- The bilinear form `Σ_a x_ai (x_aj - x_{a+1,j})` of a shore. -/
def Xcoef (S : Finset (Fin N)) (i j : Fin (N / 6)) : ℤ :=
  ∑ a : Fin 3, xbit S (.inl (a, i)) * (xbit S (.inl (a, j)) - xbit S (.inl (a + 1, j)))

theorem capacity_w_val {V : Type} (G : _root_.SimpleGraph V) (u v : V) :
    (((CutQueryComplexity.SimpleGraph.toCapacity G).w u v : Fin 2) : ℕ) =
      if G.Adj u v then 1 else 0 := by
  by_cases h : G.Adj u v <;> simp [CutQueryComplexity.SimpleGraph.toCapacity, h]

/-- The cut of the hard graph is the cut form of the gadget. -/
theorem hardSimple_cut_eq (H : UPair (N / 6) → Fin 3) (c : Option (Fin (N / 6)))
    (S : Finset (Fin N)) :
    (((CutQueryComplexity.SimpleGraph.toCapacity (hardSimple N H c)).cut S : ℕ) : ℤ) =
      cutForm (xbit S) (Bmat H c) := by
  set G := hardSimple N H c with hG
  have h₁ : (((CutQueryComplexity.SimpleGraph.toCapacity G).cut S : ℕ) : ℤ) =
      ∑ u : Fin N, ∑ v : Fin N, (if u ∈ S then (1 : ℤ) else 0) * (1 - if v ∈ S then 1 else 0) *
        (if G.Adj u v then 1 else 0) := by
    unfold CapacityGraph.cut
    push_cast
    have hin : ∀ u, ∑ v ∈ Sᶜ, (((CutQueryComplexity.SimpleGraph.toCapacity G).w u v : ℕ) : ℤ) =
        ∑ v : Fin N, (1 - if v ∈ S then (1 : ℤ) else 0) * (if G.Adj u v then 1 else 0) := by
      intro u
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => v ∈ S)]
      have e₁ : ∑ v ∈ Finset.univ.filter (fun v => v ∈ S),
          (1 - if v ∈ S then (1 : ℤ) else 0) * (if G.Adj u v then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun v hv => by
          have := (Finset.mem_filter.mp hv).2
          simp [this]
      have e₂ : Finset.univ.filter (fun v => v ∉ S) = Sᶜ := by
        ext v
        simp
      rw [e₁, zero_add, e₂]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv' : v ∉ S := Finset.mem_compl.mp hv
      rw [capacity_w_val]
      simp [hv']
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => u ∈ S)]
    have e₁ : ∑ u ∈ Finset.univ.filter (fun u => u ∉ S), ∑ v : Fin N,
        (if u ∈ S then (1 : ℤ) else 0) * (1 - if v ∈ S then 1 else 0) *
          (if G.Adj u v then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun u hu => by
        have := (Finset.mem_filter.mp hu).2
        simp [this]
    have e₂ : Finset.univ.filter (fun u => u ∈ S) = S := by
      ext u
      simp
    rw [e₁, add_zero, e₂]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [hin]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [hu]
  rw [h₁, cutForm]
  rw [← Equiv.sum_comp (vEquiv N)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Equiv.sum_comp (vEquiv N)]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hadj : (if G.Adj (vEquiv N p) (vEquiv N q) then (1 : ℤ) else 0) = wt (Bmat H c) p q := by
    unfold wt
    by_cases h : (gadget (r := N % 6) (Bmat H c)).Adj p q
    · simp [h, (hardSimple_adj H c p q).mpr h, hG]
    · have h' : ¬ G.Adj (vEquiv N p) (vEquiv N q) := fun h'' =>
        h ((hardSimple_adj H c p q).mp h'')
      simp [h, h']
  rw [hadj]
  rfl

/-- **The signed cut identity.** On every shore `S`, the exact cut of the hard graph is the known
value `baseCut S` plus `2 Σ_{i,j} B_ij Σ_a x_ai (x_aj - x_{a+1,j})`. -/
theorem hardGraph_cut (H : UPair (N / 6) → Fin 3) (c : Option (Fin (N / 6)))
    (S : Finset (Fin N)) :
    (((CutQueryComplexity.SimpleGraph.toCapacity (hardSimple N H c)).cut S : ℕ) : ℤ) =
      baseCut S + 2 * ∑ i, ∑ j, Bmat H c i j * Xcoef S i j := by
  rw [hardSimple_cut_eq]
  exact cutForm_eq (xbit S) (xbit_zero_or_one S) (Bmat H c) (Bmat_zero_or_one H c)
    (fun _ _ hij => Bmat_mul_swap H c hij)

/-- The bits of a singleton shore. -/
theorem xbit_singleton (p q : Vtx (N / 6) (N % 6)) :
    xbit {vEquiv N p} q = if q = p then 1 else 0 := by
  simp [xbit, (vEquiv N).injective.eq_iff]

/-- The base degree of a vertex. -/
theorem baseCut_singleton (p : Vtx (N / 6) (N % 6)) :
    baseCut {vEquiv N p} = ∑ q, wt (r := N % 6) 0 p q := by
  simp only [baseCut, cutForm, xbit_singleton]
  rw [Finset.sum_eq_single p]
  · refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : q = p
    · subst hq
      simp [wt]
    · simp [hq]
  · intro b _ hb
    simp [hb]
  · simp

/-- The degree of a layer vertex. -/
theorem cut_singleton_layer (H : UPair (N / 6) → Fin 3) (c : Option (Fin (N / 6))) (a : Fin 3)
    (i : Fin (N / 6)) :
    (((CutQueryComplexity.SimpleGraph.toCapacity (hardSimple N H c)).cut
        {vEquiv N (.inl (a, i))} : ℕ) : ℤ) =
      4 * ((N / 6 : ℕ) : ℤ) + ((N % 6 : ℕ) : ℤ) - 1 + 2 * (if c = some i then 0 else 1) := by
  rw [hardGraph_cut, baseCut_singleton]
  have hbase : ∑ q, wt (r := N % 6) (0 : Fin (N / 6) → Fin (N / 6) → ℤ) (.inl (a, i)) q =
      ((N / 6 : ℕ) : ℤ) - 1 + (3 * ((N / 6 : ℕ) : ℤ) + ((N % 6 : ℕ) : ℤ)) := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    have h₁ : ∀ x, wt (r := N % 6) (0 : Fin (N / 6) → Fin (N / 6) → ℤ) (.inl (a, i)) (.inr x) = 1 :=
      fun _ => ite_eq_left trivial
    have h₂ : ∀ b j, wt (r := N % 6) (0 : Fin (N / 6) → Fin (N / 6) → ℤ) (.inl (a, i))
        (.inl (b, j)) = if b = a then (if j = i then 0 else 1) else 0 := by
      intro b j
      have hw : wt (r := N % 6) (0 : Fin (N / 6) → Fin (N / 6) → ℤ) (.inl (a, i)) (.inl (b, j)) =
          if layerAdj (0 : Fin (N / 6) → Fin (N / 6) → ℤ) (a, i) (b, j) then 1 else 0 := rfl
      rw [hw]
      by_cases hb : b = a
      · subst hb
        by_cases hj : j = i
        · subst hj
          simp [layerAdj]
        · have hj' : i ≠ j := Ne.symm hj
          simp [layerAdj, hj, hj']
      · have hb' : ¬ a = b := fun h => hb h.symm
        simp [layerAdj, hb, hb']
    simp only [h₁, h₂]
    have hlayer : ∑ b : Fin 3, ∑ j : Fin (N / 6), (if b = a then (if j = i then (0 : ℤ) else 1)
        else 0) = ∑ j : Fin (N / 6), (if j = i then (0 : ℤ) else 1) := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    have hpublic : ∑ _x : Fin (3 * (N / 6) + N % 6), (1 : ℤ) =
        3 * ((N / 6 : ℕ) : ℤ) + ((N % 6 : ℕ) : ℤ) := by
      simp [Finset.card_univ]
    rw [hlayer, hpublic]
    have hcount : ∑ j : Fin (N / 6), (if j = i then (0 : ℤ) else 1) =
        ((N / 6 : ℕ) : ℤ) - 1 := by
      have h := Finset.sum_ite (s := Finset.univ) (p := fun j : Fin (N / 6) => j = i)
        (f := fun _ => (0 : ℤ)) (g := fun _ => (1 : ℤ))
      have hfilter : (Finset.univ.filter fun j : Fin (N / 6) => ¬ j = i) =
          Finset.univ.erase i := by
        ext j
        simp
      rw [h, hfilter]
      simp [Finset.card_erase_of_mem, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr
        (Fin.pos_iff_nonempty.mpr ⟨i⟩).ne')]
    rw [hcount]
  rw [hbase]
  have hbit : ∀ (b : Fin 3) (j : Fin (N / 6)),
      xbit {vEquiv N (.inl (a, i))} (.inl (b, j)) = if b = a ∧ j = i then 1 else 0 := by
    intro b j
    rw [xbit_singleton]
    simp [Prod.ext_iff]
  have hne : a + 1 ≠ a := (by decide : ∀ x : Fin 3, x + 1 ≠ x) a
  have hsum : ∑ i', ∑ j, Bmat H c i' j * Xcoef {vEquiv N (.inl (a, i))} i' j =
      Bmat H c i i := by
    have hX : ∀ i' j, Xcoef {vEquiv N (.inl (a, i))} i' j =
        if i' = i then (if j = i then 1 else 0) else 0 := by
      intro i' j
      simp only [Xcoef, hbit]
      rw [Finset.sum_eq_single a]
      · by_cases hi : i' = i
        · simp [hi, hne]
        · simp [hi]
      · intro b _ hb
        simp [hb]
      · simp
    simp only [hX]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  rw [hsum]
  simp only [Bmat, ite_true]
  push_cast
  ring

/-- The degree of a public vertex. -/
theorem cut_singleton_public (H : UPair (N / 6) → Fin 3) (c : Option (Fin (N / 6)))
    (x : Fin (3 * (N / 6) + N % 6)) :
    (((CutQueryComplexity.SimpleGraph.toCapacity (hardSimple N H c)).cut
        {vEquiv N (.inr x)} : ℕ) : ℤ) =
      6 * ((N / 6 : ℕ) : ℤ) + ((N % 6 : ℕ) : ℤ) - 1 := by
  rw [hardGraph_cut, baseCut_singleton]
  have hbase : ∑ q, wt (r := N % 6) (0 : Fin (N / 6) → Fin (N / 6) → ℤ) (.inr x) q =
      3 * ((N / 6 : ℕ) : ℤ) + (3 * ((N / 6 : ℕ) : ℤ) + ((N % 6 : ℕ) : ℤ) - 1) := by
    rw [Fintype.sum_sum_type]
    have h₁ : ∀ v, wt (r := N % 6) (0 : Fin (N / 6) → Fin (N / 6) → ℤ) (.inr x) (.inl v) = 1 :=
      fun _ => ite_eq_left trivial
    have h₂ : ∀ z, wt (r := N % 6) (0 : Fin (N / 6) → Fin (N / 6) → ℤ) (.inr x) (.inr z) =
        if z = x then 0 else 1 := by
      intro z
      by_cases h : z = x
      · subst h
        simp [wt]
      · have hadj : (gadget (r := N % 6) (0 : Fin (N / 6) → Fin (N / 6) → ℤ)).Adj
            (.inr x) (.inr z) := fun h' => h h'.symm
        simp [wt, hadj, h]
    simp only [h₁, h₂]
    have hcount : ∑ z : Fin (3 * (N / 6) + N % 6), (if z = x then (0 : ℤ) else 1) =
        3 * ((N / 6 : ℕ) : ℤ) + ((N % 6 : ℕ) : ℤ) - 1 := by
      have h := Finset.sum_ite (s := Finset.univ) (p := fun z : Fin (3 * (N / 6) + N % 6) => z = x)
        (f := fun _ => (0 : ℤ)) (g := fun _ => (1 : ℤ))
      have hfilter : (Finset.univ.filter fun z : Fin (3 * (N / 6) + N % 6) => ¬ z = x) =
          Finset.univ.erase x := by
        ext z
        simp
      rw [h, hfilter]
      have hpos : 1 ≤ 3 * (N / 6) + N % 6 := by
        have := x.isLt
        omega
      simp [Finset.card_erase_of_mem, Nat.cast_sub hpos]
    rw [hcount]
    simp [Finset.card_univ]
  have hbit : ∀ (b : Fin 3) (j : Fin (N / 6)),
      xbit {vEquiv N (.inr x)} (.inl (b, j)) = 0 := by
    intro b j
    rw [xbit_singleton]
    simp
  have hX : ∀ i j, Xcoef {vEquiv N (.inr x)} i j = 0 := by
    intro i j
    simp [Xcoef, hbit]
  simp only [hX, mul_zero, Finset.sum_const_zero, add_zero]
  rw [hbase]
  ring

/-- All singletons of degree at least `δ`, with `N ≤ 2δ`, force every proper cut to be at least
`δ`. -/
theorem cut_ge_of_degree (G : _root_.SimpleGraph (Fin N)) (δ : ℕ)
    (hdeg : ∀ v, δ ≤ (CutQueryComplexity.SimpleGraph.toCapacity G).cut {v}) (hN : N ≤ 2 * δ)
    {S : Finset (Fin N)} (hS : ProperShore S) :
    δ ≤ (CutQueryComplexity.SimpleGraph.toCapacity G).cut S := by
  set C := CutQueryComplexity.SimpleGraph.toCapacity G with hC
  have hsmall : ∀ T : Finset (Fin N), 1 ≤ T.card → 2 * T.card ≤ N → δ ≤ C.cut T := by
    intro T ht1 ht2
    have hwle : ∀ u v, ((C.w u v : Fin 2) : ℕ) ≤ 1 := fun u v => by
      rw [capacity_w_val]
      split_ifs <;> omega
    have hwself : ∀ u, ((C.w u u : Fin 2) : ℕ) = 0 := fun u => by
      rw [capacity_w_val]
      simp
    have hu : ∀ u ∈ T, δ + 1 ≤ (∑ v ∈ Tᶜ, ((C.w u v : Fin 2) : ℕ)) + T.card := by
      intro u hu
      have htot : (∑ v ∈ T, ((C.w u v : Fin 2) : ℕ)) + ∑ v ∈ Tᶜ, ((C.w u v : Fin 2) : ℕ) =
          ∑ v, ((C.w u v : Fin 2) : ℕ) := Finset.sum_add_sum_compl T _
      have hsing : C.cut {u} = ∑ v, ((C.w u v : Fin 2) : ℕ) := by
        have h₁ := Finset.sum_add_sum_compl ({u} : Finset (Fin N))
          (fun v => ((C.w u v : Fin 2) : ℕ))
        simp only [Finset.sum_singleton, hwself, zero_add] at h₁
        simpa [CapacityGraph.cut] using h₁
      have hinside : ∑ v ∈ T, ((C.w u v : Fin 2) : ℕ) + 1 ≤ T.card := by
        have e : ∑ v ∈ T, ((C.w u v : Fin 2) : ℕ) = ∑ v ∈ T.erase u, ((C.w u v : Fin 2) : ℕ) := by
          rw [← Finset.add_sum_erase T _ hu, hwself, zero_add]
        rw [e]
        have hle : ∑ v ∈ T.erase u, ((C.w u v : Fin 2) : ℕ) ≤ ∑ _v ∈ T.erase u, 1 :=
          Finset.sum_le_sum fun v _ => hwle u v
        have hcard : (T.erase u).card + 1 = T.card := Finset.card_erase_add_one hu
        simp only [Finset.sum_const, smul_eq_mul, mul_one] at hle
        omega
      have := hdeg u
      omega
    have hsum : T.card * (δ + 1) ≤ C.cut T + T.card * T.card := by
      unfold CapacityGraph.cut
      calc T.card * (δ + 1) = ∑ _u ∈ T, (δ + 1) := by simp
        _ ≤ ∑ u ∈ T, ((∑ v ∈ Tᶜ, ((C.w u v : Fin 2) : ℕ)) + T.card) := Finset.sum_le_sum hu
        _ = (∑ u ∈ T, ∑ v ∈ Tᶜ, ((C.w u v : Fin 2) : ℕ)) + T.card * T.card := by
            rw [Finset.sum_add_distrib]
            simp
    have htδ : T.card ≤ δ := by omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le htδ
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le ht1
    rw [hk] at hsum ⊢
    rw [ht] at hsum ⊢
    nlinarith [Nat.zero_le (t * k)]
  by_cases hhalf : 2 * S.card ≤ N
  · exact hsmall S (Finset.card_pos.mpr hS.1) hhalf
  · have hcard : S.card + Sᶜ.card = N := by
      rw [Finset.card_add_card_compl, Fintype.card_fin]
    have hne : 1 ≤ Sᶜ.card := by
      refine Finset.card_pos.mpr ?_
      by_contra h
      exact hS.2 (Finset.compl_eq_empty_iff _ |>.mp (Finset.not_nonempty_iff_eq_empty.mp h))
    have := hsmall Sᶜ hne (by omega)
    rwa [WeightedGlobalMinCut.Lower.cut_compl] at this

/-- The exact minimum-cut value of a hard graph, for `N ≥ 6` (`hardInput_mincutValue`). -/
def hardValue (N : ℕ) (b : Bool) : ℕ :=
  if b then 4 * (N / 6) + N % 6 - 1 else 4 * (N / 6) + N % 6 + 1

/-- Every proper cut is at least the hard value. -/
theorem hard_cut_ge (hN : 1 ≤ N / 6) (H : UPair (N / 6) → Fin 3) (c : Option (Fin (N / 6)))
    {S : Finset (Fin N)} (hS : ProperShore S) :
    hardValue N c.isSome ≤ (CutQueryComplexity.SimpleGraph.toCapacity (hardSimple N H c)).cut S := by
  refine cut_ge_of_degree _ _ (fun v => ?_) ?_ hS
  · obtain ⟨p, rfl⟩ := (vEquiv N).surjective v
    rcases p with ⟨a, i⟩ | x
    · have h := cut_singleton_layer H c a i
      refine Int.ofNat_le.mp ?_
      rw [h]
      cases c with
      | none =>
          simp only [hardValue, Option.isSome_none, Bool.false_eq_true, ite_false, reduceCtorEq]
          push_cast
          omega
      | some b =>
          simp only [hardValue, Option.isSome_some, ite_true]
          rw [Nat.cast_sub (by omega)]
          push_cast
          split_ifs <;> omega
    · have h := cut_singleton_public H c x
      refine Int.ofNat_le.mp ?_
      rw [h]
      cases c with
      | none =>
          simp only [hardValue, Option.isSome_none, Bool.false_eq_true, ite_false]
          push_cast
          omega
      | some b =>
          simp only [hardValue, Option.isSome_some, ite_true]
          rw [Nat.cast_sub (by omega)]
          push_cast
          omega
  · have := Nat.div_add_mod N 6
    cases c with
    | none =>
        simp only [hardValue, Option.isSome_none, Bool.false_eq_true, ite_false]
        omega
    | some b =>
        simp only [hardValue, Option.isSome_some, ite_true]
        omega

/-- Some singleton attains the hard value. -/
theorem hard_cut_attained (hN : 1 ≤ N / 6) (H : UPair (N / 6) → Fin 3)
    (c : Option (Fin (N / 6))) :
    ∃ v, (CutQueryComplexity.SimpleGraph.toCapacity (hardSimple N H c)).cut {v} =
      hardValue N c.isSome := by
  cases c with
  | none =>
      refine ⟨vEquiv N (.inl (0, ⟨0, by omega⟩)), ?_⟩
      have h := cut_singleton_layer H none 0 ⟨0, by omega⟩
      simp only [reduceCtorEq, ite_false] at h
      simp only [hardValue, Option.isSome_none, Bool.false_eq_true, ite_false]
      omega
  | some b =>
      refine ⟨vEquiv N (.inl (0, b)), ?_⟩
      have h := cut_singleton_layer H (some b) 0 b
      simp only [ite_true] at h
      simp only [hardValue, Option.isSome_some, ite_true]
      omega

/-- **The minimum-cut value of a hard graph.** -/
theorem hardInput_mincutValue (hN : 1 ≤ N / 6) (H : UPair (N / 6) → Fin 3)
    (c : Option (Fin (N / 6))) :
    mincutValue (CutQueryComplexity.SimpleGraph.toWeighted (hardSimple N H c)) =
      (hardValue N c.isSome : ℝ) := by
  set G := CutQueryComplexity.SimpleGraph.toWeighted (hardSimple N H c) with hG
  obtain ⟨v, hv⟩ := hard_cut_attained hN H c
  have hcard : 2 ≤ Fintype.card (Fin N) := by
    rw [Fintype.card_fin]
    omega
  have hvp : ProperShore ({v} : Finset (Fin N)) := properShore_singleton v hcard
  obtain ⟨S, hS, hval⟩ := exists_isMinCut G ⟨{v}, (mem_properShores _).mpr hvp⟩
  have hcutR : ∀ T, G.cut T =
      ((CutQueryComplexity.SimpleGraph.toCapacity (hardSimple N H c)).cut T : ℝ) := fun T =>
    CapacityGraph.toWeighted_cut _ T
  rw [← hval, hcutR]
  have h₁ : ((CutQueryComplexity.SimpleGraph.toCapacity (hardSimple N H c)).cut S : ℝ) ≤
      (hardValue N c.isSome : ℝ) := by
    have := hS.2 {v} hvp
    rw [hcutR, hcutR, hv] at this
    exact this
  have h₂ : (hardValue N c.isSome : ℝ) ≤
      ((CutQueryComplexity.SimpleGraph.toCapacity (hardSimple N H c)).cut S : ℝ) := by
    exact_mod_cast hard_cut_ge hN H c hS.1
  exact le_antisymm h₁ h₂

/-- **Every minimum shore of a hard graph has the exact hard value.** -/
theorem hardInput_isMinCut_value (hN : 1 ≤ N / 6) (H : UPair (N / 6) → Fin 3)
    (c : Option (Fin (N / 6))) {S : Finset (Fin N)}
    (hS : IsMinCut (CutQueryComplexity.SimpleGraph.toWeighted (hardSimple N H c)) S) :
    (CutQueryComplexity.SimpleGraph.toCapacity (hardSimple N H c)).cut S =
      hardValue N c.isSome := by
  obtain ⟨v, hv⟩ := hard_cut_attained hN H c
  have hcard : 2 ≤ Fintype.card (Fin N) := by
    rw [Fintype.card_fin]
    omega
  have hvp : ProperShore ({v} : Finset (Fin N)) := properShore_singleton v hcard
  have hle := hS.2 {v} hvp
  have hcutR : ∀ T, (CutQueryComplexity.SimpleGraph.toWeighted (hardSimple N H c)).cut T =
      ((CutQueryComplexity.SimpleGraph.toCapacity (hardSimple N H c)).cut T : ℝ) := fun T =>
    CapacityGraph.toWeighted_cut _ T
  rw [hcutR, hcutR, hv] at hle
  exact le_antisymm (by exact_mod_cast hle) (hard_cut_ge hN H c hS.1)

end Graph

end

end CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower
