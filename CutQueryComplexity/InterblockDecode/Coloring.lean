import CutQueryComplexity.InterblockDecode.Bilinear
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log

/-! # Block colorings from a Hadamard code

Milestone M2, step 2 of `docs/RANDOMIZED_GOMORY_HU_PLAN.md`. A test of [LS] Lemma 2 colors the
blocks red and blue and counts edges between a red set and a blue set, so it never sees an edge
inside a block. [LS] draws the colorings at random and fixes, by a Chernoff bound and a union bound
over matchings, colorings under which every matching of `r` interblock pairs has `r/4`
bichromatic pairs in a sixth of the tests. Here the colorings are explicit instead.

Number the blocks (`blockIndex`) and write each number in `k` bits (`code`), where
`n ≤ 2^k < 2n`. Coloring `x ⊆ {0, …, k-1}` makes a vertex red when `x` meets the code of its block
in an odd number of bits (`IsRed`). This is the Hadamard code: two vertices in different blocks get
different colors under exactly half of the `2^k` colorings (`two_mul_card_split`). Averaging over
the colorings, at least a third of them leave at least a quarter of any matching of interblock
pairs bichromatic (`three_mul_card_good`). This replaces the Chernoff bound; only constants change.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CutQueryComplexity.InterblockDecode

open Finset
open scoped symmDiff
noncomputable section

/-! ## Codes -/

/-- The `k`-bit code of a number: the set of its one bits below `k`. -/
def code (k i : ℕ) : Finset (Fin k) := univ.filter fun j => i.testBit j

theorem code_injective {k i i' : ℕ} (hi : i < 2 ^ k) (hi' : i' < 2 ^ k)
    (h : code k i = code k i') : i = i' := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < k
  · have hm := congrArg (fun c : Finset (Fin k) => (⟨j, hj⟩ : Fin k) ∈ c) h
    simp only [code, mem_filter, mem_univ, true_and, eq_iff_iff] at hm
    cases hb : i.testBit j <;> cases hb' : i'.testBit j <;> simp_all
  · have hk : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hi hk),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hi' hk)]

/-- Toggling one bit of a coloring flips its parity on a code containing that bit. -/
theorem odd_toggle_iff {k : ℕ} {c x : Finset (Fin k)} {j : Fin k} (hj : j ∈ c) :
    Odd ((x ∆ {j}) ∩ c).card ↔ ¬Odd (x ∩ c).card := by
  by_cases hx : j ∈ x
  · have he : (x ∆ {j}) ∩ c = (x ∩ c).erase j := by
      ext y
      by_cases hy : y = j
      · subst y; simp [hx, mem_symmDiff]
      · simp [mem_symmDiff, hy]
    have hm : j ∈ x ∩ c := mem_inter.mpr ⟨hx, hj⟩
    have hc := card_erase_add_one hm
    rw [he]
    rw [← hc, Nat.odd_add_one]
    simp
  · have he : (x ∆ {j}) ∩ c = insert j (x ∩ c) := by
      ext y
      by_cases hy : y = j
      · subst y; simp [hx, hj, mem_symmDiff]
      · simp [mem_symmDiff, hy]
    have hm : j ∉ x ∩ c := fun h => hx (mem_inter.mp h).1
    rw [he, card_insert_of_notMem hm, Nat.odd_add_one]

/-- Toggling a bit outside a code leaves its parity unchanged. -/
theorem toggle_inter_of_notMem {k : ℕ} {c x : Finset (Fin k)} {j : Fin k} (hj : j ∉ c) :
    (x ∆ {j}) ∩ c = x ∩ c := by
  ext y
  by_cases hy : y = j
  · subst y; simp [hj]
  · simp [mem_symmDiff, hy]

/-- Two different codes have different parities under exactly half of the colorings. -/
theorem two_mul_card_parity_ne {k : ℕ} {c c' : Finset (Fin k)} (h : c ≠ c') :
    2 * (univ.filter fun x : Finset (Fin k) =>
      (Odd (x ∩ c).card ↔ ¬Odd (x ∩ c').card)).card = 2 ^ k := by
  have hj : ∃ j, (j ∈ c ∧ j ∉ c') ∨ (j ∉ c ∧ j ∈ c') := by
    by_contra hne
    push Not at hne
    apply h
    ext j
    obtain ⟨h1, h2⟩ := hne j
    exact ⟨h1, fun hj => by_contra fun hc => h2 hc hj⟩
  obtain ⟨j, hj⟩ := hj
  set P : Finset (Fin k) → Prop := fun x => (Odd (x ∩ c).card ↔ ¬Odd (x ∩ c').card) with hP
  have hflip : ∀ x, P (x ∆ {j}) ↔ ¬P x := by
    intro x
    rcases hj with ⟨hc, hc'⟩ | ⟨hc, hc'⟩
    · simp only [hP, odd_toggle_iff hc, toggle_inter_of_notMem hc']
      tauto
    · simp only [hP, odd_toggle_iff hc', toggle_inter_of_notMem hc]
      tauto
  have hinv : ∀ x : Finset (Fin k), (x ∆ {j}) ∆ {j} = x := fun x => by
    rw [symmDiff_assoc, symmDiff_self, symmDiff_bot]
  have hcard : (univ.filter P).card = (univ.filter fun x => ¬P x).card := by
    refine card_bij' (fun x _ => x ∆ {j}) (fun x _ => x ∆ {j}) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact fun h => (hflip x).mp h hx
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact (hflip x).mpr hx
    · intro x _; exact hinv x
    · intro x _; exact hinv x
  have htot := card_filter_add_card_filter_not (s := (univ : Finset (Finset (Fin k)))) P
  rw [card_univ, Fintype.card_finset, Fintype.card_fin] at htot
  change 2 * (univ.filter P).card = 2 ^ k
  omega

/-! ## Block colorings -/

variable {V β : Type} [Fintype V] [DecidableEq V] [DecidableEq β]

/-- The number of the block of `v` among the blocks that occur. -/
def blockIndex (p : V → β) (v : V) : ℕ :=
  ((univ.image p).equivFin ⟨p v, mem_image_of_mem p (mem_univ v)⟩ : ℕ)

theorem blockIndex_lt (p : V → β) (v : V) : blockIndex p v < Fintype.card V :=
  lt_of_lt_of_le (Fin.isLt _) (card_image_le.trans_eq (card_univ))

theorem blockIndex_eq_iff (p : V → β) (u v : V) :
    blockIndex p u = blockIndex p v ↔ p u = p v := by
  constructor
  · intro h
    have h' := (univ.image p).equivFin.injective (Fin.ext h)
    simpa using congrArg Subtype.val h'
  · intro h
    simp only [blockIndex, h]

/-- The number of bits: `n ≤ 2^k`. -/
def bitCount (n : ℕ) : ℕ := Nat.clog 2 n

theorem le_two_pow_bitCount (n : ℕ) : n ≤ 2 ^ bitCount n := Nat.le_pow_clog (by norm_num) n

theorem two_pow_bitCount_lt {n : ℕ} (hn : 2 ≤ n) : 2 ^ bitCount n < 2 * n := by
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := n) (by omega)
  have hk : 1 ≤ Nat.clog 2 n := Nat.succ_le_of_lt (Nat.clog_pos (by norm_num) (by omega))
  unfold bitCount
  obtain ⟨j, hj⟩ : ∃ j, Nat.clog 2 n = j + 1 := ⟨Nat.clog 2 n - 1, by omega⟩
  rw [hj] at h ⊢
  simp only [Nat.pred_succ] at h
  rw [pow_succ]
  omega

/-- The code of the block of `v`. -/
def blockCode (p : V → β) (v : V) : Finset (Fin (bitCount (Fintype.card V))) :=
  code (bitCount (Fintype.card V)) (blockIndex p v)

theorem blockCode_eq_iff (p : V → β) (u v : V) : blockCode p u = blockCode p v ↔ p u = p v := by
  constructor
  · intro h
    have hlt := le_two_pow_bitCount (Fintype.card V)
    exact (blockIndex_eq_iff p u v).mp
      (code_injective (lt_of_lt_of_le (blockIndex_lt p u) hlt)
        (lt_of_lt_of_le (blockIndex_lt p v) hlt) h)
  · intro h
    simp only [blockCode, (blockIndex_eq_iff p u v).mpr h]

/-- The colorings: subsets of the bit positions. -/
abbrev Coloring (V : Type) [Fintype V] := Finset (Fin (bitCount (Fintype.card V)))

/-- Red vertices of a coloring: an odd number of the chosen bits of their block code. -/
def IsRed (p : V → β) (x : Coloring V) (v : V) : Prop := Odd (x ∩ blockCode p v).card

instance (p : V → β) (x : Coloring V) : DecidablePred (IsRed p x) :=
  fun v => inferInstanceAs (Decidable (Odd (x ∩ blockCode p v).card))

/-- The red side of a coloring. -/
def red (p : V → β) (x : Coloring V) : Finset V := univ.filter fun v => IsRed p x v

/-- The blue side of a coloring. -/
def blue (p : V → β) (x : Coloring V) : Finset V := univ.filter fun v => ¬IsRed p x v

theorem disjoint_red_blue (p : V → β) (x : Coloring V) : Disjoint (red p x) (blue p x) := by
  rw [disjoint_left]
  intro v hv hv'
  exact (mem_filter.mp hv').2 (mem_filter.mp hv).2

/-- Colors are constant on blocks, so red and blue vertices lie in different blocks. -/
theorem block_ne_of_red_blue (p : V → β) (x : Coloring V) {u v : V} (hu : u ∈ red p x)
    (hv : v ∈ blue p x) : p u ≠ p v := by
  intro h
  have hc := (blockCode_eq_iff p u v).mpr h
  exact (mem_filter.mp hv).2 (by simpa [IsRed, hc] using (mem_filter.mp hu).2)

/-- A pair is split by a coloring when its ends get different colors. -/
def Splits (p : V → β) (x : Coloring V) (e : V × V) : Prop := IsRed p x e.1 ↔ ¬IsRed p x e.2

instance (p : V → β) (x : Coloring V) : DecidablePred (Splits p x) :=
  fun e => inferInstanceAs (Decidable (IsRed p x e.1 ↔ ¬IsRed p x e.2))

/-- A pair in different blocks is split by exactly half of the colorings. -/
theorem two_mul_card_split (p : V → β) {e : V × V} (he : p e.1 ≠ p e.2) :
    2 * (univ.filter fun x : Coloring V => Splits p x e).card =
      2 ^ bitCount (Fintype.card V) := by
  have hc : blockCode p e.1 ≠ blockCode p e.2 := fun h => he ((blockCode_eq_iff p _ _).mp h)
  rw [← two_mul_card_parity_ne hc]
  congr 2

/-- The split pairs of a set of pairs. -/
def splitPairs (p : V → β) (x : Coloring V) (M : Finset (V × V)) : Finset (V × V) :=
  M.filter fun e => Splits p x e

/-- A coloring is good for `M` when it splits at least a quarter of `M`. -/
def Good (p : V → β) (M : Finset (V × V)) (x : Coloring V) : Prop :=
  M.card ≤ 4 * (splitPairs p x M).card

instance (p : V → β) (M : Finset (V × V)) : DecidablePred (Good p M) :=
  fun x => inferInstanceAs (Decidable (M.card ≤ 4 * (splitPairs p x M).card))

/-- Every set of interblock pairs is split, on average, in half. -/
theorem two_mul_sum_card_split (p : V → β) (M : Finset (V × V)) (hM : ∀ e ∈ M, p e.1 ≠ p e.2) :
    2 * ∑ x : Coloring V, (splitPairs p x M).card =
      M.card * 2 ^ bitCount (Fintype.card V) := by
  have h : ∑ x : Coloring V, (splitPairs p x M).card =
      ∑ e ∈ M, (univ.filter fun x : Coloring V => Splits p x e).card := by
    simp only [splitPairs, card_filter]
    rw [sum_comm]
  rw [h, mul_sum, card_eq_sum_ones, sum_mul]
  exact sum_congr rfl fun e he => by rw [two_mul_card_split p (hM e he), one_mul]

/-- At least a third of the colorings are good for any nonempty set of interblock pairs. -/
theorem three_mul_card_good (p : V → β) (M : Finset (V × V)) (hM : ∀ e ∈ M, p e.1 ≠ p e.2)
    (hne : M.Nonempty) :
    2 ^ bitCount (Fintype.card V) ≤ 3 * (univ.filter fun x : Coloring V => Good p M x).card := by
  set T := 2 ^ bitCount (Fintype.card V) with hT
  set G := univ.filter fun x : Coloring V => Good p M x with hGdef
  have hsum := two_mul_sum_card_split p M hM
  have hle : ∀ x : Coloring V, 4 * (splitPairs p x M).card ≤
      (if Good p M x then 4 * M.card else M.card) := by
    intro x
    have hs : (splitPairs p x M).card ≤ M.card := card_filter_le _ _
    split_ifs with hg
    · omega
    · simp only [Good, not_le] at hg; omega
  have hbound : 4 * ∑ x : Coloring V, (splitPairs p x M).card ≤
      4 * M.card * G.card + M.card * (T - G.card) := by
    rw [mul_sum]
    refine (sum_le_sum fun x _ => hle x).trans ?_
    rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
    have hc : (univ.filter fun x : Coloring V => ¬Good p M x).card = T - G.card := by
      have := card_filter_add_card_filter_not (s := (univ : Finset (Coloring V)))
        (fun x => Good p M x)
      rw [card_univ, Fintype.card_finset, Fintype.card_fin, ← hT, ← hGdef] at this
      omega
    rw [hc]
    nlinarith
  have hG : G.card ≤ T := by
    calc G.card ≤ (univ : Finset (Coloring V)).card := card_filter_le _ _
      _ = T := by rw [card_univ, Fintype.card_finset, Fintype.card_fin]
  have hm : 0 < M.card := card_pos.mpr hne
  have h1 : M.card * T * 2 ≤ 4 * M.card * G.card + M.card * (T - G.card) := by
    calc M.card * T * 2 = 2 * (2 * ∑ x : Coloring V, (splitPairs p x M).card) := by
          rw [hsum]; ring
      _ = 4 * ∑ x : Coloring V, (splitPairs p x M).card := by ring
      _ ≤ _ := hbound
  have h2 : M.card * T ≤ M.card * (3 * G.card) := by
    have : M.card * (T - G.card) = M.card * T - M.card * G.card := Nat.mul_sub _ _ _
    have hle' : M.card * G.card ≤ M.card * T := Nat.mul_le_mul_left _ hG
    rw [this] at h1
    have : M.card * T * 2 + M.card * G.card ≤ 4 * M.card * G.card + M.card * T := by omega
    nlinarith
  exact Nat.le_of_mul_le_mul_left h2 hm

end
end CutQueryComplexity.InterblockDecode
