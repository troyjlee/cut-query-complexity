import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Nodup
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Block walks and loop erasure ([LS] Lemma 4, the list part)

Milestone M4, step 2 of `docs/RANDOMIZED_GOMORY_HU_PLAN.md`. A walk is a list `l` of blocks; a block
is a finset of coordinates (its membership vector). Along the walk:

* `trans l` counts the adjacent pairs that differ (the transitions);
* `entries c l` counts the transitions into the block `c`, so that block `c` is visited
  `entries c l + [head = c]` times, a visit being a maximal run;
* `up l` counts the coordinates switched on, `∑ |b \ a|` over adjacent pairs `a, b`.

`trans_succ_le` (loop erasure): `trans l + 1 ≤ |distinct blocks| + 2 · up l`. If the walk repeats a
block, cut out the closed portion between two visits; on a closed walk each coordinate is switched on
as often as off, and each transition switches at least one coordinate, so the portion has at most
`2 · up` transitions (`trans_le_two_mul_up_of_closed`). `visits_excess_le` restates the bound as
`∑_c max(visits_c − 1, 0) ≤ 2 · up l` in `ℝ`, the form used with flows. All sums over adjacent pairs
go through one recursion, `pairSum`.
-/

set_option autoImplicit false

namespace CutQueryComplexity.AllPairsSaving

open Finset

section PairSum

variable {α β M : Type} [AddCommMonoid M]

/-- The sum of `F a b` over the adjacent pairs `a, b` of a list. -/
def pairSum (F : α → α → M) : List α → M
  | a :: b :: l => F a b + pairSum F (b :: l)
  | _ => 0

@[simp] theorem pairSum_nil (F : α → α → M) : pairSum F [] = 0 := rfl

@[simp] theorem pairSum_singleton (F : α → α → M) (a : α) : pairSum F [a] = 0 := rfl

@[simp] theorem pairSum_cons_cons (F : α → α → M) (a b : α) (l : List α) :
    pairSum F (a :: b :: l) = F a b + pairSum F (b :: l) := rfl

/-- Splitting a walk at a block `y`: the pairs before `y` and the pairs after it. -/
theorem pairSum_append (F : α → α → M) :
    ∀ (l₁ : List α) (y : α) (l₂ : List α),
      pairSum F (l₁ ++ y :: l₂) = pairSum F (l₁ ++ [y]) + pairSum F (y :: l₂)
  | [], y, l₂ => by simp
  | [a], y, l₂ => by simp
  | a :: b :: l, y, l₂ => by
      have ih := pairSum_append F (b :: l) y l₂
      simp only [List.cons_append, pairSum_cons_cons] at ih ⊢
      rw [ih, add_assoc]

theorem pairSum_map (F : α → α → M) (g : β → α) :
    ∀ l : List β, pairSum F (l.map g) = pairSum (fun a b => F (g a) (g b)) l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
      simp only [List.map_cons, pairSum_cons_cons]
      rw [← List.map_cons, pairSum_map F g (b :: l)]

theorem pairSum_add (F G : α → α → M) :
    ∀ l : List α, pairSum (fun a b => F a b + G a b) l = pairSum F l + pairSum G l
  | [] => by simp
  | [_] => by simp
  | a :: b :: l => by
      simp only [pairSum_cons_cons, pairSum_add F G (b :: l)]
      abel

theorem pairSum_sum {κ : Type} (s : Finset κ) (F : κ → α → α → M) :
    ∀ l : List α, pairSum (fun a b => ∑ i ∈ s, F i a b) l = ∑ i ∈ s, pairSum (F i) l
  | [] => by simp
  | [_] => by simp
  | a :: b :: l => by
      simp only [pairSum_cons_cons, pairSum_sum s F (b :: l), sum_add_distrib]

/-- Only the values on blocks of the walk matter. -/
theorem pairSum_congr {F G : α → α → M} :
    ∀ {l : List α}, (∀ a ∈ l, ∀ b ∈ l, F a b = G a b) → pairSum F l = pairSum G l
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: l, h => by
      simp only [pairSum_cons_cons]
      rw [h a (by simp) b (by simp), pairSum_congr (l := b :: l) fun x hx y hy =>
        h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)]

theorem pairSum_le {F G : α → α → ℕ} (h : ∀ a b, F a b ≤ G a b) :
    ∀ l : List α, pairSum F l ≤ pairSum G l
  | [] => le_rfl
  | [_] => le_rfl
  | a :: b :: l => by
      simp only [pairSum_cons_cons]
      exact Nat.add_le_add (h a b) (pairSum_le h (b :: l))

theorem pairSum_natCast (F : α → α → ℕ) :
    ∀ l : List α, ((pairSum F l : ℕ) : ℝ) = pairSum (fun a b => (F a b : ℝ)) l
  | [] => by simp
  | [_] => by simp
  | a :: b :: l => by
      simp only [pairSum_cons_cons, Nat.cast_add, pairSum_natCast F (b :: l)]

end PairSum

section Walk

variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
/-- Cutting out a closed portion splits every pair sum. -/
theorem pairSum_loop {M : Type} [AddCommMonoid M] (F : α → α → M) (a b c : List α) (y : α) :
    pairSum F (a ++ y :: (b ++ y :: c)) =
      pairSum F (a ++ y :: c) + pairSum F (y :: (b ++ [y])) := by
  rw [pairSum_append F a y (b ++ y :: c), pairSum_append F a y c]
  have h1 : y :: (b ++ y :: c) = (y :: b) ++ y :: c := rfl
  have h2 : y :: (b ++ [y]) = (y :: b) ++ [y] := rfl
  rw [h1, pairSum_append F (y :: b) y c, h2]
  abel

/-- The transitions of a walk: adjacent pairs that differ. -/
def trans (l : List α) : ℕ := pairSum (fun a b => if a = b then 0 else 1) l

/-- The transitions into the block `c`. -/
def entries (c : α) (l : List α) : ℕ := pairSum (fun a b => if a ≠ c ∧ b = c then 1 else 0) l

/-- A walk with no repeated block has at most `length − 1` transitions. -/
theorem trans_add_one_le_length : ∀ {l : List α}, l ≠ [] → trans l + 1 ≤ l.length
  | [], h => absurd rfl h
  | [_], _ => by simp [trans]
  | a :: b :: l, _ => by
      have ih := trans_add_one_le_length (l := b :: l) (List.cons_ne_nil _ _)
      simp only [trans, pairSum_cons_cons] at ih ⊢
      simp only [List.length_cons] at ih ⊢
      split_ifs <;> omega

/-- A walk with a repeated block contains a closed portion `y, b, y`. -/
theorem exists_loop : ∀ {l : List α}, ¬l.Nodup →
    ∃ a b c : List α, ∃ y : α, l = a ++ y :: (b ++ y :: c)
  | [], h => absurd List.nodup_nil h
  | x :: l, h => by
      rw [List.nodup_cons] at h
      by_cases hx : x ∈ l
      · obtain ⟨b, c, rfl⟩ := List.append_of_mem hx
        exact ⟨[], b, c, x, rfl⟩
      · obtain ⟨a, b, c, y, rfl⟩ := exists_loop (fun hn => h ⟨hx, hn⟩)
        exact ⟨x :: a, b, c, y, rfl⟩

end Walk

section Flips

variable {ι : Type} [DecidableEq ι]

/-- Coordinates switched on along a walk of blocks. -/
def up (l : List (Finset ι)) : ℕ := pairSum (fun a b => (b \ a).card) l

/-- Coordinates switched off along a walk of blocks. -/
def down (l : List (Finset ι)) : ℕ := pairSum (fun a b => (a \ b).card) l

/-- Every transition switches at least one coordinate. -/
theorem trans_le_up_add_down (l : List (Finset ι)) : trans l ≤ up l + down l := by
  unfold trans up down
  rw [← pairSum_add]
  apply pairSum_le
  intro a b
  split_ifs with h
  · exact Nat.zero_le _
  · have hne : (b \ a).Nonempty ∨ (a \ b).Nonempty := by
      by_contra hc
      simp only [not_or, not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hc
      exact h (Subset.antisymm hc.2 hc.1)
    rcases hne with hn | hn
    · have := hn.card_pos; omega
    · have := hn.card_pos; omega

/-- On a walk, switched-on minus switched-off coordinates is the change in size. -/
theorem up_sub_down : ∀ (l : List (Finset ι)) (hl : l ≠ []),
    (up l : ℤ) - down l = (l.getLast hl).card - (l.head hl).card
  | [_], _ => by simp [up, down]
  | a :: b :: l, _ => by
      have ih := up_sub_down (b :: l) (List.cons_ne_nil _ _)
      simp only [up, down, pairSum_cons_cons, Nat.cast_add] at ih ⊢
      rw [List.getLast_cons_cons, List.head_cons]
      rw [List.head_cons] at ih
      have h1 := card_sdiff_add_card_inter b a
      have h2 := card_sdiff_add_card_inter a b
      rw [inter_comm] at h2
      have h1' : ((b \ a).card : ℤ) + (b ∩ a).card = b.card := by exact_mod_cast h1
      have h2' : ((a \ b).card : ℤ) + (b ∩ a).card = a.card := by exact_mod_cast h2
      linarith

/-- **A closed walk** has at most `2 · up` transitions. -/
theorem trans_le_two_mul_up_of_closed (y : Finset ι) (b : List (Finset ι)) :
    trans (y :: (b ++ [y])) ≤ 2 * up (y :: (b ++ [y])) := by
  have hne : y :: (b ++ [y]) ≠ [] := List.cons_ne_nil _ _
  have hud := up_sub_down _ hne
  have hlast : (y :: (b ++ [y])).getLast hne = y := by
    simp
  rw [hlast, List.head_cons, sub_self] at hud
  have heq : up (y :: (b ++ [y])) = down (y :: (b ++ [y])) := by omega
  have := trans_le_up_add_down (y :: (b ++ [y]))
  omega

/-- **Loop erasure.** A walk has at most `|distinct blocks| − 1 + 2 · up` transitions. -/
theorem trans_succ_le : ∀ (l : List (Finset ι)), l ≠ [] →
    trans l + 1 ≤ l.toFinset.card + 2 * up l := by
  intro l
  induction hlen : l.length using Nat.strong_induction_on generalizing l with
  | _ N ih =>
    intro hl
    by_cases hnd : l.Nodup
    · have h := trans_add_one_le_length hl
      rw [List.toFinset_card_of_nodup hnd]
      omega
    · obtain ⟨a, b, c, y, rfl⟩ := exists_loop hnd
      set l' := a ++ y :: c
      have hlen' : l'.length < N := by
        rw [← hlen]
        simp [l']
        omega
      have ih' := ih l'.length hlen' l' rfl (by simp [l'])
      have htr : trans (a ++ y :: (b ++ y :: c)) = trans l' + trans (y :: (b ++ [y])) :=
        pairSum_loop _ a b c y
      have hup : up (a ++ y :: (b ++ y :: c)) = up l' + up (y :: (b ++ [y])) :=
        pairSum_loop _ a b c y
      have hloop := trans_le_two_mul_up_of_closed y b
      have hsub : l'.toFinset ⊆ (a ++ y :: (b ++ y :: c)).toFinset := by
        intro x hx
        simp only [List.mem_toFinset, List.mem_append, List.mem_cons, l'] at hx ⊢
        tauto
      have hcard := card_le_card hsub
      omega

end Flips

section Visits

variable {α : Type} [DecidableEq α]

/-- Summed over the blocks, the transitions into each block are all the transitions. -/
theorem sum_entries (l : List α) (S : Finset α) (hS : ∀ x ∈ l, x ∈ S) :
    ∑ c ∈ S, entries c l = trans l := by
  unfold entries trans
  rw [← pairSum_sum]
  apply pairSum_congr
  intro a _ b hb
  have hi : ∀ i, (if a ≠ i ∧ b = i then 1 else 0 : ℕ) =
      if b = i then (if a = b then 0 else 1) else 0 := by
    intro i
    by_cases h : b = i
    · subst h
      by_cases hab : a = b <;> simp [hab]
    · simp [h]
  rw [sum_congr rfl fun i _ => hi i, sum_ite_eq, ite_eq_left (hS b hb)]

/-- A block of the walk other than its head is entered at least once. -/
theorem one_le_entries : ∀ {l : List α} (hl : l ≠ []) {c : α}, c ∈ l → c ≠ l.head hl →
    1 ≤ entries c l
  | [], h, _, _, _ => absurd rfl h
  | [x], _, c, hc, hne => by simp at hc; exact absurd hc hne
  | x :: y :: l, _, c, hc, hne => by
      simp only [List.head_cons] at hne
      simp only [entries, pairSum_cons_cons]
      by_cases hy : y = c
      · rw [ite_eq_left ⟨fun h => hne h.symm, hy⟩]
        omega
      · have hc' : c ∈ y :: l := by
          rcases List.mem_cons.mp hc with h | h
          · exact absurd h hne
          · exact h
        have := one_le_entries (l := y :: l) (List.cons_ne_nil _ _) hc'
          (by simpa using fun h => hy h.symm)
        unfold entries at this
        omega

/-- A block outside the walk is never entered. -/
theorem entries_eq_zero : ∀ {l : List α} {c : α}, c ∉ l → entries c l = 0
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | x :: y :: l, c, hc => by
      have hy : y ≠ c := fun h => hc (by simp [h])
      have ih := entries_eq_zero (l := y :: l) (c := c) (fun h => hc (List.mem_cons_of_mem _ h))
      unfold entries at ih ⊢
      simp only [pairSum_cons_cons, ih, hy, and_false, ↓reduceIte]

variable {ι : Type} [DecidableEq ι]

/-- **The excess visits of a walk**: `∑_c max(visits_c − 1, 0) ≤ 2 · up`, over any set of blocks,
where block `c` is visited `entries c l + [head = c]` times. -/
theorem visits_excess_le (l : List (Finset ι)) (hl : l ≠ []) (S : Finset (Finset ι)) :
    ∑ c ∈ S, max ((entries c l : ℝ) + (if l.head hl = c then 1 else 0) - 1) 0 ≤
      2 * (up l : ℝ) := by
  set T := l.toFinset
  -- Outside the walk every term vanishes; on it, every term is `visits − 1 ≥ 0`.
  have hterm : ∀ c ∈ S, max ((entries c l : ℝ) + (if l.head hl = c then 1 else 0) - 1) 0 ≤
      if c ∈ T then (entries c l : ℝ) + (if l.head hl = c then 1 else 0) - 1 else 0 := by
    intro c _
    by_cases hc : c ∈ T
    · rw [ite_eq_left hc]
      apply le_of_eq
      apply max_eq_left
      have hmem : c ∈ l := List.mem_toFinset.mp hc
      by_cases hh : l.head hl = c
      · rw [ite_eq_left hh]
        have : (0 : ℝ) ≤ entries c l := Nat.cast_nonneg _
        linarith
      · rw [ite_eq_right hh]
        have : (1 : ℝ) ≤ entries c l := by
          exact_mod_cast one_le_entries hl hmem (Ne.symm hh)
        linarith
    · rw [ite_eq_right hc]
      have hmem : c ∉ l := fun h => hc (List.mem_toFinset.mpr h)
      rw [entries_eq_zero hmem]
      have hh : l.head hl ≠ c := fun h => hmem (h ▸ List.head_mem hl)
      rw [ite_eq_right hh]
      simp
  refine (sum_le_sum hterm).trans ?_
  rw [← sum_filter]
  have hsub : S.filter (· ∈ T) ⊆ T := fun c hc => (mem_filter.mp hc).2
  calc ∑ c ∈ S.filter (· ∈ T), ((entries c l : ℝ) + (if l.head hl = c then 1 else 0) - 1)
      ≤ ∑ c ∈ T, ((entries c l : ℝ) + (if l.head hl = c then 1 else 0) - 1) := by
        apply sum_le_sum_of_subset_of_nonneg hsub
        intro c hc _
        have hmem : c ∈ l := List.mem_toFinset.mp hc
        by_cases hh : l.head hl = c
        · rw [ite_eq_left hh]
          have : (0 : ℝ) ≤ entries c l := Nat.cast_nonneg _
          linarith
        · rw [ite_eq_right hh]
          have : (1 : ℝ) ≤ entries c l := by
            exact_mod_cast one_le_entries hl hmem (Ne.symm hh)
          linarith
    _ = (trans l : ℝ) + 1 - T.card := by
        rw [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
        have he : ∑ c ∈ T, (entries c l : ℝ) = trans l := by
          rw [← Nat.cast_sum, sum_entries l T fun x hx => List.mem_toFinset.mpr hx]
        have hh : ∑ c ∈ T, (if l.head hl = c then (1 : ℝ) else 0) = 1 := by
          rw [sum_ite_eq]
          simp [T, List.head_mem hl]
        rw [he, hh]
    _ ≤ 2 * (up l : ℝ) := by
        have h := trans_succ_le l hl
        have h' : ((trans l : ℕ) : ℝ) + 1 ≤ (T.card : ℝ) + 2 * (up l : ℝ) := by exact_mod_cast h
        linarith

end Visits

end CutQueryComplexity.AllPairsSaving
