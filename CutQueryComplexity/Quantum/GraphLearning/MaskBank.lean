import Mathlib.Data.Fintype.Powerset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Nat.Log

/-! # Small public banks of parity masks

A test consists of an excluded vertex and a nonempty set of possible
disagreements, not containing the excluded vertex. Exactly one quarter of
all masks omit the vertex and have odd intersection with the disagreement set.
A greedy finite averaging argument gives a bank logarithmic in the number of
tests, independently of the unknown graph.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace CutQueryComplexity.Quantum.GraphLearning
open Finset

noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

def toggle (a : V) (T : Finset V) : Finset V :=
  if a ∈ T then T.erase a else insert a T

theorem toggle_involutive (a : V) : Function.Involutive (toggle a) := by
  intro T
  by_cases h : a ∈ T
  · simp [toggle, h, insert_erase h]
  · simp [toggle, h, erase_insert h]

theorem mem_toggle_ne {a b : V} (h : b ≠ a) (T : Finset V) :
    b ∈ toggle a T ↔ b ∈ T := by
  by_cases hT : a ∈ T <;> simp [toggle, hT, h]

@[simp] theorem mem_toggle_self (a : V) (T : Finset V) :
    a ∈ toggle a T ↔ a ∉ T := by
  by_cases h : a ∈ T <;> simp [toggle, h]

theorem odd_inter_toggle {u : V} {S : Finset V} (hu : u ∈ S) (T : Finset V) :
    (S ∩ toggle u T).card % 2 = 1 ↔ (S ∩ T).card % 2 = 0 := by
  by_cases h : u ∈ T
  · rw [toggle, ite_eq_left h, inter_erase, card_erase_of_mem (mem_inter.mpr ⟨hu, h⟩)]
    have := card_pos.mpr ⟨u, mem_inter.mpr ⟨hu, h⟩⟩
    omega
  · rw [toggle, ite_eq_right h, inter_insert_of_mem hu, card_insert_of_notMem (by simp [h])]
    omega

def hits (v : V) (S T : Finset V) : Prop :=
  v ∉ T ∧ (S ∩ T).card % 2 = 1

instance (v : V) (S T : Finset V) : Decidable (hits v S T) :=
  inferInstanceAs (Decidable (v ∉ T ∧ (S ∩ T).card % 2 = 1))

theorem hits_card (v : V) (S : Finset V) (hS : S.Nonempty) (hv : v ∉ S) :
    4 * (univ.filter fun T : Finset V => hits v S T).card =
      Fintype.card (Finset V) := by
  classical
  obtain ⟨u, hu⟩ := hS
  have huv : v ≠ u := fun h => hv (h ▸ hu)
  let A : Finset (Finset V) := univ.filter fun T => v ∉ T
  let B : Finset (Finset V) := univ.filter fun T => v ∈ T
  let C : Finset (Finset V) := univ.filter fun T => hits v S T
  let E : Finset (Finset V) := A.filter fun T => (S ∩ T).card % 2 ≠ 1
  have hAB : A.card = B.card := by
    refine card_bij (fun T _ => toggle v T) (fun T hT => ?_) (fun T _ T' _ hh => ?_)
      (fun T hT => ⟨toggle v T, ?_, toggle_involutive v T⟩)
    · simp only [A, mem_filter, mem_univ, true_and] at hT
      simp [B, hT]
    · exact (toggle_involutive v).injective hh
    · simp only [B, mem_filter, mem_univ, true_and] at hT
      simp [A, hT]
  have htot : A.card + B.card = Fintype.card (Finset V) := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Finset V)))
      (p := fun T => v ∈ T)
    simp only [card_univ] at h
    change B.card + A.card = _ at h
    omega
  have hCE : C.card = E.card := by
    refine card_bij (fun T _ => toggle u T) (fun T hT => ?_) (fun T _ T' _ hh => ?_)
      (fun T hT => ⟨toggle u T, ?_, toggle_involutive u T⟩)
    · have hT' := (mem_filter.mp hT).2
      change v ∉ T ∧ (S ∩ T).card % 2 = 1 at hT'
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · exact fun h => hT'.1 ((mem_toggle_ne huv T).mp h)
      · intro hc
        have he := (odd_inter_toggle hu T).mp hc
        omega
    · exact (toggle_involutive u).injective hh
    · obtain ⟨hTa, hTe⟩ := mem_filter.mp hT
      have hTv := (mem_filter.mp hTa).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      change v ∉ toggle u T ∧ (S ∩ toggle u T).card % 2 = 1
      refine ⟨fun h => hTv ((mem_toggle_ne huv T).mp h), (odd_inter_toggle hu T).mpr ?_⟩
      omega
  have hA : C.card + E.card = A.card := by
    have hC : C = A.filter (fun T => (S ∩ T).card % 2 = 1) := by
      ext T
      simp only [C, A, mem_filter, mem_univ, true_and]
      rfl
    rw [hC]
    exact card_filter_add_card_filter_not (s := A) _
  change 4 * C.card = _
  omega

/-- One mask leaves at most three quarters of any family of valid tests. -/
theorem exists_quarter_mask (F : Finset (V × Finset V))
    (hF : ∀ q ∈ F, q.2.Nonempty ∧ q.1 ∉ q.2) :
    ∃ T : Finset V, 4 * (F.filter fun q => ¬ hits q.1 q.2 T).card ≤ 3 * F.card := by
  classical
  by_contra! h
  let M := (univ : Finset (Finset V))
  have hM : M.Nonempty := ⟨∅, by simp [M]⟩
  have hhit : ∀ T ∈ M, 4 * (F.filter fun q => hits q.1 q.2 T).card < F.card := by
    intro T _
    have hsplit := card_filter_add_card_filter_not (s := F) (fun q => hits q.1 q.2 T)
    have hh := h T
    omega
  have hsum : (∑ T ∈ M, (4 * (F.filter fun q => hits q.1 q.2 T).card)) <
      ∑ _T ∈ M, F.card := sum_lt_sum_of_nonempty hM hhit
  have hd : (∑ T ∈ M, (F.filter fun q => hits q.1 q.2 T).card) =
      ∑ q ∈ F, (M.filter fun T => hits q.1 q.2 T).card := by
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
  rw [← mul_sum, hd, mul_sum] at hsum
  have hh : (∑ q ∈ F, 4 * (M.filter fun T => hits q.1 q.2 T).card) =
      ∑ _q ∈ F, Fintype.card (Finset V) := by
    apply sum_congr rfl
    intro q hq
    exact hits_card q.1 q.2 (hF q hq).1 (hF q hq).2
  rw [hh, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsum
  simp only [M, card_univ] at hsum
  exact (lt_irrefl _) (hsum.trans_eq (mul_comm _ _))

/-- Three masks suffice to reduce a family of tests by a factor of two. -/
theorem exists_half_masks (F : Finset (V × Finset V))
    (hF : ∀ q ∈ F, q.2.Nonempty ∧ q.1 ∉ q.2) :
    ∃ A B C : Finset V, 2 * (((F.filter fun q => ¬ hits q.1 q.2 A).filter
      fun q => ¬ hits q.1 q.2 B).filter fun q => ¬ hits q.1 q.2 C).card ≤ F.card := by
  obtain ⟨A, hA⟩ := exists_quarter_mask F hF
  let F₁ := F.filter fun q => ¬ hits q.1 q.2 A
  obtain ⟨B, hB⟩ := exists_quarter_mask F₁
    (fun q hq => hF q (mem_filter.mp hq).1)
  let F₂ := F₁.filter fun q => ¬ hits q.1 q.2 B
  obtain ⟨C, hC⟩ := exists_quarter_mask F₂
    (fun q hq => hF q (mem_filter.mp (mem_filter.mp hq).1).1)
  refine ⟨A, B, C, ?_⟩
  change 2 * (F₂.filter fun q => ¬ hits q.1 q.2 C).card ≤ F.card
  change 4 * F₁.card ≤ 3 * F.card at hA
  change 4 * F₂.card ≤ 3 * F₁.card at hB
  omega

/-- A universal nonadaptive bank of at most three times the binary logarithm
of the number of tests. No probability assumptions are left in the result. -/
theorem exists_cover_list (F : Finset (V × Finset V))
    (hF : ∀ q ∈ F, q.2.Nonempty ∧ q.1 ∉ q.2) (r : ℕ)
    (hr : F.card < 2 ^ r) :
    ∃ L : List (Finset V), L.length ≤ 3 * r ∧
      ∀ q ∈ F, ∃ T ∈ L, hits q.1 q.2 T := by
  induction r generalizing F with
  | zero =>
    have hempty : F = ∅ := card_eq_zero.mp (by simpa using hr)
    subst F
    exact ⟨[], by simp⟩
  | succ r ih =>
    obtain ⟨A, B, C, h⟩ := exists_half_masks F hF
    let F' := ((F.filter fun q => ¬ hits q.1 q.2 A).filter
      fun q => ¬ hits q.1 q.2 B).filter fun q => ¬ hits q.1 q.2 C
    have hF' : ∀ q ∈ F', q.2.Nonempty ∧ q.1 ∉ q.2 := by
      intro q hq
      exact hF q (mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
    have hr' : F'.card < 2 ^ r := by
      rw [pow_succ] at hr
      change 2 * F'.card ≤ F.card at h
      omega
    obtain ⟨L, hL, hc⟩ := ih F' hF' hr'
    refine ⟨A :: B :: C :: L, ?_, ?_⟩
    · simp only [List.length_cons]; omega
    · intro q hq
      by_cases ha : hits q.1 q.2 A
      · exact ⟨A, by simp, ha⟩
      by_cases hb : hits q.1 q.2 B
      · exact ⟨B, by simp, hb⟩
      by_cases hc' : hits q.1 q.2 C
      · exact ⟨C, by simp, hc'⟩
      have hq' : q ∈ F' := by simp [F', hq, ha, hb, hc']
      obtain ⟨T, hT, hhit⟩ := hc q hq'
      exact ⟨T, by simp [hT], hhit⟩

#print axioms exists_cover_list

end
end CutQueryComplexity.Quantum.GraphLearning
