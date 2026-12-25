import CutQueryComplexity.Cut48.DirectedGlobal.RankDeficit

/-!
# Path-length accounting for the short/long split

The estimates count witness lengths and surviving long-phase augmentations.
They do not assert the existence of a query algorithm for the graph search.
-/

namespace CutQueryComplexity.Cut48.DirectedGlobal

open Finset
open scoped BigOperators

private theorem sum_div_range_pow (r k : ℕ) :
    (∑ i ∈ range (2 ^ k), r / (i + 1)) ≤ r * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : 0 < (2 : ℕ) ^ k := by positivity
    have hblock :
        (∑ i ∈ range (2 ^ k), r / ((2 ^ k) + i + 1)) ≤ r := calc
      _ ≤ ∑ _i ∈ range (2 ^ k), r / (2 ^ k) :=
        Finset.sum_le_sum fun _ _ => Nat.div_le_div_left (by omega) hp
      _ = (2 ^ k) * (r / (2 ^ k)) := by simp
      _ ≤ r := Nat.mul_div_le r _
    rw [pow_succ, Nat.mul_two, sum_range_add]
    have hs := Nat.add_le_add ih hblock
    simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hs

/-- After reindexing by deficit `d=i+1`, the bound `d*(length-1)≤r`
sums to an explicit dyadic harmonic bound. -/
theorem sum_augmentLengths_of_deficit {len : ℕ → ℕ} {a r k : ℕ}
    (ha : a ≤ 2 ^ k)
    (h : ∀ i < a, (len i - 1) * (i + 1) ≤ r) :
    (∑ i ∈ range a, len i) ≤ a + r * (k + 1) := by
  calc
    _ ≤ ∑ i ∈ range a, (1 + r / (i + 1)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hh := (Nat.le_div_iff_mul_le (Nat.succ_pos i)).2 (h i (mem_range.1 hi))
      change len i - 1 ≤ r / (i + 1) at hh
      omega
    _ = a + (∑ i ∈ range a, r / (i + 1)) := by rw [sum_add_distrib]; simp
    _ ≤ a + ∑ i ∈ range (2 ^ k), r / (i + 1) := by
      apply Nat.add_le_add_left
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 ha)
        (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := Nat.add_le_add_left (sum_div_range_pow r k) a

/-- The actual maximum independent set controls the harmonic path-length
ledger even when every step uses a different optimistic ground set. The states
are indexed in increasing order of their remaining actual deficit. -/
theorem sum_augmentLengths_of_states {α V : Type*} [Finite α] [Finite V]
    (M : Matroid α) (tail : α → V) {A : Set α} {I E : ℕ → Set α}
    {len : ℕ → ℕ} {a r q : ℕ} (har : a ≤ r) (hA : M.Indep A)
    (hcapA : ∀ v, fiberSize tail A v ≤ q)
    (hAE : ∀ i < a, A ⊆ E i)
    (hcapI : ∀ i < a, ∀ v, fiberSize tail (I i) v ≤ q)
    (hdef : ∀ i < a, A.ncard - (I i).ncard = i + 1)
    (hNoDef : ∀ i < a, ∀ v ∈ reverseLevels M tail (E i) (I i) (len i - 1),
      ¬ fiberSize tail (I i) v < q)
    (hR : ∀ i < a, (I i).ncard ≤ r) :
    (∑ i ∈ range a, len i) ≤ a + r * (r.log2 + 2) := by
  apply sum_augmentLengths_of_deficit (k := r.log2 + 1)
    (har.trans (Nat.lt_log2_self (n := r)).le)
  intro i hi
  have h := mul_deficit_le_of_no_deficient M tail (hAE i hi) hA hcapA (hcapI i hi)
    (hNoDef i hi) (hR i hi)
  rwa [hdef i hi] at h

/-- Number of further possible augmentations when no deficient tail is
reachable within a positive cutoff. -/
theorem long_phase_deficit {α V : Type*} [Finite α] [Finite V]
    (M : Matroid α) (tail : α → V) {E I A : Set α} {q L r : ℕ}
    (hAE : A ⊆ E) (hA : M.Indep A) (hLpos : 0 < L)
    (hcapA : ∀ v, fiberSize tail A v ≤ q) (hcapI : ∀ v, fiberSize tail I v ≤ q)
    (hL : ∀ v ∈ reverseLevels M tail E I L, ¬ fiberSize tail I v < q)
    (hr : I.ncard ≤ r) :
    A.ncard - I.ncard ≤ r / L :=
  (Nat.le_div_iff_mul_le hLpos).2
    (by rw [Nat.mul_comm]; exact mul_deficit_le_of_no_deficient M tail hAE hA hcapA hcapI hL hr)

/-- The two cutoff-dependent arithmetic charges balance at one plus the
integer square root of the rank bound. -/
theorem balanced_split_arithmetic (n r : ℕ) :
    n * (r.sqrt + 1) + n * (r / (r.sqrt + 1)) ≤ n * (2 * r.sqrt + 1) := by
  have hh : r / (r.sqrt + 1) < r.sqrt + 1 :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).2 (Nat.lt_succ_sqrt r)
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

end CutQueryComplexity.Cut48.DirectedGlobal
