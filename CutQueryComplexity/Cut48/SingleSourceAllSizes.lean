import CutQueryComplexity.Cut48.SingleSourceScaling
import CutQueryComplexity.Cut48.SingleSourcePadding
import CutQueryComplexity.Cut48.SingleSource.Decision
import CutQueryComplexity.Cut48.SingleSource.Capacity

set_option autoImplicit false

/-! # Padded all-size fixed-source endpoint from the exact seed count -/
namespace CutQueryComplexity.Cut48.SingleSource.Serial

open Finset

abbrev Ambient (k p : ℕ) := Vertex k k ⊕ Fin p

def ambientGraph (k p : ℕ) : DiGraph (Ambient k p) :=
  Padding.pad (graph k k 0)

def ambientPredicate (k p : ℕ) (G : DiGraph (Ambient k p)) : Prop :=
  Meets (.inl .src) (Padding.lift (targets k k))
    (Sum.elim threshold (fun _ => 0)) G

/-- The honest count-to-all-size lift. A separate concrete routing and
tight-witness proof supplies `counts`. -/
theorem all_sizes_of_balanced_counts
    (counts : ∀ k : ℕ, 1 ≤ k → ∀ Q : Finset (Finset (Vertex k k)),
      Certifies (Meets Vertex.src (targets k k) threshold) (graph k k 0) Q →
      2 ^ ((k+1)*k^2) ≤ (Fintype.card (Vertex k k)^2+1)^Q.card)
    (n : ℕ) (hn : 16 ≤ n) :
    ∃ k p : ℕ, Fintype.card (Ambient k p) = n ∧
      ∀ Q : Finset (Finset (Ambient k p)), Certifies (ambientPredicate k p) (ambientGraph k p) Q →
        (n : ℝ) * Real.sqrt n ≤
          512 * (Q.card : ℝ) * (Real.log ((n^2+1 : ℕ) : ℝ) / Real.log 2) := by
  obtain ⟨k, hk, hfit, hsize⟩ := exists_balanced_size n hn
  let p := n - Fintype.card (Vertex k k)
  refine ⟨k, p, ?_, fun Q hQ => ?_⟩
  · change Fintype.card (Vertex k k ⊕ Fin p) = n
    rw [Fintype.card_sum, Fintype.card_fin]
    dsimp [p]
    omega
  · obtain ⟨hcert, hq⟩ := Padding.certificate_pullback (graph k k 0) Vertex.src (targets k k)
      threshold Q hQ
    apply ambient_lower_of_count n k Q.card hsize
    calc
      2^((k+1)*k^2) ≤ (Fintype.card (Vertex k k)^2+1)^(Q.image Padding.restrict).card :=
        counts k hk _ hcert
      _ ≤ (Fintype.card (Vertex k k)^2+1)^Q.card :=
        Nat.pow_le_pow_right (by omega) hq
      _ ≤ (n^2+1)^Q.card :=
        Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.pow_le_pow_left hfit _) 1) _

/-- The all-size lift also bounds deterministic decision trees. -/
theorem all_sizes_decision_of_balanced_counts
    (counts : ∀ k : ℕ, 1 ≤ k → ∀ Q : Finset (Finset (Vertex k k)),
      Certifies (Meets Vertex.src (targets k k) threshold) (graph k k 0) Q →
      2 ^ ((k+1)*k^2) ≤ (Fintype.card (Vertex k k)^2+1)^Q.card)
    (n : ℕ) (hn : 16 ≤ n) :
    ∃ k p : ℕ, Fintype.card (Ambient k p) = n ∧
      ∀ (q : ℕ) (T : DTree (Finset (Ambient k p)) ℕ Bool q),
        (∀ G : DiGraph (Ambient k p), G.Simple →
          (T.eval G.out = true ↔ ambientPredicate k p G)) →
        (n : ℝ) * Real.sqrt n ≤
          512 * (q : ℝ) * (Real.log ((n^2+1 : ℕ) : ℝ) / Real.log 2) := by
  obtain ⟨k, p, hn', h⟩ := all_sizes_of_balanced_counts counts n hn
  refine ⟨k, p, hn', fun q T hT => ?_⟩
  obtain ⟨Q, hQ, hcert⟩ := certificate_of_decisionTree (ambientPredicate k p) T hT
    (ambientGraph k p) (Padding.simple _ (graph_simple 0))
  refine (h Q hcert).trans ?_
  have hlog : 0 ≤ Real.log ((n^2+1 : ℕ) : ℝ) / Real.log 2 := by
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n^2+1)))
      (Real.log_nonneg (by norm_num))
  gcongr

#print axioms all_sizes_of_balanced_counts
#print axioms all_sizes_decision_of_balanced_counts
end CutQueryComplexity.Cut48.SingleSource.Serial
