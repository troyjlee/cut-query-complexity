import CutQueryComplexity.Cut48.SingleSourceAllSizes
import CutQueryComplexity.Cut48.SingleSource.Endpoint

set_option autoImplicit false

/-! # Unconditional directed simple fixed-source lower bound at all sizes -/
namespace CutQueryComplexity.Cut48.SingleSource.Serial

/-- For every ambient size n≥16, one concrete simple YES instance forces the
fixed-source threshold predicate to have certificates of size Ω(n^{3/2}/log n).
The source and all target thresholds are public. -/
theorem fixed_source_certificate_all_sizes (n : ℕ) (hn : 16 ≤ n) :
    ∃ k p : ℕ, Fintype.card (Ambient k p) = n ∧
      (ambientGraph k p).Simple ∧ ambientPredicate k p (ambientGraph k p) ∧
      ∀ Q : Finset (Finset (Ambient k p)), Certifies (ambientPredicate k p) (ambientGraph k p) Q →
        (n : ℝ) * Real.sqrt n ≤
          512 * (Q.card : ℝ) * (Real.log ((n^2+1 : ℕ) : ℝ) / Real.log 2) := by
  obtain ⟨k, p, hc, h⟩ := all_sizes_of_balanced_counts
    (fun _k _hk => certificate_count_unconditional) n hn
  refine ⟨k, p, hc, Padding.simple _ (graph_simple 0), ?_, h⟩
  exact (Padding.meets_pad (graph k k 0) Vertex.src (targets k k) threshold).mpr center_meets

/-- The same fixed-source predicate needs Ω(n^{3/2}/log n) adaptive
deterministic cut queries on every ambient size n≥16. -/
theorem fixed_source_decision_all_sizes (n : ℕ) (hn : 16 ≤ n) :
    ∃ k p : ℕ, Fintype.card (Ambient k p) = n ∧
      ∀ (q : ℕ) (T : DTree (Finset (Ambient k p)) ℕ Bool q),
        (∀ G : DiGraph (Ambient k p), G.Simple →
          (T.eval G.out = true ↔ ambientPredicate k p G)) →
        (n : ℝ) * Real.sqrt n ≤
          512 * (q : ℝ) * (Real.log ((n^2+1 : ℕ) : ℝ) / Real.log 2) :=
  all_sizes_decision_of_balanced_counts (fun _k _hk => certificate_count_unconditional) n hn

#print axioms fixed_source_certificate_all_sizes
#print axioms fixed_source_decision_all_sizes
end CutQueryComplexity.Cut48.SingleSource.Serial
