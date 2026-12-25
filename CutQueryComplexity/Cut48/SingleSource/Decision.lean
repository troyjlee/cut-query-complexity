import CutQueryComplexity.Cut48.SingleSource.Counting
import CutQueryComplexity.Model.Composition

set_option autoImplicit false

/-! # Transfer from fixed-input certificates to the repository decision-tree model -/

namespace CutQueryComplexity.Cut48.SingleSource

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

theorem certificate_of_decisionTree {q : ℕ}
    (P : DiGraph V → Prop) (tree : DTree (Finset V) ℕ Bool q)
    (correct : ∀ G : DiGraph V, G.Simple → (tree.eval G.out = true ↔ P G))
    (G : DiGraph V) (hG : G.Simple) :
    ∃ Q : Finset (Finset V), Q.card ≤ q ∧ Certifies P G Q := by
  let qs := (DTree.transcript G.out tree).map Prod.fst
  refine ⟨qs.toFinset, ?_, ?_⟩
  · calc
      qs.toFinset.card ≤ qs.length := List.toFinset_card_le qs
      _ = tree.cost G.out := by simp [qs, DTree.transcript_length]
      _ ≤ q := tree.cost_le G.out
  · intro H hH hagree
    have hrun := DTree.run_eq_of_agree tree G.out H.out (fun S a h => by
      symm
      apply hagree S
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(S, a), h, rfl⟩))
    rw [← correct H hH, ← correct G hG]
    exact Iff.of_eq (congrArg (fun p : Bool × ℕ => p.1 = true) hrun).symm

/-- A correct deterministic decision tree is subject to the same finite counting lower bound,
with its full advertised budget on the right-hand side. -/
theorem decisionTree_count
    (F : (I → ℤ) → DiGraph V)
    (simple : ∀ z, Legal z → (F z).Simple)
    (coef : Finset V → I → ℤ)
    (affine : ∀ z, Legal z → ∀ S : Finset V,
      ((F z).out S : ℤ) = (F 0).out S + ∑ i, coef S i * z i)
    (P : DiGraph V → Prop) (center : P (F 0))
    (off : ∀ z, Legal z → z ≠ 0 → ¬ P (F z))
    {q : ℕ} (tree : DTree (Finset V) ℕ Bool q)
    (correct : ∀ G : DiGraph V, G.Simple → (tree.eval G.out = true ↔ P G)) :
    2 ^ Fintype.card I ≤ (Fintype.card V ^ 2 + 1) ^ q := by
  obtain ⟨Q, hQ, hc⟩ := certificate_of_decisionTree P tree correct (F 0)
    (simple 0 (by intro i; change -1 ≤ (0 : ℤ) ∧ 0 ≤ (1 : ℤ); decide))
  exact (certificate_count F simple coef affine P center off Q hc).trans
    (Nat.pow_le_pow_right (by omega) hQ)

end CutQueryComplexity.Cut48.SingleSource
