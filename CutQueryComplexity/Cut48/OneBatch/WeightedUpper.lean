
import CutQueryComplexity.Graph.Weighted
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

/-! # Exact weighted undirected reconstruction in one public batch -/

namespace CutQueryComplexity.Cut48.OneBatch

open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

private def squareShore : V ⊕ (V × V) → Finset V
  | .inl v => {v}
  | .inr (u,v) => {u,v}

private def pairEstimate (reply : V ⊕ (V × V) → ℝ) (u v : V) : ℝ :=
  (reply (.inl u) + reply (.inl v) - (reply (.inr (u,v)) + reply (.inr (v,u))) / 2) / 2

private def squareDecode (reply : V ⊕ (V × V) → ℝ) : WeightedGraph V where
  w u v := if u = v then 0 else max 0 (pairEstimate reply u v)
  nonneg u v := by split <;> first | exact le_refl _ | exact le_max_left _ _
  diag v := by simp
  symm u v := by
    by_cases hu : u = v
    · subst v; rfl
    · simp only [hu, Ne.symm hu, ite_false]
      congr 1
      unfold pairEstimate
      ring

private theorem squareDecode_correct (G : WeightedGraph V) :
    squareDecode (fun i => G.cut (squareShore i)) = G := by
  ext u v
  by_cases hu : u = v
  · subst v; simp [squareDecode, G.diag]
  · simp only [squareDecode, hu, ite_false, pairEstimate, squareShore]
    have h : ({u,v} : Finset V) = {v,u} := by ext x; simp [or_comm]
    rw [← h]
    rw [show (G.cut {u,v} + G.cut {u,v})/2 = G.cut {u,v} by ring]
    rw [← G.edge_eq_three_cuts hu, max_eq_right (G.nonneg u v)]

/-- After querying all singletons and pairs in one batch, all weights are
known exactly. Every offline function of the graph can therefore be evaluated
from the same transcript, including optimum shores and values. -/
theorem exists_weighted_one_batch_reconstruction (n : ℕ) :
    ∃ (query : Fin (n+n^2) → Finset (Fin n))
      (decode : (Fin (n+n^2) → ℝ) → WeightedGraph (Fin n)),
      ∀ G, decode (fun i => G.cut (query i)) = G := by
  have h : Fintype.card (Fin n ⊕ (Fin n × Fin n)) = n+n^2 := by simp [pow_two]
  let e : (Fin n ⊕ (Fin n × Fin n)) ≃ Fin (n+n^2) :=
    (Fintype.equivFin _).trans (Equiv.cast (congrArg Fin h))
  refine ⟨fun i => squareShore (e.symm i), fun r => squareDecode (r ∘ e), ?_⟩
  intro G
  simpa [Function.comp_def] using squareDecode_correct G

end
end CutQueryComplexity.Cut48.OneBatch
