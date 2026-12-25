
import CutQueryComplexity.Reconstruction.CompressedDirected.Endpoint

/-! # A single public batch for simple undirected minimum cuts

A simple undirected cut oracle is exactly the outgoing-cut oracle of its
bidirection. Reuse the separating-family decoder, then minimize offline.
The same transcript returns global and every fixed-terminal shore and value.
-/

namespace CutQueryComplexity.Cut48.OneBatch

open DirectedCertificate Reconstruction
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

private def bidirect (G : WeightedGraph V) : WeightedDiGraph V :=
  ⟨G.w, G.nonneg, G.diag⟩

private abbrev CIndex (V : Type) [Fintype V] [DecidableEq V] :=
  CompressedDirected.Index V

def simpleBatchShore : CIndex V → Finset V := CompressedDirected.shore

private def simpleBatchData (reply : CIndex V → ℝ) : DirectedData V :=
  ⟨CompressedDirected.decodeSym reply, CompressedDirected.decodeImbalance reply⟩

def simpleBatchAnswer (reply : CIndex V → ℝ) :
    AllPairs.STAnswer V × AllPairs.Answers V :=
  let D := simpleBatchData reply
  (D.globalAnswer, D.allPairsAnswers)

theorem simpleBatchAnswer_correct (G : WeightedGraph V)
    (hu : ∀ u v, G.w u v = 0 ∨ G.w u v = 1) (hn : 2 ≤ Fintype.card V) :
    let out := simpleBatchAnswer (fun i => G.cut (simpleBatchShore i))
    IsMinCut G out.1.shore ∧ out.1.value = mincutValue G ∧
      ∀ s t, s ≠ t → IsSTMinCut G s t (out.2 s t).shore ∧
        (out.2 s t).value = G.cut (out.2 s t).shore := by
  let H := bidirect G
  have hH : CompressedDirected.Unit H := hu
  have hcut (S : Finset V) : H.out S = G.cut S := rfl
  let D := simpleBatchData (fun i => G.cut (simpleBatchShore i))
  have hs : D.sym = H.sym := by
    exact CompressedDirected.decodeSym_correct H hH
  have hb : D.imbalance = H.imbalance := by
    exact CompressedDirected.decodeImbalance_correct H
  change IsMinCut G D.globalAnswer.shore ∧ D.globalAnswer.value = mincutValue G ∧ _
  obtain ⟨hd, hv, _⟩ := D.globalAnswer_correct H hs hb hn
  have hg : IsMinCut G D.globalAnswer.shore := hd
  obtain ⟨T,hT,hval⟩ := exists_isMinCut G ⟨_, (mem_properShores _).mpr hg.1⟩
  refine ⟨hg, hv.trans ((le_antisymm (hg.2 _ hT.1) (hT.2 _ hg.1)).trans hval), ?_⟩
  intro s t hst
  obtain ⟨hS, hT, hval, hmin⟩ := D.allPairsAnswers_correct H hs hb s t hst
  exact ⟨⟨hS, hT, hmin⟩, hval⟩

/-- Literal single-batch algorithm with a counted finite response vector. -/
theorem exists_simple_one_batch_minimum_cut (n : ℕ) (hn : 2 ≤ n) :
    ∃ (q : ℕ) (query : Fin q → Finset (Fin n))
      (answer : (Fin q → ℝ) → AllPairs.STAnswer (Fin n) × AllPairs.Answers (Fin n)),
    (q : ℝ) ≤ CompressedDirected.headlineConstant * (n : ℝ)^2 / Real.log (2 * (n : ℝ)) ∧
    ∀ (G : WeightedGraph (Fin n)), (∀ u v, G.w u v = 0 ∨ G.w u v = 1) →
      let out := answer (fun i => G.cut (query i))
      IsMinCut G out.1.shore ∧ out.1.value = mincutValue G ∧
        ∀ s t, s ≠ t → IsSTMinCut G s t (out.2 s t).shore ∧
          (out.2 s t).value = G.cut (out.2 s t).shore := by
  let q := Fintype.card (CIndex (Fin n))
  let e : CIndex (Fin n) ≃ Fin q := Fintype.equivFin _
  refine ⟨q, fun j => simpleBatchShore (e.symm j), fun a => simpleBatchAnswer (a ∘ e), ?_, ?_⟩
  · dsimp [q]
    rw [CompressedDirected.index_card]
    simpa [CompressedDirected.headlineConstant] using
      CompressedDirected.budget_bound (V := Fin n) (by simpa using (show 1 ≤ n by omega))
  · intro G hu
    simpa [Function.comp_def] using simpleBatchAnswer_correct G hu (by simpa using hn)

end
end CutQueryComplexity.Cut48.OneBatch
