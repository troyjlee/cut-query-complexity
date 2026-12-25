import CutQueryComplexity.Cut48.QuantumSimple.LaplacianBatch

/-!
# Whole degree acquisition with public intra-class information

A coherent cut product for the complement of each public class returns
all outside degrees of that class simultaneously. Known internal degrees
then give a native exact whole-vector algorithm, in particular for a
known proper coloring. No neighborhood locations are required.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace CutQueryComplexity.Cut48.QuantumSimple

open CutQueryComplexity.Probability CutQueryComplexity.Quantum.WeightedGlobalMinCut
open CutQueryComplexity.StarContraction2022.Quantum QuantumQueryComplexity
open scoped Classical

noncomputable section

variable {n W k : ℕ}

/-- Public class of one label. -/
def colorClass (color : Fin n → Fin k) (i : Fin k) : Finset (Fin n) :=
  Finset.univ.filter (fun v => color v = i)

theorem mem_own_colorClass (color : Fin n → Fin k) (v : Fin n) :
    v ∈ colorClass color (color v) := by
  simp [colorClass]

/-- The information supplied to the decoder is only the internal degree. -/
def internalDegree (G : CapacityGraph (Fin n) W) (color : Fin n → Fin k)
    (v : Fin n) : ℕ :=
  ∑ u ∈ colorClass color (color v), (G.w v u : ℕ)

def naturalDegree (G : CapacityGraph (Fin n) W) (v : Fin n) : ℕ :=
  ∑ u, (G.w v u : ℕ)

theorem outsideDegree_add_internalDegree (G : CapacityGraph (Fin n) W)
    (color : Fin n → Fin k) (v : Fin n) :
    (productRead G (colorClass color (color v))ᶜ v).val +
      internalDegree G color v = naturalDegree G v := by
  have hv : v ∉ (colorClass color (color v))ᶜ := by simp [mem_own_colorClass]
  rw [productRead_val, productNat_of_not_mem G _ hv, internalDegree, naturalDegree, add_comm]
  exact Finset.sum_add_sum_compl _ _

/-- One product query obtains every outside degree in a color class. -/
def degreeColorTree (W : ℕ) (color : Fin n → Fin k) (d₀ : Fin n → ℕ) :
    DTree (Finset (Fin n)) (ProductAnswer n W) (Fin n → ℕ) k :=
  batchTree k (fun i => (colorClass color i)ᶜ)
    (fun a v => (a (color v) v).val + d₀ v)

theorem degreeColorTree_eval (G : CapacityGraph (Fin n) W)
    (color : Fin n → Fin k) (d₀ : Fin n → ℕ) :
    (degreeColorTree W color d₀).eval (productRead G) =
      fun v => (productRead G (colorClass color (color v))ᶜ v).val + d₀ v := by
  rw [degreeColorTree, batchTree_eval]

local instance degreeVectorDecidableEq : DecidableEq (Fin n → ℕ) := Classical.decEq _


/-- On all graphs, exactly acquire the corrected outside-degree vector. -/
theorem exists_exact_corrected_outside_degrees (W : ℕ) (color : Fin n → Fin k)
    (d₀ : Fin n → ℕ) :
    ∃ (Work : Type) (_ : Fintype Work) (_ : DecidableEq Work)
      (A : CutQAlg n W (Fin n → ℕ) Work),
      ComputesWithErrorOn A (k * (12 * productBits n W)) capacityRead
        (fun G v => (productRead G (colorClass color (color v))ᶜ v).val + d₀ v) 0 := by
  let : Inhabited (ProductAnswer n W) := ⟨productZero n W⟩
  let T := degreeColorTree W color d₀
  obtain ⟨Work, hWork, hWorkEq, A, hA⟩ := T.exists_quantum productRead
  refine ⟨_, _, _, compileProductAlg n W A k, ?_⟩
  exact compileProductAlg_correct A k _ 0 (by simpa only [T, degreeColorTree_eval] using hA)

/-- The native circuit gives the true degrees on graphs matching the public correction. -/
theorem exists_exact_degrees_from_internal (W : ℕ) (color : Fin n → Fin k)
    (d₀ : Fin n → ℕ) :
    ∃ (Work : Type) (_ : Fintype Work) (_ : DecidableEq Work)
      (A : CutQAlg n W (Fin n → ℕ) Work),
      SolvesWithErrorOn A (k * (12 * productBits n W)) capacityRead
        (fun G d => (∀ v, internalDegree G color v = d₀ v) → d = naturalDegree G) 0 := by
  obtain ⟨Work, hWork, hWorkEq, A, hA⟩ := exists_exact_corrected_outside_degrees W color d₀
  refine ⟨Work, hWork, hWorkEq, A, ?_⟩
  refine computes_solves_relation hA ?_
  intro G hG
  funext v
  rw [← hG v, outsideDegree_add_internalDegree]

/-- A known proper coloring is enough for exact degrees. This statement
also covers weighted inputs whose edges respect the public coloring. -/
theorem exists_exact_degrees_from_proper_coloring (W : ℕ) (color : Fin n → Fin k) :
    ∃ (Work : Type) (_ : Fintype Work) (_ : DecidableEq Work)
      (A : CutQAlg n W (Fin n → ℕ) Work),
      SolvesWithErrorOn A (k * (12 * productBits n W)) capacityRead
        (fun G d =>
          (∀ v u, color v = color u → (G.w v u : ℕ) = 0) → d = naturalDegree G) 0 := by
  obtain ⟨Work, hWork, hWorkEq, A, hA⟩ :=
    exists_exact_degrees_from_internal W color (fun _ => 0)
  refine ⟨Work, hWork, hWorkEq, A, ?_⟩
  intro G
  apply (hA G).trans
  rw [successProbOn, successProbOn, goodProb_eq_sum_ite, goodProb_eq_sum_ite]
  apply Finset.sum_le_sum
  intro p _
  split_ifs with hs ht
  · exact le_rfl
  · exfalso
    apply ht
    intro hproper
    apply hs
    intro v
    apply Finset.sum_eq_zero
    intro u hu
    exact hproper v u ((Finset.mem_filter.mp hu).2.symm)
  · exact Complex.normSq_nonneg _
  · exact le_rfl

end

end CutQueryComplexity.Cut48.QuantumSimple
