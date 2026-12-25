import CutQueryComplexity.Quantum.WeightedGlobalMinCut.HashCount
import CutQueryComplexity.StarContraction2022.Quantum.CutProduct
import CutQueryComplexity.Quantum.ClassicalCompiler

/-!
# Exact Boolean product acquisition from native coherent cut queries

Two complementary cut products give the Laplacian times a shore's
indicator, without needing degrees. They also give the adjacency
product if the exact degree vector is supplied. The batch here is a
checked program in the native model, not a black-box product assumption.
-/

set_option autoImplicit false

namespace CutQueryComplexity.Cut48.QuantumSimple

open CutQueryComplexity.Probability CutQueryComplexity.Quantum.WeightedGlobalMinCut
open CutQueryComplexity.StarContraction2022.Quantum QuantumQueryComplexity
open scoped Classical

noncomputable section

variable {n W m : ℕ}

/-- The exact integer Laplacian product on the indicator of S. -/
def booleanLaplacian (G : CapacityGraph (Fin n) W) (S : Finset (Fin n)) (v : Fin n) : ℤ :=
  (if v ∈ S then ∑ u, ((G.w v u : ℕ) : ℤ) else 0) -
    ∑ u ∈ S, ((G.w v u : ℕ) : ℤ)

/-- The exact integer adjacency product on the indicator of S. -/
def booleanAdjacency (G : CapacityGraph (Fin n) W) (S : Finset (Fin n)) (v : Fin n) : ℤ :=
  ∑ u ∈ S, ((G.w v u : ℕ) : ℤ)

theorem booleanLaplacian_eq_product_difference (G : CapacityGraph (Fin n) W)
    (S : Finset (Fin n)) (v : Fin n) :
    booleanLaplacian G S v =
      ((productRead G Sᶜ v).val : ℤ) - ((productRead G S v).val : ℤ) := by
  by_cases hv : v ∈ S
  · have hc : v ∉ Sᶜ := by simp [hv]
    rw [booleanLaplacian, ite_eq_left hv, productRead_val, productRead_val,
      productNat_of_mem G S hv, productNat_of_not_mem G Sᶜ hc, Nat.cast_sum, Int.natCast_zero,
      sub_zero]
    have h := Finset.sum_add_sum_compl S (fun u => ((G.w v u : ℕ) : ℤ))
    linarith
  · have hc : v ∈ Sᶜ := by simp [hv]
    rw [booleanLaplacian, ite_eq_right hv, productRead_val, productRead_val,
      productNat_of_mem G Sᶜ hc, productNat_of_not_mem G S hv, Nat.cast_sum, Int.natCast_zero]

theorem booleanAdjacency_eq_of_exact_degrees (G : CapacityGraph (Fin n) W)
    (D : Fin n → ℤ) (hD : ∀ v, D v = ∑ u, ((G.w v u : ℕ) : ℤ))
    (S : Finset (Fin n)) (v : Fin n) :
    booleanAdjacency G S v = (if v ∈ S then D v else 0) - booleanLaplacian G S v := by
  simp [booleanAdjacency, booleanLaplacian, hD]

/-- Public pair of complementary shores for each sketch. -/
def laplacianShoreBatch (S : Fin m → Finset (Fin n)) (i : Fin (m * 2)) :
    Finset (Fin n) :=
  let p : Fin m × Fin 2 := finProdFinEquiv.symm i
  if p.2 = 0 then S p.1 else (S p.1)ᶜ

theorem laplacianShoreBatch_zero (S : Fin m → Finset (Fin n)) (i : Fin m) :
    laplacianShoreBatch S (finProdFinEquiv (i, 0)) = S i := by
  simp [laplacianShoreBatch]

theorem laplacianShoreBatch_one (S : Fin m → Finset (Fin n)) (i : Fin m) :
    laplacianShoreBatch S (finProdFinEquiv (i, 1)) = (S i)ᶜ := by
  simp [laplacianShoreBatch]

/-- The public finite batch reads all exact signed Laplacian sketches. -/
def laplacianBatchTree (W : ℕ) (S : Fin m → Finset (Fin n)) :
    DTree (Finset (Fin n)) (ProductAnswer n W) (Fin m → Fin n → ℤ) (m * 2) :=
  batchTree (m * 2) (laplacianShoreBatch S)
    (fun a i v =>
      ((a (finProdFinEquiv (i, (1 : Fin 2))) v).val : ℤ) -
        ((a (finProdFinEquiv (i, (0 : Fin 2))) v).val : ℤ))

theorem laplacianBatchTree_eval (S : Fin m → Finset (Fin n))
    (G : CapacityGraph (Fin n) W) :
    (laplacianBatchTree W S).eval (productRead G) = fun i => booleanLaplacian G (S i) := by
  rw [laplacianBatchTree, batchTree_eval]
  funext i v
  simp only [laplacianShoreBatch_zero, laplacianShoreBatch_one,
    booleanLaplacian_eq_product_difference]

local instance laplacianOutputDecidableEq : DecidableEq (Fin m → Fin n → ℤ) := Classical.decEq _

/-- A native coherent cut-query algorithm acquires all requested products
exactly, with a fixed physical budget and no degree-oracle premise. -/
theorem exists_exact_laplacian_batch (W : ℕ) (S : Fin m → Finset (Fin n)) :
    ∃ (Work : Type) (_ : Fintype Work) (_ : DecidableEq Work)
      (A : CutQAlg n W (Fin m → Fin n → ℤ) Work),
      ComputesWithErrorOn A ((m * 2) * (12 * productBits n W))
        capacityRead (fun G => fun i => booleanLaplacian G (S i)) 0 := by
  let : Inhabited (ProductAnswer n W) := ⟨productZero n W⟩
  let T := laplacianBatchTree W S
  obtain ⟨Work, hWork, hWorkEq, A, hA⟩ := T.exists_quantum productRead
  refine ⟨_, _, _, compileProductAlg n W A (m * 2), ?_⟩
  exact compileProductAlg_correct A (m * 2) _ 0 (by
    simpa only [T, laplacianBatchTree_eval] using hA)

/-- The native query budget for unit graphs, with zero error. -/
theorem exists_exact_unit_laplacian_batch (S : Fin m → Finset (Fin n)) :
    ∃ (Work : Type) (_ : Fintype Work) (_ : DecidableEq Work)
      (A : CutQAlg n 1 (Fin m → Fin n → ℤ) Work),
      ComputesWithErrorOn A (24 * m * Nat.clog 2 (n + 1))
        capacityRead (fun G => fun i => booleanLaplacian G (S i)) 0 := by
  have hcount : m * 2 * (12 * productBits n 1) = 24 * m * Nat.clog 2 (n + 1) := by
    simp only [productBits, Nat.one_mul]
    ring
  rw [← hcount]
  exact exists_exact_laplacian_batch 1 S

end

end CutQueryComplexity.Cut48.QuantumSimple
