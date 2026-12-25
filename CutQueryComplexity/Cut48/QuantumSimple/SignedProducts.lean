import CutQueryComplexity.Cut48.QuantumSimple.LaplacianBatch
import CutQueryComplexity.Quantum.WeightedGlobalMinCut.SpectralProg

/-! # Exact cut-query Laplacian products on signed integer numerators

This is a public-vector input/output algorithm. It is not by itself a clean
coherently controlled matrix-vector oracle for the Gaussian estimator.
A dyadic product is obtained by scaling the exact output by the public
power-of-two denominator.
-/

set_option autoImplicit false

namespace CutQueryComplexity.Cut48.QuantumSimple

open CutQueryComplexity.Quantum.WeightedGlobalMinCut QuantumQueryComplexity
open scoped Classical

noncomputable section

variable {n W b : ℕ}

/-- Signed integer matrix-vector product for the graph Laplacian. -/
def signedLapProduct (G : CapacityGraph (Fin n) W) (x : Fin n → ℤ)
    (v : Fin n) : ℤ :=
  ∑ u, ((G.w v u : ℕ) : ℤ) * (x v - x u)

def signedBitShore (x : Fin n → ℤ) (i : Fin (b * 2)) : Finset (Fin n) :=
  let p : Fin b × Fin 2 := finProdFinEquiv.symm i
  Finset.univ.filter fun u =>
    (if p.2 = 0 then 0 < x u else x u < 0) ∧ (x u).natAbs.testBit p.1.val

def combineSignedBits (a : Fin (b * 2) → Fin n → ℤ) (v : Fin n) : ℤ :=
  ∑ j : Fin b, (2 : ℤ) ^ j.val *
    (a (finProdFinEquiv (j, (0 : Fin 2))) v -
      a (finProdFinEquiv (j, (1 : Fin 2))) v)

theorem booleanLaplacian_as_weighted_sum (G : CapacityGraph (Fin n) W)
    (S : Finset (Fin n)) (v : Fin n) :
    booleanLaplacian G S v =
      ∑ u ∈ S, ((if u = v then ∑ w, ((G.w v w : ℕ) : ℤ) else 0) -
        ((G.w v u : ℕ) : ℤ)) := by
  rw [Finset.sum_sub_distrib, booleanLaplacian, Finset.sum_ite_eq']

theorem signedLapProduct_as_weighted_sum (G : CapacityGraph (Fin n) W)
    (x : Fin n → ℤ) (v : Fin n) :
    signedLapProduct G x v =
      ∑ u, ((if u = v then ∑ w, ((G.w v w : ℕ) : ℤ) else 0) -
        ((G.w v u : ℕ) : ℤ)) * x u := by
  simp_rw [signedLapProduct, mul_sub, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]

theorem combineSignedBits_eq (G : CapacityGraph (Fin n) W) (x : Fin n → ℤ)
    (hb : ∀ u, x u < (2 : ℤ) ^ b ∧ -(2 : ℤ) ^ b < x u) :
    combineSignedBits (fun i => booleanLaplacian G (signedBitShore (b := b) x i)) =
      signedLapProduct G x := by
  funext v
  rw [combineSignedBits, signedLapProduct_as_weighted_sum, weighted_sum_bits _ _ _ b (fun u _ => hb u)]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  simp [signedBitShore, booleanLaplacian_as_weighted_sum]

local instance vectorDecidableEq : DecidableEq (Fin n → ℤ) := Classical.decEq _

/-- The public signed numerator vector costs four products per bit plane. -/
theorem exists_exact_signed_unit_laplacian (x : Fin n → ℤ)
    (hb : ∀ u, x u < (2 : ℤ) ^ b ∧ -(2 : ℤ) ^ b < x u) :
    ∃ (Work : Type) (_ : Fintype Work) (_ : DecidableEq Work)
      (A : CutQAlg n 1 (Fin n → ℤ) Work),
      ComputesWithErrorOn A (48 * b * Nat.clog 2 (n + 1)) capacityRead
        (fun G => signedLapProduct G x) 0 := by
  obtain ⟨Work, hWF, hWD, A, hA⟩ :=
    exists_exact_unit_laplacian_batch (signedBitShore (b := b) x)
  let _ : DecidableEq (Fin (b * 2) → Fin n → ℤ) := Classical.decEq _
  let sel (_ : Fin (b * 2) → Fin n → ℤ) (_ : Fin 0) : Option (Finset (Fin n)) := none
  let dec (a : Fin (b * 2) → Fin n → ℤ) (_ : Fin 0 → Option (CutAnswer n 1)) :=
    combineSignedBits a
  have h := computes_postQuery (k := 0) hA sel dec (g := fun G => signedLapProduct G x)
    (fun G => combineSignedBits_eq G x hb)
  have hcount : 24 * (b * 2) * Nat.clog 2 (n + 1) + 0 = 48 * b * Nat.clog 2 (n + 1) := by ring
  exact ⟨_, _, _, _, hcount ▸ h⟩

end

end CutQueryComplexity.Cut48.QuantumSimple
