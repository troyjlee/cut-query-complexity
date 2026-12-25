import CutQueryComplexity.Quantum.LinearReconstruction.Graph

/-! # Exact cross-neighborhood parity sketches

For a public mask (T), six native blank-target cut queries recover simultaneously
the parity of every vertex's number of neighbors in (T), for vertices outside
(T). The result is zero on (T). This is a physical Fourier routine, not an
additional oracle assumption. The masking and query schedule are graph-independent.

The native oracle is compute/uncompute; this file counts physical queries,
not parallel query layers in the XOR oracle model.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CutQueryComplexity.Quantum.GraphLearning
noncomputable section
open QuantumQueryComplexity
open CutQueryComplexity.StarContraction2022.Quantum
open CutQueryComplexity.Quantum.LinearReconstruction
open scoped Matrix
open Matrix

abbrev ParityAnswer (n : ℕ) := RowAnswer n 1

def parityRead {n : ℕ} (G : CapacityGraph (Fin n) 1)
    (T : Finset (Fin n)) : ParityAnswer n :=
  fun v => ⟨productNat G T v % 2, by
    change productNat G T v % 2 < 2
    exact Nat.mod_lt _ (by decide)⟩

@[simp] theorem parityRead_val {n : ℕ} (G : CapacityGraph (Fin n) 1)
    (T : Finset (Fin n)) (v : Fin n) :
    (parityRead G T v).val = productNat G T v % 2 := rfl

theorem parityRead_inside {n : ℕ} (G : CapacityGraph (Fin n) 1)
    (T : Finset (Fin n)) {v : Fin n} (hv : v ∈ T) :
    (parityRead G T v).val = 0 := by simp [hv]

theorem parityRead_outside {n : ℕ} (G : CapacityGraph (Fin n) 1)
    (T : Finset (Fin n)) {v : Fin n} (hv : v ∉ T) :
    (parityRead G T v).val = (∑ u ∈ T, (G.w v u).val) % 2 := by
  rw [parityRead_val, productNat_of_not_mem G T hv]

private theorem half_phase_mod (x : ℕ) :
    cexp1 ((x : ℝ) / 2) = cexp1 (((x % 2 : ℕ) : ℝ) / 2) := by
  let k : ℕ := x / 2
  have h : (x : ℝ) = (x % 2 : ℕ) + 2 * (k : ℝ) := by
    exact_mod_cast (Nat.mod_add_div x 2).symm
  have hk : cexp1 (k : ℝ) = 1 := by
    simpa using cexp1_int (Int.ofNat k)
  calc
    _ = cexp1 (((x % 2 : ℕ) : ℝ) / 2 + (k : ℝ)) := by
      congr 1
      linarith [h]
    _ = _ := by rw [cexp1_add, hk, mul_one]

section Recover
variable {D : Type} [Fintype D] [DecidableEq D]

def parityLeft {n : ℕ} (T : D → Finset (Fin n))
    (p : D × ParityAnswer n) : Finset (Fin n) :=
  bitShore p.2 0 \ T p.1

def parityRight {n : ℕ} (T : D → Finset (Fin n))
    (p : D × ParityAnswer n) : Finset (Fin n) := T p.1

theorem parity_disjoint {n : ℕ} (T : D → Finset (Fin n))
    (p : D × ParityAnswer n) : Disjoint (parityLeft T p) (parityRight T p) :=
  Finset.disjoint_left.mpr fun _ hv hT => (Finset.mem_sdiff.mp hv).2 hT

private theorem parity_character {n : ℕ} (G : CapacityGraph (Fin n) 1)
    (T : D → Finset (Fin n)) (p : D × ParityAnswer n) :
    cexp1 ((crossNat G (parityLeft T p) (parityRight T p) : ℝ) / 2) =
      productPhase (parityRead G (T p.1)) p.2 := by
  classical
  have he : (crossNat G (parityLeft T p) (parityRight T p) : ℝ) =
      ∑ v, ((p.2 v).val : ℝ) * (productNat G (T p.1) v : ℝ) := by
    rw [parityLeft, parityRight, ← productNat_sum_eq_crossNat]
    push_cast
    simp only [bitShore, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    have hv : (p.2 v).val < 2 := (p.2 v).isLt
    have hcases : (p.2 v).val = 0 ∨ (p.2 v).val = 1 := by omega
    rcases hcases with h | h <;> simp [binaryDigit, h]
  rw [he, Finset.sum_div, productPhase]
  change cexp1 (∑ v, ((p.2 v).val : ℝ) * (productNat G (T p.1) v : ℝ) / 2) =
    cexp1 (∑ v, ((p.2 v).val : ℝ) * ((parityRead G (T p.1) v).val : ℝ) / 2)
  rw [cexp1_sum, cexp1_sum]
  apply Finset.prod_congr rfl
  intro v _
  have hv : (p.2 v).val < 2 := (p.2 v).isLt
  have hcases : (p.2 v).val = 0 ∨ (p.2 v).val = 1 := by omega
  rcases hcases with h | h
  · simp [h]
  · simpa [h] using half_phase_mod (productNat G (T p.1) v)

/-- The Fourier input, one physical three-cut phase, and inverse Fourier. -/
def recoverParity (n : ℕ) (T : D → Finset (Fin n)) :
    QRoutine (Finset (Fin n)) (CutAnswer n 1) (D × ParityAnswer n) :=
  ((rowFourierGate n 1).comp
    (crossPhase n 1 2 (parityLeft T) (parityRight T) (fun _ => 1))).comp
    (rowInverseFourierGate n 1)

@[simp] theorem recoverParity_len (n : ℕ) (T : D → Finset (Fin n)) :
    (recoverParity n T).len = 6 := by simp [recoverParity]

/-- Exact physical recovery on any retained control basis state. -/
theorem recoverParity_run_basis {n : ℕ} (T : D → Finset (Fin n))
    (G : CapacityGraph (Fin n) 1) (d : D) :
    (recoverParity n T).run (capacityRead G) *ᵥ
      qBasis (none, none, d, rowZero n 1) =
      qBasis (none, none, d, parityRead G (T d)) := by
  rw [recoverParity, QRoutine.comp_run, QRoutine.comp_run,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, rowFourierGate_zero,
    rowRegisterState_eq_workEmbed,
    crossPhase_run (by decide : 0 < 2) _ _ _ (parity_disjoint T), rowControlState_mul,
    ← rowRegisterState_eq_workEmbed]
  have hphase : (fun y : ParityAnswer n =>
      cexp1 ((1 : ℝ) * (crossNat G (parityLeft T (d, y)) (parityRight T (d, y)) : ℝ) / ((2 : ℕ) : ℝ)) *
        productUniform (Fin n) (rowModulus 1)) =
      (fun y => productUniform (Fin n) (rowModulus 1) * productPhase (parityRead G (T d)) y) := by
    funext y
    simp only [one_mul, Nat.cast_ofNat]
    rw [parity_character G T (d, y), mul_comm]
  rw [hphase, rowInverseFourierGate_decode]

theorem recoverParity_run_coherent {n : ℕ} (T : D → Finset (Fin n))
    (G : CapacityGraph (Fin n) 1) (ψ : D → ℂ) :
    (recoverParity n T).run (capacityRead G) *ᵥ
      (∑ d, ψ d • qBasis (none, none, d, rowZero n 1)) =
      ∑ d, ψ d • qBasis (none, none, d, parityRead G (T d)) := by
  rw [Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_smul, recoverParity_run_basis]

end Recover

#print axioms recoverParity_run_basis
#print axioms recoverParity_run_coherent

end
end CutQueryComplexity.Quantum.GraphLearning
