import CutQueryComplexity.Quantum.GraphLearning.SparseCost
import CutQueryComplexity.Quantum.GraphLearning.HardFamilies

/-! # Quantum graph learning from cut queries

Exact bounded-degree learning and bounded-error sparse-edge learning, with
actual finite-workspace native cut-query algorithms. Their fixed query counts
are O(d log(en/d)) and O(sqrt(m+1)), respectively. Each public mask is acquired
by a six-query physical phase routine; only the offline decoder uses the
graph-dependent peeling certificate. No time-complexity or literal one-layer
XOR claim is made in this native oracle formalization.
-/
set_option autoImplicit false
namespace CutQueryComplexity.Quantum.GraphLearning
noncomputable section
open QuantumQueryComplexity
open scoped Classical

theorem simple_degreeBound {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ)
    (hd : ∀ v, G.degree v ≤ d) : DegreeBound (SimpleGraph.toCapacity G) d := by
  intro v
  have hrow : rowSupport (SimpleGraph.toCapacity G) v = G.neighborFinset v := by
    ext u
    simp [SimpleGraph.toCapacity]
  rw [hrow, ← SimpleGraph.degree]
  exact hd v

/-- End-to-end exact degree learner with an explicit logarithmic budget. -/
theorem simple_degree_learning (n d : ℕ) :
    ∃ (Work : Type) (_ : Fintype Work) (_ : DecidableEq Work)
      (A : CutQAlg n 1 (CapacityGraph (Fin n) 1) Work) (q : ℕ),
      q ≤ 18 * (Nat.clog 2 (n+1) +
        min (2*d) n * (Nat.clog 2 (n / min (2*d) n + 1) + 2)) ∧
      ∀ G : SimpleGraph (Fin n), (∀ v, G.degree v ≤ d) →
        A.prob (simpleRead G) q (SimpleGraph.toCapacity G) = 1 := by
  obtain ⟨k,A,hk,hA⟩ := exact_degree_learning n d
  refine ⟨BankWork n k, inferInstance, inferInstance, A, 6*k, ?_, ?_⟩
  · by_cases hs : 0 < min (2*d) n
    · exact hk.trans (degreeBudget_le n d hs)
    · have h0 : min (2*d) n = 0 := by omega
      exact hk.trans (by rw [degreeBudget_zero_of_min_eq_zero n d h0]; exact Nat.zero_le _)
  · intro G hG
    exact hA _ (simple_degreeBound G d hG)

/-- Matching-order exact upper bound, in the same scale as
simple_degree_lower. -/
theorem simple_degree_learning_order (n d : ℕ) (hd : 0 < d) (hdn : d ≤ n) :
    ∃ (Work : Type) (_ : Fintype Work) (_ : DecidableEq Work)
      (A : CutQAlg n 1 (CapacityGraph (Fin n) 1) Work) (q : ℕ),
      q ≤ 144 * (d * (Nat.log 2 (n/d)+1)) ∧
      ∀ G : SimpleGraph (Fin n), (∀ v, G.degree v ≤ d) →
        A.prob (simpleRead G) q (SimpleGraph.toCapacity G) = 1 := by
  obtain ⟨k,A,hk,hA⟩ := exact_degree_learning n d
  exact ⟨BankWork n k, inferInstance, inferInstance, A, 6*k,
    hk.trans (degreeBudget_le_order n d hd hdn),
    fun G hG => hA _ (simple_degreeBound G d hG)⟩

/-- Edge-cap learner, reconstructing every labelled simple graph with probability
at least 2/3. The empty case can trivially be handled without queries; no logarithmic factor
in the number of vertices or edges is present. -/
theorem simple_sparse_edge_learning (n m : ℕ) :
    ∃ (Work : Type) (_ : Fintype Work) (_ : DecidableEq Work)
      (A : CutQAlg n 1 (CapacityGraph (Fin n) 1) Work) (q : ℕ),
      q ≤ 324 * (Nat.sqrt (2*m)+1) ∧
      ∀ G : SimpleGraph (Fin n), G.edgeFinset.card ≤ m →
        (2/3 : ℝ) ≤ A.prob (simpleRead G) q (SimpleGraph.toCapacity G) := by
  obtain ⟨W,hW,hWeq,A,q,hq,hA⟩ := sparse_edge_learning n m
  refine ⟨W,hW,hWeq,A,q,hq,?_⟩
  intro G hG
  exact hA _ ((degreeMass_simple G).trans_le (Nat.mul_le_mul_left _ hG))

/-- The graph encoded by a unit-capacity matrix. -/
def capacityAsSimple {n : ℕ} (G : CapacityGraph (Fin n) 1) : SimpleGraph (Fin n) where
  Adj u v := G.w u v ≠ 0
  symm := ⟨fun u v h => by simpa only [G.symm v u] using h⟩
  loopless := ⟨fun v => by simp [G.diag]⟩

@[simp] theorem capacityAsSimple_roundtrip {n : ℕ} (G : CapacityGraph (Fin n) 1) :
    SimpleGraph.toCapacity (capacityAsSimple G) = G := by
  apply CapacityGraph.ext
  funext u v
  by_cases h : G.w u v = 0
  · simp [SimpleGraph.toCapacity, capacityAsSimple, h]
  · have hv : (G.w u v).val < 2 := (G.w u v).isLt
    have hn : (G.w u v).val ≠ 0 := fun he => h (Fin.ext he)
    have h1 : G.w u v = 1 := by
      apply Fin.ext
      change (G.w u v).val = 1
      omega
    simp [SimpleGraph.toCapacity, capacityAsSimple, h1]

@[simp] theorem capacityAsSimple_read {n : ℕ} (G : CapacityGraph (Fin n) 1) :
    simpleRead (capacityAsSimple G) = capacityRead G := by
  unfold simpleRead
  rw [capacityAsSimple_roundtrip]

/-- The lower bound holds for algorithms whose promise is stated using
ordinary simple graph edge counts. -/
theorem simple_sparse_edge_lower {n : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (A : CutQAlg n 1 (CapacityGraph (Fin n) 1) W)
    (m q : ℕ) (hn : 2 ≤ n) (hm : m ≤ n*n)
    (hs : ∀ G : SimpleGraph (Fin n), G.edgeFinset.card ≤ m →
      (2/3 : ℝ) ≤ A.prob (simpleRead G) q (SimpleGraph.toCapacity G)) :
    Nat.sqrt m ≤ 48*q := by
  apply sparse_lower_all A m q hn hm
  intro G hG
  have he := degreeMass_simple (capacityAsSimple G)
  rw [capacityAsSimple_roundtrip] at he
  have hE : (capacityAsSimple G).edgeFinset.card ≤ m := by omega
  have h := hs (capacityAsSimple G) hE
  simpa using h

/-- The bounded-error lower bound applies in particular to exact learning. -/
theorem simple_degree_lower {n : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (A : CutQAlg n 1 (CapacityGraph (Fin n) 1) W)
    (d q : ℕ) (hn : 2 ≤ n) (hd : 0 < d) (hdn : d ≤ n)
    (hs : ∀ G : SimpleGraph (Fin n), (∀ v, G.degree v ≤ d) →
      (2/3 : ℝ) ≤ A.prob (simpleRead G) q (SimpleGraph.toCapacity G)) :
    d * (Nat.log 2 (n/d)+1) ≤ 192*q := by
  apply degree_lower_all A d q hn hd hdn
  intro G hG
  have hdeg : ∀ v, (capacityAsSimple G).degree v ≤ d := by
    intro v
    have hrow : rowSupport G v = (capacityAsSimple G).neighborFinset v := by
      ext u
      rw [mem_rowSupport, SimpleGraph.mem_neighborFinset]
      rfl
    rw [SimpleGraph.degree, ← hrow]
    exact hG v
  simpa using hs (capacityAsSimple G) hdeg

#print axioms simple_sparse_edge_lower
#print axioms simple_degree_lower

#print axioms simple_degree_learning
#print axioms simple_degree_learning_order
#print axioms simple_sparse_edge_learning

end
end CutQueryComplexity.Quantum.GraphLearning
