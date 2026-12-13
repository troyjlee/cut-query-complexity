import CutQueryComplexity.UnitAllPairsMinCut.Rounds
import CutQueryComplexity.AllPairs.Representation

/-! # Final recovery of the residual graph (plan milestone 5)

For every vertex `v`: query the external degree `d_v = e({v}, outside the block of v)`, set
`ℓ_v = max(d_v, B)`, and recover the external neighbourhood of `v` as a Boolean vector on all
vertices from the library's fixed sparse test family `sparseFamily V ℓ_v` (`sparse_decode`): each
test `X` is the rectangle from `{v}` to `X` minus the block of `v`. A failed decode gives zeros.
The recovered rows define `rowGraph`, and validated singleton cuts give the degrees
(`degreeQ`).

`recover_spec`: on an unweighted graph whose ordered boundary is at most `2 K 2^80`, the program
returns exactly `G.residual p` and `G.degree`, with at most
`finalCap N = 4N + 6144 (2^81 + 1) K` queries: `|sparseFamily V ℓ| ≤ 2048 ℓ` for
`B ≤ ℓ ≤ N` (`sparse_card_le`, since `log(2ℓ) ≥ log(2B) ≥ log(2N)/2`), and
`Σ_v ℓ_v ≤ 2M + N B`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CutQueryComplexity.UnitAllPairsMinCut

open WeightedGraph Finset AllPairsAudit AllPairs UnitGlobalMinCut Search StarContraction2022.Recovery
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The vertices outside the block of `v`. -/
def outBlock (p : V → V) (v : V) : Finset V := (fiber p (p v))ᶜ

theorem not_mem_outBlock (p : V → V) (v : V) : v ∉ outBlock p v := by simp [outBlock]

/-- Recover the external row of `v` by sparse decoding. -/
def recRow (p : V → V) (Bmin : ℕ) (v : V) : Comp (Finset V) ℝ (V → ℕ) :=
  (rectQ {v} (outBlock p v)).bind fun d =>
    (Comp.tabulate (fun X : Finset V => rectQ {v} (X ∩ outBlock p v))
        (sparseFamily V (max d Bmin)).toList).map fun ans =>
      (decode (sparse V (max d Bmin)) (sparseFamily V (max d Bmin))
        (fun X => (ans X.1).getD 0)).getD fun _ => 0

/-- The explicit graph of recovered rows. -/
def rowGraph (p : V → V) (x : V → V → ℕ) : WeightedGraph V where
  w u v := if u ≠ v ∧ p u ≠ p v ∧ (x u v = 1 ∨ x v u = 1) then 1 else 0
  symm u v := by
    congr 1
    exact propext ⟨fun h => ⟨Ne.symm h.1, Ne.symm h.2.1, h.2.2.symm⟩,
      fun h => ⟨Ne.symm h.1, Ne.symm h.2.1, h.2.2.symm⟩⟩
  nonneg u v := by split_ifs <;> norm_num
  diag u := by simp

/-- **Final recovery**: all rows, then the singleton degrees. -/
def recoverProg (p : V → V) (Bmin : ℕ) : Comp (Finset V) ℝ (WeightedGraph V × (V → ℝ)) :=
  (Comp.tabulate (fun v => recRow p Bmin v) univ.toList).bind fun rows =>
  (Comp.tabulate (fun v : V => degreeQ v) univ.toList).map fun degs =>
    (rowGraph p fun v => (rows v).getD fun _ => 0, fun v => ((degs v).getD 0 : ℝ))

/-- The true external row. -/
def trueRow (G : WeightedGraph V) (p : V → V) (v : V) : V → ℕ :=
  fun u => if u ∈ outBlock p v ∧ 0 < G.w v u then 1 else 0

theorem extDeg_eq (G : WeightedGraph V) (p : V → V) (v : V) :
    (outBlock p v ∩ adj G v).card = StarContraction2022.Recovery.measure univ (trueRow G p v) := by
  unfold StarContraction2022.Recovery.measure trueRow
  rw [sum_boole, Nat.cast_id]
  congr 1
  ext u; simp

theorem recRow_eval {G : WeightedGraph V} (hG : Unweighted G) (p : V → V) (Bmin : ℕ) (v : V) :
    (recRow p Bmin v).eval G.cut = trueRow G p v := by
  have hd : (rectQ {v} (outBlock p v)).eval G.cut = (outBlock p v ∩ adj G v).card := by
    rw [rectQ_eval hG (disjoint_singleton_left.mpr (not_mem_outBlock p v)), crossNat_singleton]
  simp only [recRow, Comp.eval_bind, Comp.eval_map]
  generalize hdg : (rectQ {v} (outBlock p v)).eval G.cut = d
  rw [hd] at hdg
  subst hdg
  set ell := max (outBlock p v ∩ adj G v).card Bmin
  have hans : ∀ X ∈ (sparseFamily V ell).toList,
      (rectQ {v} (X ∩ outBlock p v)).eval G.cut = StarContraction2022.Recovery.measure X (trueRow G p v) := by
    intro X _
    rw [rectQ_eval hG (disjoint_singleton_left.mpr fun h =>
      not_mem_outBlock p v (mem_inter.mp h).2), crossNat_singleton]
    unfold StarContraction2022.Recovery.measure trueRow
    rw [sum_boole, Nat.cast_id]
    congr 1
    ext u; simp
  have hsig : (fun X : sparseFamily V ell => (((Comp.tabulate
      (fun X : Finset V => rectQ {v} (X ∩ outBlock p v)) (sparseFamily V ell).toList).eval
        G.cut) X.1).getD 0) = signature (sparseFamily V ell) (trueRow G p v) := by
    funext X
    rw [Comp.eval_tabulate, ite_true_of (mem_toList.mpr X.2), Option.getD_some,
      hans X.1 (mem_toList.mpr X.2)]
    rfl
  have hdec : decode (sparse V ell) (sparseFamily V ell)
      (signature (sparseFamily V ell) (trueRow G p v)) = some (trueRow G p v) :=
    sparse_decode (fun u => by unfold trueRow; split_ifs <;> norm_num)
      (by rw [← extDeg_eq]; exact le_max_left _ _)
  rw [hsig, hdec, Option.getD_some]

theorem rowGraph_true {G : WeightedGraph V} (hG : Unweighted G) (p : V → V) :
    rowGraph p (fun v => trueRow G p v) = G.residual p := by
  ext u w
  simp only [rowGraph, WeightedGraph.residual, trueRow, outBlock, mem_compl, mem_fiber]
  by_cases huw : u = w
  · subst huw; simp [G.diag]
  by_cases hp : p u = p w
  · simp [hp]
  · have hp' : p w ≠ p u := Ne.symm hp
    simp only [huw, ne_eq, not_false_eq_true, hp, hp', true_and, ↓reduceIte, G.symm w u]
    rcases hG u w with h0 | h1
    · simp [h0]
    · simp [h1]

/-- **Final recovery is exact** on honest runs. -/
theorem recoverProg_eval {G : WeightedGraph V} (hG : Unweighted G) (p : V → V) (Bmin : ℕ) :
    (recoverProg p Bmin).eval G.cut = (G.residual p, G.degree) := by
  simp only [recoverProg, Comp.eval_bind, Comp.eval_map, Comp.eval_tabulate,
    ite_true_of (mem_toList.mpr (mem_univ _)), Option.getD_some, recRow_eval hG]
  rw [rowGraph_true hG]
  congr 1
  funext v
  exact degreeQ_eval hG v

/-- `|sparseFamily V ℓ| ≤ 2048 ℓ` for `B ≤ ℓ ≤ N`. -/
theorem sparse_card_le {B ell : ℕ} (hB : Fintype.card V < B ^ 2) (hBell : B ≤ ell)
    (hell : ell ≤ Fintype.card V) (h1 : 1 ≤ ell) :
    (sparseFamily V ell).card ≤ 2048 * ell := by
  have hF := sparseFamily_card_bound (C := V) ell h1 hell
  set N := Fintype.card V
  have hellR : (1 : ℝ) ≤ ell := by exact_mod_cast h1
  have hlogpos : 0 < Real.log (2 * (ell : ℝ)) := Real.log_pos (by linarith)
  have hsq : 2 * (N : ℝ) < (2 * (ell : ℝ)) ^ 2 := by
    have : (N : ℝ) < (B : ℝ) ^ 2 := by exact_mod_cast hB
    have : (B : ℝ) ≤ ell := by exact_mod_cast hBell
    nlinarith
  have hNpos : (0 : ℝ) < 2 * N := by
    have : 1 ≤ N := h1.trans hell
    have : (1 : ℝ) ≤ N := by exact_mod_cast this
    linarith
  have hlog : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log (2 * (ell : ℝ)) := by
    have h2 : Real.log ((2 * (ell : ℝ)) ^ 2) = 2 * Real.log (2 * (ell : ℝ)) := by
      rw [Real.log_pow]; push_cast; ring
    rw [← h2]
    exact Real.log_le_log hNpos hsq.le
  have key : ((sparseFamily V ell).card : ℝ) ≤ 2048 * ell := by
    calc ((sparseFamily V ell).card : ℝ) ≤ 1024 * ell * Real.log (2 * (N : ℝ)) /
          Real.log (2 * (ell : ℝ)) := hF
      _ ≤ 1024 * ell * (2 * Real.log (2 * (ell : ℝ))) / Real.log (2 * (ell : ℝ)) := by
          apply div_le_div_of_nonneg_right _ hlogpos.le
          exact mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 2048 * ell := by rw [div_eq_iff hlogpos.ne']; ring
  exact_mod_cast key

/-- The final cap. -/
def finalCap (N : ℕ) : ℕ := 4 * N + 6144 * (2 ^ 81 + 1) * KK N

theorem recRow_cost {G : WeightedGraph V} (hG : Unweighted G) (p : V → V) (Bmin : ℕ) (v : V) :
    (recRow p Bmin v).cost G.cut =
      3 + 3 * (sparseFamily V (max (outBlock p v ∩ adj G v).card Bmin)).card := by
  have hd : (rectQ {v} (outBlock p v)).eval G.cut = (outBlock p v ∩ adj G v).card := by
    rw [rectQ_eval hG (disjoint_singleton_left.mpr (not_mem_outBlock p v)), crossNat_singleton]
  simp only [recRow, Comp.cost_bind, Comp.cost_map, rectQ_cost, hd, Comp.cost_tabulate,
    sum_map_toList, sum_const, smul_eq_mul]
  ring

/-- **The cost of final recovery.** -/
theorem recoverProg_cost {G : WeightedGraph V} (hG : Unweighted G) (p : V → V)
    (hN : 2 ≤ Fintype.card V)
    (hbd : (∑ b, G.cut (fiber p b)) ≤ 2 * (KK (Fintype.card V) : ℝ) * 2 ^ 80) :
    (recoverProg p (sqB (Fintype.card V))).cost G.cut ≤ finalCap (Fintype.card V) := by
  set N := Fintype.card V
  set B := sqB N
  have hB2 := lt_sqB_sq N
  have hBN := sqB_le N hN
  have hB1 := one_le_sqB N
  have hrow : ∀ v, (recRow p B v).cost G.cut ≤ 3 + 3 * (2048 *
      ((outBlock p v ∩ adj G v).card + B)) := by
    intro v
    rw [recRow_cost hG]
    have hd : (outBlock p v ∩ adj G v).card ≤ N := card_le_univ _
    have := sparse_card_le (V := V) (B := B) hB2 (le_max_right _ _) (max_le hd hBN)
      (hB1.trans (le_max_right _ _))
    have hmax : max (outBlock p v ∩ adj G v).card B ≤ (outBlock p v ∩ adj G v).card + B :=
      max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    nlinarith
  have hsum : ∑ v, (outBlock p v ∩ adj G v).card ≤ 2 * KK N * 2 ^ 80 := by
    have h1 : (∑ v, ((outBlock p v ∩ adj G v).card : ℝ)) = ∑ b, G.cut (fiber p b) := by
      rw [← boundary_degree_sum]
      apply sum_congr rfl; intro v _
      unfold incident outBlock
      rw [← sum_subset (inter_subset_left (s₁ := (fiber p (p v))ᶜ) (s₂ := adj G v))]
      · rw [card_eq_sum_ones, Nat.cast_sum]
        apply sum_congr rfl; intro u hu
        have := (mem_adj.mp (mem_inter.mp hu).2)
        rcases hG v u with h0 | h1
        · rw [h0] at this; exact absurd this (lt_irrefl 0)
        · rw [h1]; simp
      · intro u hu hnot
        rcases hG v u with h0 | h1
        · exact h0
        · exact absurd (mem_inter.mpr ⟨hu, mem_adj.mpr (by rw [h1]; exact one_pos)⟩) hnot
    have : ((∑ v, (outBlock p v ∩ adj G v).card : ℕ) : ℝ) ≤ (2 * KK N * 2 ^ 80 : ℕ) := by
      rw [Nat.cast_sum, h1]; push_cast; linarith [hbd]
    exact_mod_cast this
  simp only [recoverProg, Comp.cost_bind, Comp.cost_map, Comp.cost_tabulate, sum_map_toList,
    degreeQ_cost, sum_const, card_univ, smul_eq_mul, mul_one]
  have hrows := sum_le_sum fun v (_ : v ∈ univ) => hrow v
  have hR : ∑ i, (3 + 3 * (2048 * ((outBlock p i ∩ adj G i).card + B))) =
      3 * N + 6144 * ∑ i, (outBlock p i ∩ adj G i).card + 6144 * (N * B) := by
    simp only [sum_add_distrib, mul_add, sum_const, card_univ, smul_eq_mul, ← mul_sum]
    ring
  rw [hR] at hrows
  have hK : N * B = KK N := rfl
  unfold finalCap
  have : 6144 * ∑ i, (outBlock p i ∩ adj G i).card ≤ 6144 * (2 * KK N * 2 ^ 80) :=
    Nat.mul_le_mul_left _ hsum
  have e : 6144 * (2 * KK N * 2 ^ 80) + 6144 * KK N = 6144 * (2 ^ 81 + 1) * KK N := by ring
  change _ + N ≤ _
  omega

end

end CutQueryComplexity.UnitAllPairsMinCut
