import CutQueryComplexity.AllPairsAudit.CutAlgebra

/-!
# Local stability and the exceptional vertices in the common partition

This file proves the pointwise and summed degree bounds used by the sparse
acquisition stage of the simple undirected quantum min-cut algorithm. The
balanced-split partition and the hypothesis that retained cuts are stable
are not established here.
-/

namespace CutQueryComplexity.Cut48.QuantumSimple

open CutQueryComplexity.AllPairsAudit
open scoped Classical

noncomputable section

variable {V : Type} {P : Type*} [Fintype V] [DecidableEq V]

/-- A public cell of the common partition. -/
def cell (part : V → P) (p : P) : Finset V :=
  Finset.univ.filter (fun v => part v = p)

omit [DecidableEq V] in
@[simp] theorem mem_cell {part : V → P} {p : P} {v : V} :
    v ∈ cell part p ↔ part v = p := by simp [cell]

/-- True original degree outside the vertex's current common part. -/
def outsidePart (G : WeightedGraph V) (part : V → P) (v : V) : ℝ :=
  incident G v (cell part (part v))ᶜ

/-- The cut shore after flipping one vertex. -/
def flipVertex (S : Finset V) (v : V) : Finset V :=
  if v ∈ S then S.erase v else insert v S

/-- Exact local gain under a vertex flip. -/
theorem flip_gain_eq (G : WeightedGraph V) (S : Finset V) (v : V) :
    G.cut S - G.cut (flipVertex S v) = 2 * crossing G S v - G.degree v := by
  by_cases hv : v ∈ S
  · rw [flipVertex, ite_eq_left hv, cut_erase G hv]
    ring
  · rw [flipVertex, ite_eq_right hv, cut_insert G hv, crossing, ite_eq_right hv]
    ring

omit [Fintype V] [DecidableEq V] in
private theorem incident_le_card (G : WeightedGraph V) (v : V) (T : Finset V)
    (hunit : ∀ u w, G.w u w ≤ 1) :
    incident G v T ≤ (T.card : ℝ) := by
  calc
    _ ≤ ∑ _ ∈ T, (1 : ℝ) := Finset.sum_le_sum (fun x _ => hunit v x)
    _ = _ := by simp

private theorem incident_inter_le_card_add_outside (G : WeightedGraph V) (v : V)
    (T B : Finset V) (hunit : ∀ u w, G.w u w ≤ 1) :
    incident G v T ≤ ((T ∩ B).card : ℝ) + incident G v Bᶜ := by
  have hsplit : T ∩ B ∪ (T \ B) = T := by
    ext z
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hdisj : Disjoint (T ∩ B) (T \ B) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hsz
    exact (Finset.mem_sdiff.mp hsz).2 (Finset.mem_inter.mp hz).2
  have hsum : incident G v T = incident G v (T ∩ B) + incident G v (T \ B) := by
    calc
      _ = incident G v ((T ∩ B) ∪ (T \ B)) := congrArg (incident G v) hsplit.symm
      _ = _ := Finset.sum_union (f := fun u => G.w v u) hdisj
  have hsub : T \ B ⊆ Bᶜ := fun z hz => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hz).2
  calc
    _ = incident G v (T ∩ B) + incident G v (T \ B) := hsum
    _ ≤ _ := add_le_add (incident_le_card G v _ hunit) (incident_mono G v hsub)

/-- A sufficiently high-degree stable vertex on a small same-color fragment
has at least five-sixteenths of its original degree outside the part. -/
theorem outsidePart_ge_of_stable_small_fragment
    (G : WeightedGraph V) (part : V → P) (S : Finset V) (v : V) (d : ℝ)
    (hunit : ∀ u w, G.w u w ≤ 1)
    (hdeg : d ≤ G.degree v)
    (hgain : G.cut S - G.cut (flipVertex S v) ≤ G.degree v / 4)
    (hsmall :
      (((if v ∈ S then S else Sᶜ) ∩ cell part (part v)).card : ℝ) ≤ d / 16) :
    5 * G.degree v / 16 ≤ outsidePart G part v := by
  rw [flip_gain_eq] at hgain
  have hsame := incident_add_compl G v S
  have hmass := incident_inter_le_card_add_outside G v (if v ∈ S then S else Sᶜ)
    (cell part (part v)) hunit
  by_cases hv : v ∈ S <;>
    simp [hv, crossing] at hgain hmass hsmall <;>
    unfold outsidePart <;> linarith

/-- If every cell has a small color class in the candidate shore, then
unmarked live nonterminals within each cell all have the same shore
membership. The split threshold here is a relaxed real-valued version of
the integer threshold in the algorithm. -/
theorem live_nonterminal_monochromatic
    (G : WeightedGraph V) (part : V → P) (live S : Finset V) (s t : V) (d : ℝ)
    (hunit : ∀ u v, G.w u v ≤ 1)
    (hdeg : ∀ v ∈ live, d ≤ G.degree v)
    (houtside : ∀ v ∈ live, outsidePart G part v < G.degree v / 8)
    (hgain : ∀ v ∈ live, v ≠ s → v ≠ t →
      G.cut S - G.cut (flipVertex S v) ≤ G.degree v / 4)
    (hsmall : ∀ p, (((S ∩ cell part p).card : ℕ) : ℝ) ≤ d / 16 ∨
      (((Sᶜ ∩ cell part p).card : ℕ) : ℝ) ≤ d / 16) :
    ∀ u ∈ live, ∀ v ∈ live, u ≠ s → u ≠ t → v ≠ s → v ≠ t →
      part u = part v → (u ∈ S ↔ v ∈ S) := by
  have hsurvive : ∀ x ∈ live, x ≠ s → x ≠ t →
      ¬ ((((if x ∈ S then S else Sᶜ) ∩ cell part (part x)).card : ℝ) ≤ d / 16) := by
    intro x hx hxs hxt hsmallx
    have h := outsidePart_ge_of_stable_small_fragment G part S x d hunit
      (hdeg x hx) (hgain x hx hxs hxt) hsmallx
    have hout := houtside x hx
    have hd := degree_nonneg G x
    linarith
  intro u hu v hv hus hut hvs hvt hp
  constructor
  · intro hsu
    by_contra hsv
    rcases hsmall (part u) with h | h
    · exact hsurvive u hu hus hut (by simpa [hsu] using h)
    · exact hsurvive v hv hvs hvt (by simpa [hsv, ← hp] using h)
  · intro hsv
    by_contra hsu
    rcases hsmall (part u) with h | h
    · exact hsurvive v hv hvs hvt (by simpa [hsv, ← hp] using h)
    · exact hsurvive u hu hus hut (by simpa [hsu] using h)

/-- Degree mass charged to the exception set is at most eight times the
overall outside-part degree mass. -/
theorem marked_degree_mass_le (G : WeightedGraph V) (part : V → P) (E : Finset V)
    (hmark : ∀ v ∈ E, G.degree v / 8 ≤ outsidePart G part v) :
    ∑ v ∈ E, G.degree v ≤ 8 * (∑ v, outsidePart G part v) := by
  calc
    _ ≤ ∑ v ∈ E, 8 * outsidePart G part v := by
      apply Finset.sum_le_sum
      intro v hv
      linarith [hmark v hv]
    _ = 8 * (∑ v ∈ E, outsidePart G part v) := by rw [Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
        (fun v _ _ => incident_nonneg G v _)

end

end CutQueryComplexity.Cut48.QuantumSimple
