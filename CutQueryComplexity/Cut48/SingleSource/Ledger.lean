import CutQueryComplexity.Cut48.SingleSource.Counting

set_option autoImplicit false

/-! # Saturating-flow ledger for the serial fixed-source hard family

The flows in the construction have one unit of consumption at each left vertex,
and the amplifier covers cuts that put the distant sink on the source side.
This file handles the cut inequality separately from graph layout bookkeeping. -/

namespace CutQueryComplexity.Cut48.SingleSource

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Arc capacities unused by a given flow. -/
def unused (G f : DiGraph V) : DiGraph V where
  c u v := G.c u v - f.c u v
  diag v := by simp [G.diag, f.diag]

/-- Integer flow divergence. It need not be zero at intermediate vertices. -/
def div (f : DiGraph V) (v : V) : ℤ := (f.outdeg v : ℤ) - f.indeg v

theorem cut_div (f : DiGraph V) (S : Finset V) :
    (f.out S : ℤ) = f.out Sᶜ + ∑ u ∈ S, div f u := by
  have h := f.two_mul_out S
  have hflip : f.arcs Sᶜ S = f.out Sᶜ := by simp [DiGraph.out]
  rw [DiGraph.symCut, DiGraph.pairs_eq, hflip] at h
  change 2 * (f.out S : ℤ) = ((f.out S + f.out Sᶜ : ℕ) : ℤ) +
    ∑ u ∈ S, div f u at h
  omega

theorem cap_eq_div_plus (G f : DiGraph V) (hf : ∀ u v, f.c u v ≤ G.c u v) (S : Finset V) :
    (G.out S : ℤ) = (unused G f).out S + f.out Sᶜ + ∑ u ∈ S, div f u := by
  have ha : (unused G f).out S + f.out S = G.out S := by
    unfold DiGraph.out DiGraph.arcs
    simp only [← Finset.sum_add_distrib, unused]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Nat.sub_add_cancel (hf u v)
  have hd := cut_div f S
  omega

theorem out_ge_card_of_arcs_to (G : DiGraph V) (S L : Finset V) {t : V} (ht : t ∉ S)
    (h : ∀ u ∈ L ∩ S, 1 ≤ G.c u t) :
    (L ∩ S).card ≤ G.out S := by
  calc
    (L ∩ S).card = ∑ u ∈ L ∩ S, (1 : ℕ) := by simp
    _ ≤ ∑ u ∈ L ∩ S, ∑ v ∈ Sᶜ, G.c u v := by
      refine Finset.sum_le_sum fun u hu => (h u hu).trans ?_
      exact Finset.single_le_sum (f := G.c u) (fun v _ => Nat.zero_le _) (by simpa)
    _ ≤ G.out S := by
      unfold DiGraph.out DiGraph.arcs
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => Nat.zero_le _)

/-- A family of disjoint two-edge paths crosses every separating shore at least once per path.
This allows the same amplifier vertices to serve many different target cuts. -/
theorem amplifier_lower (G : DiGraph V) (S : Finset V) {z t : V} (hz : z ∈ S)
    (ht : t ∉ S) {D : ℕ} (m : Fin D → V) (hm : Function.Injective m)
    (mz : ∀ i, m i ≠ z)
    (hstart : ∀ i, 1 ≤ G.c z (m i)) (hfinal : ∀ i, 1 ≤ G.c (m i) t) :
    D ≤ G.out S := by
  classical
  let L := Finset.univ.image m
  have hL : L.card = D := by simp [L, Finset.card_image_of_injective _ hm]
  have hzL : z ∉ L := by
    simp only [L, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact mz
  have hSplit : L.card = (L ∩ S).card + (L \ S).card := by
    have := Finset.card_sdiff_add_card_inter L S
    omega
  have hcross : (L \ S).card ≤ ∑ v ∈ Sᶜ, G.c z v := by
    calc
      (L \ S).card = ∑ v ∈ L \ S, (1 : ℕ) := by simp
      _ ≤ ∑ v ∈ L \ S, G.c z v := by
        refine Finset.sum_le_sum fun v hv => ?_
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hv).1
        exact hstart i
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun x hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2)
        (fun _ _ _ => Nat.zero_le _)
  have hlast : (L ∩ S).card ≤ ∑ u ∈ L ∩ S, ∑ v ∈ Sᶜ, G.c u v := by
    calc
      (L ∩ S).card = ∑ _u ∈ L ∩ S, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun u hu => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hu).1
        exact (hfinal i).trans (Finset.single_le_sum (f := G.c (m i))
          (fun v _ => Nat.zero_le _) (by simpa))
  have hdisj : Disjoint ({z} : Finset V) (L ∩ S) :=
    Finset.disjoint_singleton_left.mpr fun h => hzL (Finset.mem_inter.mp h).1
  have hsub : insert z (L ∩ S) ⊆ S :=
    Finset.insert_subset hz Finset.inter_subset_right
  have htosum : (∑ u ∈ insert z (L ∩ S), ∑ v ∈ Sᶜ, G.c u v) ≤ G.out S := by
    unfold DiGraph.out DiGraph.arcs
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert (Finset.disjoint_singleton_left.mp hdisj)] at htosum
  omega

/-- Residual arcs include both unused forward capacity and reversals of used capacity. -/
def residual (G f : DiGraph V) : DiGraph V where
  c u v := (unused G f).c u v + f.c v u
  diag v := by simp [unused, G.diag, f.diag]

theorem residual_out (G f : DiGraph V) (S : Finset V) :
    (residual G f).out S = (unused G f).out S + f.out Sᶜ := by
  unfold residual DiGraph.out DiGraph.arcs
  rw [compl_compl]
  simp only [Finset.sum_add_distrib]
  exact congrArg (_ + ·) Finset.sum_comm

/-- Center lower bound assuming only the locally checkable routing and residual arcs. -/
theorem threshold_le_out_of_routing
    (G f : DiGraph V) (hf : ∀ u v, f.c u v ≤ G.c u v)
    (A earlier : Finset V) (D : ℕ) {z t : V} (S : Finset V)
    (ht : t ∉ S)
    (net : z ∉ S → ∑ v ∈ S, div f v = (D : ℤ) - (A ∩ S).card)
    (amplifier : z ∈ S → D ≤ G.out S)
    (late : ∀ u ∈ (A \ earlier) ∩ S, 1 ≤ (residual G f).c u t) :
    D - earlier.card ≤ G.out S := by
  by_cases hz : z ∈ S
  · have := amplifier hz; omega
  · have hNet := net hz
    have hLedger := cap_eq_div_plus G f hf S
    have hLate := out_ge_card_of_arcs_to (residual G f) S (A \ earlier) ht late
    rw [residual_out] at hLate
    have hSet : (A ∩ S) \ earlier = (A \ earlier) ∩ S := by
      ext; simp; tauto
    have hSum := Finset.card_sdiff_add_card_inter (A ∩ S) earlier
    rw [hSet] at hSum
    have hCard : ((A ∩ S) ∩ earlier).card ≤ earlier.card :=
      Finset.card_le_card Finset.inter_subset_right
    omega

end CutQueryComplexity.Cut48.SingleSource
