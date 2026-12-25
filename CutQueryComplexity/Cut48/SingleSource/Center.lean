import CutQueryComplexity.Cut48.SingleSource.Degrees

set_option autoImplicit false

namespace CutQueryComplexity.Cut48.SingleSource.Serial

open Finset
variable {g k : ℕ}

/-- All left vertices, and those in strictly earlier layers than a target. -/
def leftSet (g k : ℕ) : Finset (Vertex g k) :=
  univ.image fun p : Layer g × Side k => Vertex.left p.1 p.2

def earlierLeft (h : Layer g) (k : ℕ) : Finset (Vertex g k) :=
  univ.image fun p : Fin h.val × Side k =>
    Vertex.left ⟨p.1.val, p.1.isLt.trans h.isLt⟩ p.2

@[simp] theorem left_mem_leftSet (h : Layer g) (a : Side k) :
    Vertex.left h a ∈ leftSet g k :=
  mem_image.mpr ⟨(h, a), mem_univ _, rfl⟩

theorem exists_left_of_mem {v : Vertex g k} (hv : v ∈ leftSet g k) :
    ∃ h a, v = Vertex.left h a := by
  obtain ⟨p, _, he⟩ := mem_image.mp hv
  exact ⟨p.1, p.2, he.symm⟩

@[simp] theorem left_mem_earlier (h j : Layer g) (a : Side k) :
    Vertex.left j a ∈ earlierLeft h k ↔ j.val < h.val := by
  constructor
  · intro hj
    obtain ⟨p, _, hp⟩ := mem_image.mp hj
    have he := (Vertex.left.inj hp).1
    have he' := congrArg Fin.val he
    exact he' ▸ p.1.isLt
  · intro hh
    exact mem_image.mpr ⟨(⟨j.val, hh⟩, a), mem_univ _, rfl⟩

theorem card_earlier (h : Layer g) :
    (earlierLeft h k).card = h.val * (2 * k) := by
  unfold earlierLeft
  rw [Finset.card_image_of_injective]
  · simp [Side, mul_comm]
  · intro p q hp
    obtain ⟨h₀, h₁⟩ := Vertex.left.inj hp
    exact Prod.ext (Fin.ext (congrArg (fun j : Layer g => j.val) h₀)) h₁

theorem card_left_inter (S : Finset (Vertex g k)) :
    ((leftSet g k) ∩ S).card = ∑ p : Layer g × Side k,
      if Vertex.left p.1 p.2 ∈ S then 1 else 0 := by
  classical
  have he : (leftSet g k) ∩ S =
      (univ.filter (fun p : Layer g × Side k => Vertex.left p.1 p.2 ∈ S)).image
        (fun p => Vertex.left p.1 p.2) := by
    ext v
    simp only [mem_inter, leftSet, mem_image, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨⟨p, hp⟩, hv⟩
      exact ⟨p, hp.symm ▸ hv, hp⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, rfl⟩, hp⟩
  rw [he, Finset.card_image_of_injective]
  · simp
  · intro p q hp
    exact Prod.ext (Vertex.left.inj hp).1 (Vertex.left.inj hp).2

theorem sum_div_on_shore (S : Finset (Vertex g k)) (hr : Vertex.src ∈ S)
    (hz : Vertex.snk ∉ S) :
    ∑ v ∈ S, div (flow g k) v = (supply g k : ℤ) - ((leftSet g k) ∩ S).card := by
  classical
  have hl : ∀ h : Layer g, ∀ a : Side k, div (flow g k) (.left h a) = -1 := by
    intro h a
    unfold div
    rw [flow_outdeg_left, flow_indeg_left]
    have hk := a.1.isLt
    omega
  rw [show S = univ.filter (· ∈ S) by ext; simp]
  rw [Finset.sum_filter, sum_vertex]
  have hs : ∑ p : Layer g × Side k, (if Vertex.left p.1 p.2 ∈ S then (-1 : ℤ) else 0) =
      -(∑ p : Layer g × Side k, (if Vertex.left p.1 p.2 ∈ S then (1 : ℤ) else 0)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    split <;> simp_all
  simp only [hl]
  simp only [hr, hz, ite_true, ite_false, div, flow_outdeg_src, flow_indeg_src,
    flow_outdeg_right, flow_indeg_right, flow_outdeg_feed, flow_indeg_feed,
    flow_outdeg_drain, flow_indeg_drain, flow_outdeg_amp, flow_indeg_amp,
    Int.natCast_zero, sub_self, sub_zero, ite_self, Finset.sum_const_zero, zero_add, add_zero]
  rw [hs]
  have hc := card_left_inter (g := g) (k := k) S
  have hc' :
      (((leftSet g k) ∩ S).card : ℤ) =
        ∑ p : Layer g × Side k, (if Vertex.left p.1 p.2 ∈ S then (1 : ℤ) else 0) := by
    exact_mod_cast hc
  rw [← hc', sub_eq_add_neg]
  rw [show univ.filter (· ∈ S) = S by ext; simp]

/-- Every fixed-source separating cut meets the designated lower bound in the center. -/
theorem center_meets : Meets Vertex.src (targets g k) threshold (graph g k 0) := by
  intro t ht S hr htS
  obtain ⟨⟨h, b⟩, _, rfl⟩ := Finset.mem_image.mp ht
  change supply g k - h.val * (2 * k) ≤ (graph g k 0).out S
  rw [← card_earlier (k := k) h]
  apply threshold_le_out_of_routing (graph g k 0) (flow g k) flow_le_graph (leftSet g k)
    (earlierLeft h k) (supply g k) S htS
  · exact sum_div_on_shore S hr
  · exact fun hs => cut_ge_supply_of_snk S h b hs htS
  · intro u hu
    have huL := (mem_sdiff.mp (mem_inter.mp hu).1)
    obtain ⟨j, a, rfl⟩ := exists_left_of_mem huL.1
    have hlate : h.val ≤ j.val := Nat.le_of_not_gt (fun hh => huL.2 (left_mem_earlier h j a |>.mpr hh))
    exact late_residual j h a b hlate

end CutQueryComplexity.Cut48.SingleSource.Serial
