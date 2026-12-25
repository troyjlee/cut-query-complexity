import CutQueryComplexity.Cut48.SingleSource.Counting
import CutQueryComplexity.Model.Reduction

set_option autoImplicit false

/-! # Isolated-vertex padding for the directed fixed-source lower bound -/
namespace CutQueryComplexity.Cut48.SingleSource.Padding

open Finset

variable {V P : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]

/-- Add vertices whose incident capacities are all zero. -/
def pad (G : DiGraph V) : DiGraph (V ⊕ P) where
  c
    | .inl u, .inl v => G.c u v
    | _, _ => 0
  diag v := by cases v with | inl v => exact G.diag v | inr _ => rfl

theorem simple (G : DiGraph V) (h : G.Simple) : (pad (P := P) G).Simple := by
  intro u v
  cases u <;> cases v <;> first | exact h _ _ | exact Nat.zero_le _

def restrict (S : Finset (V ⊕ P)) : Finset V :=
  univ.filter fun v => Sum.inl v ∈ S

@[simp] theorem mem_restrict (S : Finset (V ⊕ P)) (v : V) :
    v ∈ restrict S ↔ Sum.inl v ∈ S := by simp [restrict]

def lift (S : Finset V) : Finset (V ⊕ P) := S.image Sum.inl

@[simp] theorem restrict_lift (S : Finset V) : restrict (lift (P := P) S) = S := by
  ext v
  simp [lift]

private theorem out_sum_if {U : Type} [Fintype U] [DecidableEq U]
    (G : DiGraph U) (S : Finset U) :
    G.out S = ∑ u, ∑ v, if u ∈ S ∧ v ∉ S then G.c u v else 0 := by
  symm
  calc
    _ = ∑ u : U, if u ∈ S then ∑ v : U, if v ∈ Sᶜ then G.c u v else 0 else 0 := by
      refine sum_congr rfl fun u _ => ?_
      by_cases hu : u ∈ S <;> simp [hu]
    _ = ∑ u ∈ S, ∑ v : U, if v ∈ Sᶜ then G.c u v else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    _ = G.out S := by
      unfold DiGraph.out DiGraph.arcs
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]

theorem out_pad (G : DiGraph V) (S : Finset (V ⊕ P)) :
    (pad G).out S = G.out (restrict S) := by
  rw [out_sum_if, out_sum_if, Fintype.sum_sum_type]
  have hzero (u : P) : (∑ v : V ⊕ P,
      if Sum.inr u ∈ S ∧ v ∉ S then (pad G).c (.inr u) v else 0) = 0 := by
    refine sum_eq_zero fun v _ => ?_
    cases v <;> simp [pad]
  simp only [hzero, sum_const_zero, add_zero]
  refine sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_sum_type]
  simp only [pad, ite_self, sum_const_zero, add_zero, mem_restrict]

/-- Pad the thresholds as well as the graph. Zero-weight extra vertices never
create a new terminal constraint. -/
theorem meets_pad (G : DiGraph V) (r : V) (targets : Finset V) (threshold : V → ℕ) :
    Meets (Sum.inl r) (lift (P := P) targets) (Sum.elim threshold (fun _ => 0)) (pad G) ↔
      Meets r targets threshold G := by
  constructor
  · intro h t ht S hs hst
    have hh := h (Sum.inl t) (mem_image_of_mem Sum.inl ht) (lift S)
      (mem_image_of_mem Sum.inl hs) (by simpa [lift] using hst)
    simpa only [out_pad, restrict_lift, Sum.elim_inl] using hh
  · intro h t ht S hs hst
    obtain ⟨t₀, hT, rfl⟩ := mem_image.mp ht
    simpa only [out_pad, Sum.elim_inl] using h t₀ hT (restrict S) (mem_restrict _ _ |>.mpr hs)
      (fun hst' => hst (mem_restrict _ _ |>.mp hst'))

/-- Every certificate on the padded graph pulls back to a certificate no
larger on the original. The comparison graph in the padded proof need only
be one legal padding of an arbitrary original competitor. -/
theorem certificate_pullback (G : DiGraph V) (r : V) (T : Finset V) (θ : V → ℕ)
    (Q : Finset (Finset (V ⊕ P)))
    (hQ : Certifies (Meets (Sum.inl r) (lift T) (Sum.elim θ (fun _ => 0))) (pad G) Q) :
    Certifies (Meets r T θ) G (Q.image restrict) ∧ (Q.image restrict).card ≤ Q.card := by
  refine ⟨fun H hh ha => ?_, card_image_le⟩
  have hp := hQ (pad H) (simple H hh) (fun S hS => by
    simpa only [out_pad] using ha (restrict S) (mem_image_of_mem restrict hS))
  exact (meets_pad H r T θ).symm.trans (hp.trans (meets_pad G r T θ))

#print axioms certificate_pullback
end CutQueryComplexity.Cut48.SingleSource.Padding
