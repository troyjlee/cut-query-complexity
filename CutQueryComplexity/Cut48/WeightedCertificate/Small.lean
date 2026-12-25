import CutQueryComplexity.Cut48.WeightedCertificate.Row
import CutQueryComplexity.DirectedCertificate.Completion.Spread

set_option autoImplicit false

/-! # Directed global cut certificates with relative residual preparation -/

namespace CutQueryComplexity.Cut48.WeightedCertificate

open DirectedCertificate
open Finset DirectedCertificate.WeightedDiGraph DirectedCertificate.Completion

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def headGraph (G : WeightedDiGraph V) (H : V → Finset V) : WeightedDiGraph V where
  c u v := if v ∈ H u then G.c u v else 0
  nonneg u v := by split_ifs <;> first | exact G.nonneg u v | exact le_rfl
  diag u := by simp [G.diag]

noncomputable def tailGraph (G : WeightedDiGraph V) (H : V → Finset V) : WeightedDiGraph V :=
  headGraph G (fun u => (H u)ᶜ)

theorem split_head_tail (G : WeightedDiGraph V) (H : V → Finset V) (u v : V) :
    G.c u v = (headGraph G H).c u v + (tailGraph G H).c u v := by
  by_cases hv : v ∈ H u <;> simp [headGraph, tailGraph, hv]

theorem headGraph_out (G : WeightedDiGraph V) (H : V → Finset V) (S : Finset V) :
    (headGraph G H).out S = ∑ u ∈ S, ∑ v ∈ (H u) \ S, G.c u v := by
  simp only [WeightedDiGraph.out, headGraph]
  apply sum_congr rfl
  intro u hu
  rw [← sum_filter]
  congr 1
  ext v
  simp only [mem_filter, mem_compl, mem_sdiff]
  tauto

theorem tailGraph_internal (G : WeightedDiGraph V) (H : V → Finset V) (S : Finset V) :
    (tailGraph G H).internal S = ∑ u ∈ S, ∑ v ∈ S ∩ (H u)ᶜ, G.c u v := by
  simp only [WeightedDiGraph.internal, headGraph, tailGraph]
  apply sum_congr rfl
  intro u hu
  rw [← sum_filter]
  congr 1

theorem tailGraph_outdeg (G : WeightedDiGraph V) (H : V → Finset V) (u : V) :
    (tailGraph G H).outdeg u = ∑ v ∈ (H u)ᶜ, G.c u v := by
  simp only [WeightedDiGraph.outdeg, headGraph, tailGraph]
  rw [← sum_filter]
  congr 1
  ext v
  simp

/-- The actual capped preparation compiles to original cut queries. In every
consistent graph, a small root-avoiding violation belongs to the *same* family.
The coefficient 1/9 lets us reuse the existing strict 9λ/8 comparison cover. -/
theorem exists_relatively_prepared_comparison {G : WeightedDiGraph V}
    (toGraph : WeightedDiGraph V → WeightedDiGraph V)
    (star : ∀ u T, Compiled G (fun G' => ∑ v ∈ T, (toGraph G').c u v))
    (hstar : ∀ u T, (star u T).cost ≤ 3)
    (r : V) {k : ℕ} (hk : 1 ≤ k) {lam : ℝ}
    (hcut : ∀ S, ProperShore S → lam ≤ (toGraph G).out S) :
    ∃ (Q : Finset (Finset V)) (A : WeightedDiGraph V),
      Q.card ≤ 200 * Fintype.card V * k ∧
      (∀ S, S.Nonempty → r ∉ S → lam ≤ A.out S) ∧
      ∀ G' : WeightedDiGraph V, Consistent G G' Q → ∀ S : Finset V,
        S.Nonempty → r ∉ S → S.card ≤ k → (toGraph G').out S < lam →
        S ∈ comparisonFamily A r lam k := by
  classical
  choose Q H hQ hrow using fun u : V => exists_compiled_relative_row G
    (fun G' v => (toGraph G').c u v) (star u) (hstar u) (fun G' => (toGraph G').nonneg u) hk
  let QQ := univ.biUnion Q
  let K := headGraph (toGraph G) H
  let L := tailGraph (toGraph G) H
  let A := comparisonGraph K L r
  refine ⟨QQ, A, ?_, ?_, ?_⟩
  · have hh := card_biUnion_le_mul (univ : Finset V) Q (200 * k) (fun u _ => hQ u)
    simpa only [QQ, card_univ, Nat.mul_assoc, Nat.mul_comm k] using hh
  · intro S hs hr
    exact (hcut S (properShore_of_not_mem hs hr)).trans
      (out_le_comparisonGraph (split_head_tail (toGraph G) H) hr)
  · intro G' hG' S hs hr hsize hviol
    let L' := tailGraph (toGraph G') H
    have hbase := fun u => hrow u G' (consistent_biUnion.mp hG' u (mem_univ u))
    have hsplit' : ∀ u v, (toGraph G').c u v = K.c u v + L'.c u v := by
      intro u v
      rw [split_head_tail (toGraph G') H u v]
      by_cases hv : v ∈ H u
      · simp [K, headGraph, hv, (hbase u).1 v hv, L']
      · simp [K, headGraph, hv, L']
    have hdeg : ∀ u, L'.outdeg u = L.outdeg u := by
      intro u
      rw [show L'.outdeg u = ∑ v ∈ (H u)ᶜ, (toGraph G').c u v from
        tailGraph_outdeg (toGraph G') H u, show L.outdeg u = ∑ v ∈ (H u)ᶜ, (toGraph G).c u v from
        tailGraph_outdeg (toGraph G) H u]
      exact (hbase u).2.1
    have hmass : L'.internal S ≤ A.out S / 9 := by
      rw [comparisonGraph_out K L hr, show K.out S = _ from headGraph_out (toGraph G) H S,
        show L'.internal S = _ from tailGraph_internal (toGraph G') H S, ← sum_add_distrib, sum_div]
      exact sum_le_sum fun u _ => by
        rw [show L.outdeg u = _ from tailGraph_outdeg (toGraph G) H u]
        exact (hbase u).2.2 S hsize
    have heq : A.out S = (toGraph G').out S + L'.internal S :=
      comparisonGraph_majorant K L hsplit' hdeg hr
    exact mem_comparisonFamily.mpr ⟨hs, hr, hsize, by linarith⟩

/-- All small root-avoiding shores of all competitors are certified by the
same original query set, using the relative preparation and the checked
arborescence cover and centroid-flow certificates. -/
theorem exists_relative_small_root_free_certificate {G : WeightedDiGraph V}
    {toGraph : WeightedDiGraph V → WeightedDiGraph V} {cost : ℕ}
    (M : ImplicitMeasures G toGraph cost)
    (star : ∀ u T, Compiled G (fun G' => ∑ v ∈ T, (toGraph G').c u v))
    (hstar : ∀ u T, (star u T).cost ≤ 3)
    (r : V) {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam)
    (hcut : ∀ S, ProperShore S → lam ≤ (toGraph G).out S) :
    ∃ Q : Finset (Finset V),
      Q.card ≤ 200 * Fintype.card V * k +
        5 * cost * Fintype.card V * Nat.clog 2 (Fintype.card V) *
          (k * Nat.clog 2 (Fintype.card V) + 1) ∧
      ∀ G' : WeightedDiGraph V, Consistent G G' Q →
        ∀ S : Finset V, S.Nonempty → r ∉ S → S.card ≤ k → lam ≤ (toGraph G').out S := by
  obtain ⟨Qp, A, hQp, hA, hprepare⟩ :=
    exists_relatively_prepared_comparison toGraph star hstar r hk hcut
  obtain ⟨trees, htrees, hcover⟩ := exists_comparison_tree_cover A r hlam hA k
  obtain ⟨Qt, hQt, hcert⟩ := exists_tree_list_certificate M hlam.le hcut r trees
  refine ⟨Qp ∪ Qt, (card_union_le _ _).trans
    (Nat.add_le_add hQp (hQt.trans (Nat.mul_le_mul_left _ htrees))), ?_⟩
  intro G' hG' S hs hr hsize
  by_contra hviol
  exact hviol (hcert G' (hG'.mono subset_union_right) S hr
    (hcover S (hprepare G' (hG'.mono subset_union_left) S hs hr hsize (lt_of_not_ge hviol))))

/-- Small source shores and small complement shores in a pruned graph. -/
theorem exists_relative_pruned_small_certificate {G : WeightedDiGraph V} (C : PruningCert G)
    (r : V) {k : ℕ} (hk : 1 ≤ k) (hkn : k < Fintype.card V) (hlam : 0 < G.minValue) :
    ∃ Q : Finset (Finset V),
      Q.card ≤ 400 * Fintype.card V * k +
        30 * Fintype.card V * Nat.clog 2 (Fintype.card V) *
          (k * Nat.clog 2 (Fintype.card V) + 1) +
        60 * Fintype.card V * (k + 1) ∧
      ∀ G' : WeightedDiGraph V, Consistent G G' Q → ∀ S : Finset V,
        ProperShore S → (S.card ≤ k ∨ Sᶜ.card ≤ k) → G.minValue ≤ (C.toGraph G').out S := by
  classical
  have hcut : ∀ S, ProperShore S → G.minValue ≤ (C.toGraph G).out S := by
    rw [C.toGraph_self_eq]
    exact C.lam_le_out
  have hrevcut : ∀ S, ProperShore S → G.minValue ≤ (C.toGraph G).rev.out S := by
    intro S hS
    rw [WeightedDiGraph.rev_out]
    exact hcut Sᶜ (properShore_compl hS)
  obtain ⟨Qf, hQf, hforward⟩ := exists_relative_small_root_free_certificate C.measures
    C.outStar C.outStar_cost r hk hlam hcut
  obtain ⟨Qr, hQr, hreverse⟩ := exists_relative_small_root_free_certificate
    (reverseMeasures C.measures) C.inStar C.inStar_cost r hk hlam hrevcut
  obtain ⟨Qt, hQt, hterminal⟩ := exists_root_small_both_certificate C.measures hcut r hkn
  refine ⟨(Qf ∪ Qr) ∪ Qt, ?_, fun G' hc S hS hsize => ?_⟩
  · exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add hQf hQr)) hQt) |>.trans_eq (by ring)
  · have hf := hforward G' (hc.mono (subset_union_left.trans subset_union_left))
    have hr := hreverse G' (hc.mono (subset_union_right.trans subset_union_left))
    have ht := hterminal G' (hc.mono subset_union_right)
    rcases hsize with hs | hs
    · by_cases hrS : r ∈ S
      · exact ht S (Or.inl ⟨hrS, hs⟩)
      · exact hf S hS.1 hrS hs
    · by_cases hrS : r ∈ S
      · have h := hr Sᶜ (properShore_compl hS).1 (by simpa using hrS) hs
        simpa only [WeightedDiGraph.rev_out, compl_compl] using h
      · exact ht S (Or.inr ⟨hrS, hs⟩)

end CutQueryComplexity.Cut48.WeightedCertificate

#print axioms CutQueryComplexity.Cut48.WeightedCertificate.exists_relative_pruned_small_certificate
