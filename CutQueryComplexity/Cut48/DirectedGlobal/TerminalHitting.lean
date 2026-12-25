import CutQueryComplexity.DirectedCertificate.SourceSetMain

/-!
# Large cheap cuts are hit by fixed-root terminal tests

This connects the already formalized fractional-forest deletion theorem with
the deterministic large-shore discovery step. Certificates that the rooted
packing tests succeed are explicit inputs to this separation lemma.
-/

namespace CutQueryComplexity.Cut48.DirectedGlobal

open Finset
open DirectedCertificate FractionalForest

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A source set certified by the two rooted packings hits every cheap cut
with two sufficiently large shores. In particular, testing both directions
between the distinguished root and each other member is enough. -/
theorem exists_pivot_for_large_cheap_cuts (G : WeightedDiGraph V) (r : V)
    {q δ : ℝ} (hq : 0 < q) {j h : ℕ} (hj : 1 ≤ j) (hjn : j ≤ Fintype.card V)
    (hthreshold : δ ≤ q / j * (h : ℝ))
    (hin : ∀ S : Finset V, S.Nonempty → r ∉ S → q ≤ G.out S)
    (hout : ∀ S : Finset V, S.Nonempty → r ∉ S → q ≤ G.out Sᶜ) :
    ∃ R : Finset V, r ∈ R ∧ R.card ≤ 4 * (ceilA (Fintype.card V) j - 1) + 1 ∧
      ∀ S : Finset V, h ≤ S.card → h ≤ Sᶜ.card → G.out S < δ →
        ∃ v ∈ R, v ≠ r ∧ ((r ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ r ∉ S)) := by
  classical
  obtain ⟨a, ha, has, hal⟩ := exists_inArb_packing G r q hq.le hin
  obtain ⟨b, hb, hbs, hbl⟩ := exists_outArb_packing G r q hq.le hout
  obtain ⟨R, hr, hcard, hcuts⟩ :=
    small_source_set_main G r hq a b ha has hal hb hbs hbl hj hjn
  refine ⟨R, hr, hcard, ?_⟩
  intro S hS hSc hCheap
  have hsign : 0 ≤ q / (j : ℝ) := div_nonneg hq.le (Nat.cast_nonneg _)
  have hhitS : (S ∩ R).Nonempty := by
    by_contra hh
    have hdis : Disjoint S R := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.1 hh)
    have hlarge : q / (j : ℝ) * (h : ℝ) ≤ q / (j : ℝ) * (S.card : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hS) hsign
    linarith [(hcuts S hdis).1]
  have hhitSc : (Sᶜ ∩ R).Nonempty := by
    by_contra hh
    have hdis : Disjoint Sᶜ R := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.1 hh)
    have hlarge : q / (j : ℝ) * (h : ℝ) ≤ q / (j : ℝ) * (Sᶜ.card : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hSc) hsign
    have hcut := (hcuts Sᶜ hdis).2
    rw [compl_compl] at hcut
    linarith
  by_cases hrs : r ∈ S
  · obtain ⟨v, hv⟩ := hhitSc
    have hvn := mem_compl.1 (mem_inter.1 hv).1
    exact ⟨v, (mem_inter.1 hv).2, fun he => hvn (he.symm ▸ hrs), Or.inl ⟨hrs, hvn⟩⟩
  · obtain ⟨v, hv⟩ := hhitS
    have hvs := (mem_inter.1 hv).1
    exact ⟨v, (mem_inter.1 hv).2, fun he => hrs (he ▸ hvs), Or.inr ⟨hvs, hrs⟩⟩

end CutQueryComplexity.Cut48.DirectedGlobal
