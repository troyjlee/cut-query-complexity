import CutQueryComplexity.DirectedCertificate.Completion.Main

set_option autoImplicit false

/-! # Relative row preparation for weighted directed certificates

We use the already certified finite half-cap bins, with a cap depending on
each actual row's head and tail. All bin and head measurements are compiled
to original cut queries before competitors are quantified.
-/

namespace CutQueryComplexity.Cut48.WeightedCertificate

open DirectedCertificate
open Finset DirectedCertificate.WeightedDiGraph DirectedCertificate.Completion

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- Pick as many largest elements as possible, up to the requested count. -/
theorem exists_largest_head (w : V → ℝ) (S : Finset V) (m : ℕ) :
    ∃ H ⊆ S, H.card = min m S.card ∧
      ∀ v ∈ H, ∀ x ∈ S \ H, w x ≤ w v := by
  induction m generalizing S with
  | zero => exact ⟨∅, empty_subset _, by simp, by simp⟩
  | succ m ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨v, hv, hvmax⟩ := exists_max_image S w hs
      obtain ⟨H, hH, hcard, htop⟩ := ih (S.erase v)
      have hvH : v ∉ H := fun h => (mem_erase.mp (hH h)).1 rfl
      refine ⟨insert v H, insert_subset hv (hH.trans (erase_subset _ _)), ?_, ?_⟩
      · rw [card_insert_of_notMem hvH, hcard, card_erase_of_mem hv]
        have := hs.card_pos
        omega
      · intro a ha x hx
        have hxs := mem_sdiff.mp hx
        have hxv : x ≠ v := fun h => hxs.2 (h ▸ mem_insert_self v H)
        rcases mem_insert.mp ha with rfl | ha
        · exact hvmax x hxs.1
        · exact htop a ha x (mem_sdiff.mpr
            ⟨mem_erase.mpr ⟨hxv, hxs.1⟩, fun h => hxs.2 (mem_insert_of_mem h)⟩)
    · rw [not_nonempty_iff_eq_empty.mp hs]
      exact ⟨∅, subset_rfl, by simp, by simp⟩

/-- A genuine cut-query preparation for one row. The full tail total is
pinned, as are all head entries. The final condition is the relative charge
for the competitor's tail lying within any small shore. -/
theorem exists_compiled_relative_row
    (G : WeightedDiGraph V) (w : WeightedDiGraph V → V → ℝ)
    (M : ∀ T : Finset V, Compiled G (fun G' => ∑ i ∈ T, w G' i))
    (hM : ∀ T, (M T).cost ≤ 3)
    (hw : ∀ G' : WeightedDiGraph V, ∀ v, 0 ≤ w G' v)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ (Q : Finset (Finset V)) (H : Finset V), Q.card ≤ 200 * k ∧
      ∀ G' : WeightedDiGraph V, Consistent G G' Q →
        (∀ v ∈ H, w G' v = w G v) ∧
        (∑ v ∈ Hᶜ, w G' v) = ∑ v ∈ Hᶜ, w G v ∧
        ∀ S : Finset V, S.card ≤ k →
          (∑ v ∈ S ∩ Hᶜ, w G' v) ≤
            ((∑ v ∈ H \ S, w G v) + (∑ v ∈ Hᶜ, w G v)) / 9 := by
  classical
  obtain ⟨H, -, hcard, htop⟩ := exists_largest_head (w G) (univ : Finset V) (32 * k)
  let T : ℝ := ∑ v ∈ Hᶜ, w G v
  have hT : 0 ≤ T := sum_nonneg fun v _ => hw G v
  have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h32 : (0 : ℝ) < 32 * k := by positivity
  have hex : ∃ a : ℝ, 0 ≤ a ∧ (∀ v ∈ Hᶜ, w G v ≤ a) ∧
      (0 < a → H.card = 32 * k ∧ ∀ v ∈ H, a ≤ w G v) := by
    by_cases he : Hᶜ.Nonempty
    · obtain ⟨v, hv, hvmax⟩ := exists_max_image Hᶜ (w G) he
      have hlt : H.card < Fintype.card V := card_lt_card
        (ssubset_of_subset_of_ne (subset_univ H) (by
          intro heq
          exact (mem_compl.mp hv) (heq ▸ mem_univ v)))
      have hcard' : H.card = min (32 * k) (Fintype.card V) := by simpa only [card_univ] using hcard
      refine ⟨w G v, hw G v, hvmax, fun _ => ⟨by omega, ?_⟩⟩
      intro x hx
      exact htop x hx v (mem_sdiff.mpr ⟨mem_univ v, mem_compl.mp hv⟩)
    · refine ⟨0, le_rfl, ?_, fun h => (lt_irrefl _ h).elim⟩
      intro v hv
      exact (he ⟨v, hv⟩).elim
  obtain ⟨a, ha, hat, hah⟩ := hex
  let B := 2 * max a (T / (32 * k))
  have hB0 : 0 ≤ B := mul_nonneg (by norm_num) (ha.trans (le_max_left _ _))
  have hcap₀ : ∀ v ∈ Hᶜ, w G v ≤ B / 2 := by
    intro v hv
    dsimp [B]
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact (hat v hv).trans (le_max_left _ _)
  let Qt := (M Hᶜ).shores
  let Qh := H.biUnion fun v => (M {v}).shores
  have hQt : Qt.card ≤ 3 := hM Hᶜ
  have hQh : Qh.card ≤ 3 * H.card := card_biUnion_le_mul _ _ _ (fun v _ => hM {v})
  have hQh' : Qh.card ≤ 96 * k := by
    exact hQh.trans (by
      rw [hcard]
      calc 3 * min (32 * k) (univ : Finset V).card ≤ 3 * (32 * k) :=
          Nat.mul_le_mul_left 3 (min_le_left _ _)
        _ = 96 * k := by ring)
  have hbase : ∀ G', Consistent G G' (Qh ∪ Qt) →
      (∀ v ∈ H, w G' v = w G v) ∧ (∑ v ∈ Hᶜ, w G' v) = T := by
    intro G' hG'
    refine ⟨fun v hv => ?_, (M Hᶜ).fixes G' (hG'.mono subset_union_right)⟩
    simpa only [sum_singleton] using (M {v}).fixes G'
      (consistent_biUnion.mp (hG'.mono subset_union_left) v hv)
  have hcomp : ∃ Qc : Finset (Finset V), Qc.card ≤ 3 + 96 * k ∧
      ∀ G', Consistent G G' (Qt ∪ Qc) → ∀ v ∈ Hᶜ, w G' v ≤ B := by
    by_cases hBp : 0 < B
    · obtain ⟨Q, hQ, hcert⟩ := exists_compiled_capacity_cap G w Hᶜ hBp M hM
        (fun G' v _ => hw G' v) hcap₀
      have hBT : T / (32 * k) ≤ B / 2 := by
        dsimp [B]
        rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
        exact le_max_right _ _
      have hb : 2 * T / B ≤ 32 * (k : ℝ) := by
        apply (div_le_iff₀ hBp).mpr
        have h := (div_le_iff₀ h32).mp hBT
        nlinarith only [h]
      have hQr : (Q.card : ℝ) ≤ (3 : ℝ) + 96 * k := by
        norm_num only [Nat.cast_ofNat] at hQ
        linarith only [hQ, hb]
      refine ⟨Q, by exact_mod_cast hQr, fun G' hc => hcert G' (hc.mono subset_union_right)⟩
    · have hBz : B = 0 := le_antisymm (le_of_not_gt hBp) hB0
      have hTz : T = 0 := by
        have hBT : T / (32 * k) ≤ 0 := by
          have hm := le_max_right a (T / (32 * k))
          dsimp [B] at hBz
          linarith
        exact le_antisymm (by have hh := (div_le_iff₀ h32).mp hBT; simpa using hh) hT
      refine ⟨∅, by simp, fun G' hc v hv => ?_⟩
      have htotal := (M Hᶜ).fixes G' (hc.mono subset_union_left)
      change (∑ i ∈ Hᶜ, w G' i) = T at htotal
      calc w G' v ≤ ∑ j ∈ Hᶜ, w G' j := single_le_sum (fun j _ => hw G' j) hv
        _ = B := by simpa only [hTz, hBz] using htotal
  obtain ⟨Qc, hQc, hcap⟩ := hcomp
  let Q := (Qh ∪ Qt) ∪ Qc
  have hQ : Q.card ≤ 200 * k := by
    calc Q.card ≤ (Qh ∪ Qt).card + Qc.card := card_union_le _ _
      _ ≤ Qh.card + Qt.card + Qc.card := Nat.add_le_add_right (card_union_le _ _) _
      _ ≤ 200 * k := by omega
  refine ⟨Q, H, hQ, fun G' hc => ?_⟩
  obtain ⟨hfix, htotal⟩ := hbase G' (hc.mono subset_union_left)
  refine ⟨hfix, htotal, fun S hs => ?_⟩
  have hc' : Consistent G G' (Qt ∪ Qc) :=
    hc.mono (union_subset (subset_union_right.trans subset_union_left) subset_union_right)
  let h : ℝ := ∑ v ∈ H \ S, w G v
  have hh : 0 ≤ h := sum_nonneg fun v _ => hw G v
  have hhead : 31 * (k : ℝ) * a ≤ h := by
    by_cases hap : 0 < a
    · obtain ⟨hsize, hweights⟩ := hah hap
      have hd : 31 * k ≤ (H \ S).card := by
        have hi : (H ∩ S).card ≤ S.card := card_le_card inter_subset_right
        rw [card_sdiff]
        have hi' : (S ∩ H).card ≤ S.card := card_le_card inter_subset_left
        omega
      have hdR : (31 : ℝ) * k ≤ ((H \ S).card : ℝ) := by exact_mod_cast hd
      calc 31 * (k : ℝ) * a ≤ ((H \ S).card : ℝ) * a :=
          mul_le_mul_of_nonneg_right hdR ha
        _ = ∑ _v ∈ H \ S, a := by simp
        _ ≤ h := sum_le_sum fun v hv => hweights v (mem_sdiff.mp hv).1
    · have haz : a = 0 := le_antisymm (le_of_not_gt hap) ha
      simpa only [haz, mul_zero] using hh
  have hA : (k : ℝ) * (2 * a) ≤ (h + T) / 9 := by nlinarith only [hhead, hh, hT]
  have hB' : (k : ℝ) * (2 * (T / (32 * k))) ≤ (h + T) / 9 := by
    have he : (k : ℝ) * (2 * (T / (32 * k))) = T / 16 := by
      field_simp [ne_of_gt hkR]
      <;> ring
    rw [he]
    linarith only [hh, hT]
  have hmul : (k : ℝ) * B ≤ (h + T) / 9 := by
    dsimp [B]
    rcases le_total a (T / (32 * k)) with hle | hle
    · rw [max_eq_right hle]; exact hB'
    · rw [max_eq_left hle]; exact hA
  have hs' : ((S ∩ Hᶜ).card : ℝ) ≤ k := by
    exact_mod_cast (card_le_card inter_subset_left).trans hs
  calc (∑ v ∈ S ∩ Hᶜ, w G' v) ≤ ∑ _v ∈ S ∩ Hᶜ, B :=
      sum_le_sum fun v hv => hcap G' hc' v (mem_inter.mp hv).2
    _ = ((S ∩ Hᶜ).card : ℝ) * B := by simp
    _ ≤ (k : ℝ) * B := mul_le_mul_of_nonneg_right hs' hB0
    _ ≤ (h + T) / 9 := hmul

end CutQueryComplexity.Cut48.WeightedCertificate

#print axioms CutQueryComplexity.Cut48.WeightedCertificate.exists_compiled_relative_row
