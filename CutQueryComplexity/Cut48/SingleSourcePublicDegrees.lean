import CutQueryComplexity.Cut48.SingleSourceFull
import CutQueryComplexity.DirectedMincut.Extraction

set_option autoImplicit false

namespace CutQueryComplexity.Cut48.SingleSource
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem out_single (G : DiGraph V) (v : V) :
    G.out {v} = G.outdeg v := by
  unfold DiGraph.out DiGraph.arcs DiGraph.outdeg
  rw [sum_singleton]
  rw [← sum_compl_add_sum {v}]
  simp [G.diag]

private theorem out_compl_single (G : DiGraph V) (v : V) :
    G.out ({v} : Finset V)ᶜ = G.indeg v := by
  unfold DiGraph.out DiGraph.arcs DiGraph.indeg
  simp only [compl_compl, sum_singleton]
  rw [← sum_compl_add_sum {v}]
  simp [G.diag]

/-- Both labeled degree sequences agree. -/
def SameDegrees (G H : DiGraph V) : Prop :=
  ∀ v, G.outdeg v = H.outdeg v ∧ G.indeg v = H.indeg v

namespace Serial

private theorem coeff_single_or_compl {g k : ℕ} (i : Tile g k) (v : Vertex g k)
    (S : Finset (Vertex g k)) (hS : S = {v} ∨ S = ({v} : Finset (Vertex g k))ᶜ) :
    coefficient L R S i = 0 := by
  by_cases hl : ∃ a, L i a = v
  · obtain ⟨a, ha⟩ := hl
    have hR (b : Bool) : R i b ≠ v := fun hb => L_ne_R i a b (ha.trans hb.symm)
    rcases hS with rfl | rfl
    · have h : (fun b => decide (R i b ∈ ({v} : Finset (Vertex g k)))) = fun _ => false := by
        funext b; simp [hR b]
      rw [coefficient, h]; simp
    · have h : (fun b => decide (R i b ∈ ({v} : Finset (Vertex g k))ᶜ)) = fun _ => true := by
        funext b; simp [hR b]
      rw [coefficient, h]; simp
  · have hL (a : Bool) : L i a ≠ v := fun ha => hl ⟨a, ha⟩
    rcases hS with rfl | rfl
    · have h : (fun a => decide (L i a ∈ ({v} : Finset (Vertex g k)))) = fun _ => false := by
        funext a; simp [hL a]
      rw [coefficient, h]; simp
    · have h : (fun a => decide (L i a ∈ ({v} : Finset (Vertex g k))ᶜ)) = fun _ => true := by
        funext a; simp [hL a]
      rw [coefficient, h]; simp

theorem graph_degrees_public {g k : ℕ} (z : Tile g k → ℤ) (hz : Legal z) :
    SameDegrees (graph g k z) (graph g k 0) := by
  intro v
  have hm (S : Finset (Vertex g k)) (hS : S = {v} ∨ S = ({v} : Finset (Vertex g k))ᶜ) :
      (graph g k z).out S = (graph g k 0).out S := by
    have h := graph_affine z hz S
    simp only [fun i => coeff_single_or_compl i v S hS, zero_mul, sum_const_zero, add_zero] at h
    exact_mod_cast h
  exact ⟨by simpa only [out_single] using hm _ (Or.inl rfl),
    by simpa only [out_compl_single] using hm _ (Or.inr rfl)⟩

theorem padded_degrees_public (k p : ℕ) (z : Tile k k → ℤ) (hz : Legal z) :
    SameDegrees (Padding.pad (P := Fin p) (graph k k z)) (ambientGraph k p) := by
  intro v
  have h := graph_degrees_public z hz
  cases v with
  | inl v =>
    constructor
    · simpa [ambientGraph, DiGraph.outdeg, Padding.pad, Fintype.sum_sum_type] using (h v).1
    · simpa [ambientGraph, DiGraph.indeg, Padding.pad, Fintype.sum_sum_type] using (h v).2
  | inr v => simp [ambientGraph, DiGraph.outdeg, DiGraph.indeg, Padding.pad]

private theorem graph_off_center {k : ℕ} {z : Tile k k → ℤ}
    (hz : Legal z) (hne : z ≠ 0) :
    ¬ Meets Vertex.src (targets k k) threshold (graph k k z) := by
  apply fails_meets_of_isolating (graph k k) Vertex.src (targets k k) threshold _ hz hne
  intro i sign hs
  rcases hs with rfl | rfl
  · refine ⟨R i false, witness i false false, target_mem i false, src_mem_witness _ _ _,
      target_not_mem_witness _ _ _, fun z hz => ?_⟩
    rw [witness_capacity z hz, witness_tight]
    simp
  · refine ⟨R i true, witness i false true, target_mem i true, src_mem_witness _ _ _,
      target_not_mem_witness _ _ _, fun z hz => ?_⟩
    rw [witness_capacity z hz, witness_tight]
    simp

/-- Certificates against only simple graphs of the same labeled degree sequences
still satisfy the fixed-source lower bound. -/
theorem fixed_source_public_degree_certificate_all_sizes (n : ℕ) (hn : 16 ≤ n) :
    ∃ k p : ℕ, Fintype.card (Ambient k p) = n ∧ (ambientGraph k p).Simple ∧
      ambientPredicate k p (ambientGraph k p) ∧
      ∀ Q : Finset (Finset (Ambient k p)),
        (∀ G : DiGraph (Ambient k p), G.Simple → SameDegrees G (ambientGraph k p) →
          Agrees (ambientGraph k p) G Q → ambientPredicate k p G) →
        (n : ℝ) * Real.sqrt n ≤
          512 * (Q.card : ℝ) * (Real.log ((n^2+1 : ℕ) : ℝ) / Real.log 2) := by
  obtain ⟨k, hk, hfit, hsize⟩ := exists_balanced_size n hn
  let p := n - Fintype.card (Vertex k k)
  have hc : Fintype.card (Ambient k p) = n := by
    change Fintype.card (Vertex k k ⊕ Fin p) = n
    rw [Fintype.card_sum, Fintype.card_fin]
    dsimp [p]; omega
  have hcenter : ambientPredicate k p (ambientGraph k p) :=
    (Padding.meets_pad (graph k k 0) Vertex.src (targets k k) threshold).mpr center_meets
  refine ⟨k, p, hc, Padding.simple _ (graph_simple 0), hcenter, fun Q hQ => ?_⟩
  apply ambient_lower_of_count n k Q.card hsize
  let F := fun z : Tile k k → ℤ => Padding.pad (P := Fin p) (graph k k z)
  have hl := certificate_count F (fun z _ => Padding.simple _ (graph_simple z))
    (fun S => coefficient L R (Padding.restrict S))
    (fun z hz S => by simpa only [F, Padding.out_pad] using graph_affine z hz (Padding.restrict S))
    (fun G => SameDegrees G (ambientGraph k p) → ambientPredicate k p G) (fun _ => hcenter)
    (fun z hz hne h => graph_off_center hz hne
      ((Padding.meets_pad (graph k k z) Vertex.src (targets k k) threshold).mp
        (h (padded_degrees_public k p z hz))))
    Q (fun G hG ha => ⟨fun _ _ => hcenter, fun _ d => hQ G hG d ha⟩)
  simpa only [card_tile, hc] using hl

/-- Exact simultaneous directed terminal cuts, using the existing native finite
cut value and optimal shore contract, still require the lower bound when all
labeled degrees are given. Equal terminals carry no requirement. -/
theorem all_pairs_public_degree_decision_all_sizes (n : ℕ) (hn : 16 ≤ n) :
    ∃ k p : ℕ, Fintype.card (Ambient k p) = n ∧
      ∀ (q : ℕ) (T : DTree (Finset (Ambient k p)) ℕ
        (Ambient k p → Ambient k p → Finset (Ambient k p) × ℕ) q),
        (∀ G : DiGraph (Ambient k p), G.Simple → SameDegrees G (ambientGraph k p) →
          ∀ s t, s ≠ t → DirectedMincut.STGood s t G (T.eval G.out s t)) →
        (n : ℝ) * Real.sqrt n ≤
          512 * (q : ℝ) * (Real.log ((n^2+1 : ℕ) : ℝ) / Real.log 2) := by
  obtain ⟨k, p, hn', hs, hp, lower⟩ := fixed_source_public_degree_certificate_all_sizes n hn
  refine ⟨k, p, hn', fun q T hT => ?_⟩
  let G₀ := ambientGraph k p
  let qs := (DTree.transcript G₀.out T).map Prod.fst
  have hq : qs.toFinset.card ≤ q :=
    (List.toFinset_card_le qs).trans (by simpa [qs, DTree.transcript_length] using T.cost_le G₀.out)
  have hcert : ∀ G : DiGraph (Ambient k p), G.Simple → SameDegrees G G₀ →
      Agrees G₀ G qs.toFinset → ambientPredicate k p G := by
    intro G hG hd ha
    have he : T.eval G₀.out = T.eval G.out := by
      apply congrArg Prod.fst
      apply DTree.run_eq_of_agree
      intro S a h
      exact (ha S (List.mem_toFinset.mpr (List.mem_map.mpr ⟨(S,a),h,rfl⟩))).symm
    intro t ht S hs' ht'
    have hst : (Sum.inl Vertex.src : Ambient k p) ≠ t := fun h => ht' (h ▸ hs')
    have h0 := hT G₀ hs (fun _ => ⟨rfl,rfl⟩) _ _ hst
    have h1 := hT G hG hd _ _ hst
    rw [← he] at h1
    have hmeet := hp t ht _ h0.1 h0.2.1
    rw [← h0.2.2.2, h1.2.2.2, h1.2.2.1] at hmeet
    exact hmeet.trans (DirectedMincut.stMin_le G hs' ht')
  refine (lower qs.toFinset hcert).trans ?_
  have hlog : 0 ≤ Real.log ((n^2+1 : ℕ) : ℝ) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n^2+1)))
      (Real.log_nonneg (by norm_num))
  gcongr

#print axioms padded_degrees_public
#print axioms fixed_source_public_degree_certificate_all_sizes
#print axioms all_pairs_public_degree_decision_all_sizes

end Serial
end CutQueryComplexity.Cut48.SingleSource
