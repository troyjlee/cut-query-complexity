
import CutQueryComplexity.Cut48.SingleSourcePublicDegrees

set_option autoImplicit false

namespace CutQueryComplexity.Cut48.SingleSource.Serial
open Finset
open scoped Classical
noncomputable section

/-- Public degrees do not help an adaptive deterministic tree on the
one-bit, fixed-source threshold decision problem. -/
theorem fixed_source_public_degree_decision_all_sizes (n : ℕ) (hn : 16 ≤ n) :
    ∃ k p : ℕ, Fintype.card (Ambient k p) = n ∧
      ∀ (q : ℕ) (T : DTree (Finset (Ambient k p)) ℕ Bool q),
        (∀ G : DiGraph (Ambient k p), G.Simple → SameDegrees G (ambientGraph k p) →
          (T.eval G.out = true ↔ ambientPredicate k p G)) →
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
    exact (hT G hG hd).mp (he ▸ (hT G₀ hs (fun _ => ⟨rfl,rfl⟩)).mpr hp)
  refine (lower qs.toFinset hcert).trans ?_
  have hlog : 0 ≤ Real.log ((n^2+1 : ℕ) : ℝ) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n^2+1)))
      (Real.log_nonneg (by norm_num))
  gcongr

private def thresholdTable (k p : ℕ) (val : Ambient k p → Ambient k p → ℕ) : Prop :=
  ∀ t ∈ (Padding.lift (targets k k) : Finset (Ambient k p)),
    Sum.inl (Vertex.src : Vertex k k) ≠ t →
    Sum.elim threshold (fun _ => 0) t ≤ val (Sum.inl Vertex.src) t

private theorem thresholdTable_iff {k p : ℕ} (G : DiGraph (Ambient k p))
    (val : Ambient k p → Ambient k p → ℕ)
    (h : ∀ s t, s ≠ t → val s t = DirectedMincut.stMin G s t) :
    thresholdTable k p val ↔ ambientPredicate k p G := by
  constructor
  · intro htab t ht S hs ht'
    have hst := fun hh : (Sum.inl (Vertex.src : Vertex k k) : Ambient k p) = t => ht' (hh ▸ hs)
    have hval := htab t ht hst
    rw [h _ _ hst] at hval
    exact hval.trans (DirectedMincut.stMin_le G hs ht')
  · intro hp t ht hst
    rw [h _ _ hst]
    obtain ⟨S, hs, ht', hv⟩ := DirectedMincut.exists_stMin G hst
    exact hv ▸ hp t ht S hs ht'

/-- A certificate of exact all-pairs values must certify the public-source
threshold predicate. Thus the same lower bound holds even when the certificate
may be chosen with full knowledge of the graph and only same-degree competitors
are considered. -/
theorem all_pairs_public_degree_certificate_all_sizes (n : ℕ) (hn : 16 ≤ n) :
    ∃ k p : ℕ, Fintype.card (Ambient k p) = n ∧ (ambientGraph k p).Simple ∧
      ∀ Q : Finset (Finset (Ambient k p)),
        (∀ G : DiGraph (Ambient k p), G.Simple → SameDegrees G (ambientGraph k p) →
          Agrees (ambientGraph k p) G Q →
          ∀ s t, s ≠ t → DirectedMincut.stMin G s t =
            DirectedMincut.stMin (ambientGraph k p) s t) →
        (n : ℝ) * Real.sqrt n ≤
          512 * (Q.card : ℝ) * (Real.log ((n^2+1 : ℕ) : ℝ) / Real.log 2) := by
  obtain ⟨k,p,hcard,hs,hp,lower⟩ := fixed_source_public_degree_certificate_all_sizes n hn
  refine ⟨k,p,hcard,hs,fun Q hQ => lower Q ?_⟩
  intro G hG hd ha
  let vals := fun s t => DirectedMincut.stMin (ambientGraph k p) s t
  have hvals : thresholdTable k p vals :=
    (thresholdTable_iff (ambientGraph k p) vals (fun _ _ _ => rfl)).mpr hp
  exact (thresholdTable_iff G vals (fun s t hst => (hQ G hG hd ha s t hst).symm)).mp hvals

/-- Requiring only the exact values (and no minimizing shores) already forces
the all-pairs adaptive deterministic lower bound. -/
theorem all_pairs_public_degree_values_all_sizes (n : ℕ) (hn : 16 ≤ n) :
    ∃ k p : ℕ, Fintype.card (Ambient k p) = n ∧
      ∀ (q : ℕ) (T : DTree (Finset (Ambient k p)) ℕ (Ambient k p → Ambient k p → ℕ) q),
        (∀ G : DiGraph (Ambient k p), G.Simple → SameDegrees G (ambientGraph k p) →
          ∀ s t, s ≠ t → T.eval G.out s t = DirectedMincut.stMin G s t) →
        (n : ℝ) * Real.sqrt n ≤
          512 * (q : ℝ) * (Real.log ((n^2+1 : ℕ) : ℝ) / Real.log 2) := by
  obtain ⟨k, p, hn', lower⟩ := fixed_source_public_degree_decision_all_sizes n hn
  refine ⟨k, p, hn', fun q T hT => lower q (T.map fun v => decide (thresholdTable k p v)) ?_⟩
  intro G hG hd
  have he := thresholdTable_iff G (T.eval G.out) (hT G hG hd)
  simpa only [DTree.eval, DTree.run_map, decide_eq_true_eq] using he

/-- Exact values from a single public source already have the same adaptive
lower bound, without needing any minimizing shore or other source. -/
theorem single_source_public_degree_values_all_sizes (n : ℕ) (hn : 16 ≤ n) :
    ∃ k p : ℕ, Fintype.card (Ambient k p) = n ∧
      ∀ (q : ℕ) (T : DTree (Finset (Ambient k p)) ℕ (Ambient k p → ℕ) q),
        (∀ G : DiGraph (Ambient k p), G.Simple → SameDegrees G (ambientGraph k p) →
          ∀ t, Sum.inl (Vertex.src : Vertex k k) ≠ t →
            T.eval G.out t = DirectedMincut.stMin G (Sum.inl Vertex.src) t) →
        (n : ℝ) * Real.sqrt n ≤
          512 * (q : ℝ) * (Real.log ((n^2+1 : ℕ) : ℝ) / Real.log 2) := by
  obtain ⟨k, p, hn', lower⟩ := fixed_source_public_degree_decision_all_sizes n hn
  refine ⟨k, p, hn', fun q T hT =>
    lower q (T.map fun v => decide (thresholdTable k p (fun _ t => v t))) ?_⟩
  intro G hG hd
  have he : thresholdTable k p (fun _ t => T.eval G.out t) ↔ ambientPredicate k p G := by
    constructor
    · intro htab t ht S hs ht'
      have hst := fun hh : (Sum.inl (Vertex.src : Vertex k k) : Ambient k p) = t => ht' (hh ▸ hs)
      have hval := htab t ht hst
      simp only [hT G hG hd t hst] at hval
      exact hval.trans (DirectedMincut.stMin_le G hs ht')
    · intro hp t ht hst
      simp only [hT G hG hd t hst]
      obtain ⟨S, hs, ht', hv⟩ := DirectedMincut.exists_stMin G hst
      exact hv ▸ hp t ht S hs ht'
  simpa only [DTree.eval, DTree.run_map, decide_eq_true_eq] using he


end
end CutQueryComplexity.Cut48.SingleSource.Serial
