import CutQueryComplexity.AllPairsAudit.MinimalShore
import CutQueryComplexity.AllPairsAudit.Star

/-!
# Deterministic all-pairs structural endpoint

`PreservesFriendly` is the explicit input contract for an externally constructed
friendly-cut partition. It asserts only that small friendly cuts do not split
blocks. It does not assume preservation of terminal minima or the star theorem.
This file proves those consequences. No randomized construction, query bound,
low-degree preprocessing, Gomory-Hu reduction, or Appendix A result is assumed
or proved here.
-/

set_option autoImplicit false

namespace CutQueryComplexity.AllPairsAudit

open WeightedGraph
noncomputable section
open scoped Classical
variable {V B : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]

/-- The only external sparsifier property used by the structural endpoint. -/
def PreservesFriendly (G : WeightedGraph V) (p : V → B) : Prop :=
  ∀ S, Friendly G S → G.cut S ≤ 2 * Fintype.card V → Respects p S

/-- The contract of Lemma 26 of det-sparsifier.tex (`lem:star`) at a real threshold `w`: the
partition respects every friendly shore of value at most `w`. -/
def PreservesFriendlyUpTo (G : WeightedGraph V) (p : V → B) (w : ℝ) : Prop :=
  ∀ S, Friendly G S → G.cut S ≤ w → Respects p S

omit [Fintype B] [DecidableEq B] in
/-- `PreservesFriendly` is the threshold `w = 2|V|`. -/
theorem preservesFriendly_iff_upTo (G : WeightedGraph V) (p : V → B) :
    PreservesFriendly G p ↔ PreservesFriendlyUpTo G p (2 * Fintype.card V) := Iff.rfl

omit [Fintype B] [DecidableEq B] in
/-- A contract at a threshold gives the contract at every smaller threshold. -/
theorem PreservesFriendlyUpTo.mono {G : WeightedGraph V} {p : V → B} {w w' : ℝ}
    (h : PreservesFriendlyUpTo G p w) (hw : w' ≤ w) : PreservesFriendlyUpTo G p w' :=
  fun S hf hc => h S hf (hc.trans hw)

@[simp] theorem originalShore_compl (A : Finset (V ⊕ B)) :
    originalShore Aᶜ = (originalShore A)ᶜ := by ext; simp

/-- If `λ_G(s,t) ≤ w`, witnessed by a minimum shore `S₀` of value at most `w`, some minimum
shore between `s` and `t` admits an exact star lift. By Lemma 25 (`exists_friendly_minimum`),
either a friendly minimum shore or its friendly erasure has value at most `λ_G(s,t) ≤ w`, so the
partition respects it; `star_cut_lift` or `star_cut_lift_insert` then lifts it exactly. -/
theorem exists_exact_minimum_lift_upTo {G : WeightedGraph V} (hG : Unweighted G)
    (hdeg : ∀ v, 2 ≤ G.degree v) (p : V → B) {w : ℝ} (hp : PreservesFriendlyUpTo G p w)
    {s t : V} (hst : s ≠ t) {S₀ : Finset V} (hS₀ : IsSTMinCut G s t S₀) (hw : G.cut S₀ ≤ w) :
    ∃ S A, IsSTMinCut G s t S ∧ originalShore A = S ∧ (star G p).cut A = G.cut S := by
  obtain ⟨r, q, S, horient, hS, hshape⟩ := exists_friendly_minimum hG hdeg hst
  have hSw : G.cut S ≤ w := by
    rcases horient with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hS.2.2 S₀ hS₀.1 hS₀.2.1).trans hw
    · have h := hS.2.2 S₀ᶜ (by simpa using hS₀.2.1) (by simpa using hS₀.1)
      rw [G.cut_compl] at h
      exact h.trans hw
  have hexact : ∃ A, originalShore A = S ∧ (star G p).cut A = G.cut S := by
    rcases hshape with hf | ⟨hf, hle⟩
    · exact ⟨lift p S, originalShore_lift p S, star_cut_lift G p (hp S hf hSw)⟩
    · refine ⟨insert (Sum.inl r) (lift p (S.erase r)), ?_, ?_⟩
      · simp [hS.1]
      · simpa [Finset.insert_erase hS.1] using
          star_cut_lift_insert G p (hp _ hf (hle.trans hSw)) (Finset.notMem_erase r S)
  obtain ⟨A, hAS, hcut⟩ := hexact
  rcases horient with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨S, A, hS, hAS, hcut⟩
  · exact ⟨Sᶜ, Aᶜ, st_compl G hS, by simp [hAS], by simpa using hcut⟩

/-- Every original terminal pair has an optimal shore admitting an exact star lift. This is the
threshold `w = 2|V|` of `exists_exact_minimum_lift_upTo`: on a simple graph every minimum cut
costs at most `d(s) ≤ |V|`. -/
theorem exists_exact_minimum_lift {G : WeightedGraph V} (hG : Unweighted G)
    (hdeg : ∀ v, 2 ≤ G.degree v) (p : V → B) (hp : PreservesFriendly G p)
    {s t : V} (hst : s ≠ t) :
    ∃ S A, IsSTMinCut G s t S ∧ originalShore A = S ∧ (star G p).cut A = G.cut S := by
  obtain ⟨S₀, hS₀⟩ := exists_st_minimum G hst
  have hw : G.cut S₀ ≤ 2 * Fintype.card V := by
    have := st_cut_le_degree G hS₀
    have := unweighted_degree_le_card hG s
    have := Nat.cast_nonneg (α := ℝ) (Fintype.card V)
    linarith
  exact exists_exact_minimum_lift_upTo hG hdeg p ((preservesFriendly_iff_upTo G p).mp hp)
    hst hS₀ hw

/-- The star graph has a minimum cut with exactly the original optimum value. -/
theorem exists_star_minimum {G : WeightedGraph V} (hG : Unweighted G)
    (hdeg : ∀ v, 2 ≤ G.degree v) (p : V → B) (hp : PreservesFriendly G p)
    {s t : V} (hst : s ≠ t) :
    ∃ A, IsSTMinCut (star G p) (Sum.inl s) (Sum.inl t) A ∧
      IsSTMinCut G s t (originalShore A) ∧ (star G p).cut A = G.cut (originalShore A) := by
  obtain ⟨S, A, hS, hAS, hc⟩ := exists_exact_minimum_lift hG hdeg p hp hst
  have hsA : Sum.inl s ∈ A := (mem_originalShore A s).mp (hAS.symm ▸ hS.1)
  have htA : Sum.inl t ∉ A := by
    intro ht
    exact hS.2.1 (hAS ▸ (mem_originalShore A t).mpr ht)
  refine ⟨A, ⟨hsA, htA, ?_⟩, hAS.symm ▸ hS, by simpa [hAS] using hc⟩
  intro T hsT htT
  rw [hc]
  exact (hS.2.2 (originalShore T) (by simpa using hsT) (by simpa using htT)).trans
    (star_cut_dominates G p T)

/-- Any minimum found offline in the explicit star graph restricts to a genuine
minimum in the original graph, with equality of values. -/
theorem star_minimum_extract {G : WeightedGraph V} (hG : Unweighted G)
    (hdeg : ∀ v, 2 ≤ G.degree v) (p : V → B) (hp : PreservesFriendly G p)
    {s t : V} (hst : s ≠ t) {A : Finset (V ⊕ B)}
    (hA : IsSTMinCut (star G p) (Sum.inl s) (Sum.inl t) A) :
    IsSTMinCut G s t (originalShore A) ∧ (star G p).cut A = G.cut (originalShore A) := by
  obtain ⟨S, X, hS, hXS, hX⟩ := exists_exact_minimum_lift hG hdeg p hp hst
  have hsA : s ∈ originalShore A := by simpa using hA.1
  have htA : t ∉ originalShore A := by simpa using hA.2.1
  have hsX : Sum.inl s ∈ X := by
    apply (mem_originalShore X s).mp
    simpa [hXS] using hS.1
  have htX : Sum.inl t ∉ X := by
    intro h
    have := (mem_originalShore X t).mpr h
    exact hS.2.1 (hXS ▸ this)
  have hAX := hA.2.2 X hsX htX
  rw [hX] at hAX
  have hdom := star_cut_dominates G p A
  have hmin := hS.2.2 (originalShore A) hsA htA
  refine ⟨⟨hsA, htA, ?_⟩, by linarith⟩
  intro T hsT htT
  exact hdom.trans (hAX.trans (hS.2.2 T hsT htT))

/-- Terminal-cut values coincide: for any two minimum shores, one in each graph,
their cut values are equal. This is simultaneous for every pair of originals. -/
theorem all_pairs_minimum_values {G : WeightedGraph V} (hG : Unweighted G)
    (hdeg : ∀ v, 2 ≤ G.degree v) (p : V → B) (hp : PreservesFriendly G p)
    {s t : V} (hst : s ≠ t) {S : Finset V} {A : Finset (V ⊕ B)}
    (hS : IsSTMinCut G s t S)
    (hA : IsSTMinCut (star G p) (Sum.inl s) (Sum.inl t) A) :
    (star G p).cut A = G.cut S := by
  obtain ⟨hr, he⟩ := star_minimum_extract hG hdeg p hp hst hA
  rw [he]
  exact le_antisymm (hr.2.2 S hS.1 hS.2.1) (hS.2.2 _ hr.1 hr.2.1)

/-- Lemma 26(ii) of det-sparsifier.tex (`lem:star`) at a real threshold `w`: if
`λ_G(s,t) ≤ w`, witnessed by a minimum shore `S₀` with `c_G(S₀) ≤ w`, then **every** minimum
`s`–`t` shore `A` of the star graph restricts to a minimum `s`–`t` shore of `G`, its value is the
value of its restriction, and it equals `λ_G(s,t) = c_G(S₀)`. -/
theorem star_minimum_extract_upTo {G : WeightedGraph V} (hG : Unweighted G)
    (hdeg : ∀ v, 2 ≤ G.degree v) (p : V → B) {w : ℝ} (hp : PreservesFriendlyUpTo G p w)
    {s t : V} (hst : s ≠ t) {S₀ : Finset V} (hS₀ : IsSTMinCut G s t S₀) (hw : G.cut S₀ ≤ w)
    {A : Finset (V ⊕ B)} (hA : IsSTMinCut (star G p) (Sum.inl s) (Sum.inl t) A) :
    IsSTMinCut G s t (originalShore A) ∧ (star G p).cut A = G.cut (originalShore A) ∧
      (star G p).cut A = G.cut S₀ := by
  obtain ⟨S, X, hS, hXS, hX⟩ := exists_exact_minimum_lift_upTo hG hdeg p hp hst hS₀ hw
  have hsA : s ∈ originalShore A := by simpa using hA.1
  have htA : t ∉ originalShore A := by simpa using hA.2.1
  have hsX : Sum.inl s ∈ X := by
    apply (mem_originalShore X s).mp
    simpa [hXS] using hS.1
  have htX : Sum.inl t ∉ X := by
    intro h
    have := (mem_originalShore X t).mpr h
    exact hS.2.1 (hXS ▸ this)
  have hAX := hA.2.2 X hsX htX
  rw [hX] at hAX
  have hdom := star_cut_dominates G p A
  have hmin := hS.2.2 (originalShore A) hsA htA
  have hSS₀ : G.cut S = G.cut S₀ :=
    le_antisymm (hS.2.2 S₀ hS₀.1 hS₀.2.1) (hS₀.2.2 S hS.1 hS.2.1)
  refine ⟨⟨hsA, htA, ?_⟩, by linarith, by linarith⟩
  intro T hsT htT
  exact hdom.trans (hAX.trans (hS.2.2 T hsT htT))

/-- Lemma 26(iii) of det-sparsifier.tex (`lem:star`): if `λ_G(s,t) > w`, witnessed by a minimum
shore `S₀` with `w < c_G(S₀)`, then every `s`–`t` shore of the star graph has value above `w`.
Only domination (part (i), `star_cut_dominates`) is used, for every partition `p`. -/
theorem star_cut_gt_of_lt (G : WeightedGraph V) (p : V → B) {w : ℝ} {s t : V}
    {S₀ : Finset V} (hS₀ : IsSTMinCut G s t S₀) (hw : w < G.cut S₀)
    {A : Finset (V ⊕ B)} (hsA : Sum.inl s ∈ A) (htA : Sum.inl t ∉ A) :
    w < (star G p).cut A := by
  have hmin := hS₀.2.2 (originalShore A) (by simpa using hsA) (by simpa using htA)
  exact hw.trans_le (hmin.trans (star_cut_dominates G p A))

/-- Lemma 26 of det-sparsifier.tex (`lem:star`), all three parts, for a simple graph `G` with
minimum degree at least two, a partition `p` respecting every friendly shore of value at most the
real threshold `w`, and distinct original vertices `s, t`:
(i) every shore `A` of the star graph satisfies `c_G(A ∩ V) ≤ c_{G⋆}(A)`;
(ii) if `λ_G(s,t) ≤ w`, every minimum `s`–`t` shore of the star graph restricts to a minimum
`s`–`t` shore of `G`, and the two minimum values are equal;
(iii) if `λ_G(s,t) > w`, every `s`–`t` shore of the star graph has value above `w`.
The value `λ_G(s,t)` is given by any minimum shore `S₀` (`IsSTMinCut G s t S₀`). -/
theorem star_graph_lemma {G : WeightedGraph V} (hG : Unweighted G)
    (hdeg : ∀ v, 2 ≤ G.degree v) (p : V → B) {w : ℝ} (hp : PreservesFriendlyUpTo G p w)
    {s t : V} (hst : s ≠ t) :
    (∀ A : Finset (V ⊕ B), G.cut (originalShore A) ≤ (star G p).cut A) ∧
    (∀ S₀, IsSTMinCut G s t S₀ → G.cut S₀ ≤ w →
      ∀ A, IsSTMinCut (star G p) (Sum.inl s) (Sum.inl t) A →
        IsSTMinCut G s t (originalShore A) ∧ (star G p).cut A = G.cut S₀) ∧
    (∀ S₀, IsSTMinCut G s t S₀ → w < G.cut S₀ →
      ∀ A : Finset (V ⊕ B), Sum.inl s ∈ A → Sum.inl t ∉ A → w < (star G p).cut A) := by
  refine ⟨star_cut_dominates G p, ?_, ?_⟩
  · intro S₀ hS₀ hw A hA
    obtain ⟨h1, -, h3⟩ := star_minimum_extract_upTo hG hdeg p hp hst hS₀ hw hA
    exact ⟨h1, h3⟩
  · intro S₀ hS₀ hw A hsA htA
    exact star_cut_gt_of_lt G p hS₀ hw hsA htA

/-- The threshold `w = |V|` covers every pair, since `λ_G(s,t) ≤ d(s) ≤ |V|` on a simple graph.
This is how the paper uses Lemma 26 on the padded graph (`w = N`, the number of its vertices);
the all-pairs endpoints use the larger threshold `2|V|` (`star_minimum_extract`). -/
theorem star_minimum_extract_card {G : WeightedGraph V} (hG : Unweighted G)
    (hdeg : ∀ v, 2 ≤ G.degree v) (p : V → B)
    (hp : PreservesFriendlyUpTo G p (Fintype.card V)) {s t : V} (hst : s ≠ t)
    {A : Finset (V ⊕ B)} (hA : IsSTMinCut (star G p) (Sum.inl s) (Sum.inl t) A) :
    IsSTMinCut G s t (originalShore A) ∧ (star G p).cut A = G.cut (originalShore A) := by
  obtain ⟨S₀, hS₀⟩ := exists_st_minimum G hst
  have hw : G.cut S₀ ≤ Fintype.card V :=
    (st_cut_le_degree G hS₀).trans (unweighted_degree_le_card hG s)
  obtain ⟨h1, h2, -⟩ := star_minimum_extract_upTo hG hdeg p hp hst hS₀ hw hA
  exact ⟨h1, h2⟩

omit [Fintype B] [DecidableEq B] [Fintype V] [DecidableEq V] in
theorem simpleGraph_unweighted (F : _root_.SimpleGraph V) :
    Unweighted (SimpleGraph.toWeighted F) := by
  intro u v
  rw [SimpleGraph.toWeighted_w]
  by_cases h : F.Adj u v <;> simp [h]

omit [Fintype B] [DecidableEq B] [DecidableEq V] in
theorem simpleGraph_degree (F : _root_.SimpleGraph V) (v : V) :
    (SimpleGraph.toWeighted F).degree v = (F.degree v : ℝ) := by
  simp only [WeightedGraph.degree, SimpleGraph.toWeighted_w]
  rw [← F.card_neighborFinset_eq_degree]
  have he : F.neighborFinset v = Finset.univ.filter (F.Adj v) := by ext; simp
  rw [he, Finset.card_filter]
  push_cast
  rfl

/-- The endpoint specialized to an actual finite simple graph with natural degrees. -/
theorem star_minimum_extract_simple (F : _root_.SimpleGraph V)
    (hdeg : ∀ v, 2 ≤ F.degree v) (p : V → B)
    (hp : PreservesFriendly (SimpleGraph.toWeighted F) p)
    {s t : V} (hst : s ≠ t) {A : Finset (V ⊕ B)}
    (hA : IsSTMinCut (star (SimpleGraph.toWeighted F) p) (Sum.inl s) (Sum.inl t) A) :
    IsSTMinCut (SimpleGraph.toWeighted F) s t (originalShore A) ∧
      (star (SimpleGraph.toWeighted F) p).cut A =
        (SimpleGraph.toWeighted F).cut (originalShore A) := by
  apply star_minimum_extract (simpleGraph_unweighted F) _ p hp hst hA
  intro v
  rw [simpleGraph_degree]
  exact_mod_cast hdeg v

end
end CutQueryComplexity.AllPairsAudit
