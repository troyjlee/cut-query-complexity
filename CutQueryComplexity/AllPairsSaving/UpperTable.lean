import CutQueryComplexity.AllPairsSaving.StarStage
import CutQueryComplexity.AllPairs.Padding

/-! # The upper table and the fixed-cut property ([RAP] Theorem 7 as used in [LS])

Milestone M5 of `docs/RANDOMIZED_GOMORY_HU_PLAN.md`, step 3. Write `G_pad` for the
triangle-padded graph (`AllPairs.paddedGraph`, minimum degree two) and `q` for a block map of
`G_pad` that respects every friendly shore of value at most `w` (`PreservesFriendlyUpTo`).

`upperTable K` reads, for every pair `x, y` of original vertices, a minimum shore `A` of the
explicit graph `K` between the copies of `x` and `y` (`AllPairs.offlineST`), and records the shore
`A ∩ V` with the value `c_K(A)`. For `K = star G_pad q`:

* `upperTable_ok`: the shore separates `x` from `y` and costs at most the value
  (`star_cut_dominates`, `padded_cut_dominates`);
* `upperTable_exact_of_le`: the entry is exact when some minimum `x`–`y` shore of `G` costs at most
  `w` (`exists_exact_minimum_lift_upTo`); in particular when `x` or `y` has degree at most `w`;
* `fixed_cut` (**the fixed-cut property**): each particular minimum shore `S` that leaves `x` with
  at most `k` neighbours in `S`, or `y` with at most `k` neighbours outside `S`, lifts at equal
  cost, when `6 (k + 2) ≤ w`: some star shore `A` has original part `triangleLift S` and cost
  `c_G(S)`. The shore is not shrunk. First orient it toward the qualifying terminal: if only `y`
  qualifies, pass to `Sᶜ` with the terminals exchanged and complement the lift back at the end
  (`FixedAt.of_compl`), so the source `x` has at most `k` input neighbours on its own side, hence
  at most `k + 2` on `triangleLift S`. On `triangleLift S` every original nonterminal crosses with
  at most half its input degree and gains two own-side triangle neighbours, and every triangle
  vertex crosses with nothing (`padded_margin`). If the source is unfriendly, move it across the
  cut: the lift without it is friendly (`padded_erase_friendly`) and costs the cut minus the
  source's crossing degree plus its own side, at most `2 (k + 2) ≤ w`; `star_cut_lift_insert`
  restores the source (`fixedAt_of_unfriendly`). If the source is friendly, its padded degree is
  at most `6 (k + 2) ≤ w`, and so is the cut. If the sink is then unfriendly, move the sink across
  the cut instead (on the complement, with the terminals exchanged): this lowers the cost below
  the cut, so below `w`, and the same restoration applies. If both terminals are friendly, the lift
  is friendly of cost at most `w` and is respected (`fixedAt_of_own`);
* `upperTable_exact_of_own`: hence the table entry is exact.

[LS] cites the fixed-cut property from [RAP] Theorem 7, pads each vertex with a private
four-clique and lets the padding vertices move in the offline minimization. The formalization
pads with triangles (`AllPairs.Padding`); a terminal gains two triangle neighbours on its own side,
whence `6 (k + 2) ≤ w = 6 (k + 3)`. For a general graph of minimum degree two the fixed-cut
property can fail for the supplied shore; the triangle structure supplies the margin.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CutQueryComplexity.AllPairsSaving

open WeightedGraph Finset AllPairsAudit AllPairs GHReduction
open scoped Classical
noncomputable section

section Lift

variable {W : Type} [Fintype W] [DecidableEq W]

/-- Some minimum shore of the pair lifts to the star at equal cost. -/
def LiftExact (G : WeightedGraph W) (q : W → W) (s t : W) : Prop :=
  ∃ S A, IsSTMinCut G s t S ∧ originalShore A = S ∧ (star G q).cut A = G.cut S

theorem LiftExact.symm {G : WeightedGraph W} {q : W → W} {s t : W} (h : LiftExact G q s t) :
    LiftExact G q t s := by
  obtain ⟨S, A, hS, hAS, hc⟩ := h
  exact ⟨Sᶜ, Aᶜ, st_compl G hS, by simp [hAS], by simpa using hc⟩

end Lift

section Padded

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A terminal of a lifted shore gains its two triangle neighbours on its own side. -/
theorem padded_incident_lift (G : WeightedGraph V) {x : V} {S : Finset V} (hx : x ∈ S) :
    incident (paddedGraph G) (Sum.inl x) (triangleLift S) = incident G x S + 2 := by
  simp only [incident, triangleLift, sum_disjSum, paddedGraph, embeddedGraph, triangleGraph, sum_add_distrib]
  simp [hx]
  ring

/-- Minimum shores lift to the padded graph. -/
theorem padded_minCut_lift {G : WeightedGraph V} {x y : V} {S₀ : Finset V}
    (hS₀ : IsSTMinCut G x y S₀) :
    IsSTMinCut (paddedGraph G) (Sum.inl x) (Sum.inl y) (triangleLift S₀) := by
  refine ⟨by simp [triangleLift, hS₀.1], by simp [triangleLift, hS₀.2.1], fun T hxT hyT => ?_⟩
  rw [padded_cut_lift]
  exact (hS₀.2.2 _ (by simpa using hxT) (by simpa using hyT)).trans (padded_cut_dominates G T)

theorem triangleLift_compl (S : Finset V) : triangleLift Sᶜ = (triangleLift S)ᶜ := by
  ext v
  rcases v with a | a | a <;> simp [triangleLift]

/-- The supplied shore `S` of `G` lifts through the triangle padding to the star at equal cost. -/
def FixedAt (G : WeightedGraph V) (q : Padded V → Padded V) (S : Finset V) : Prop :=
  ∃ A : Finset (Padded V ⊕ Padded V), originalShore A = triangleLift S ∧
    (star (paddedGraph G) q).cut A = G.cut S

theorem FixedAt.of_compl {G : WeightedGraph V} {q : Padded V → Padded V} {S : Finset V}
    (h : FixedAt G q Sᶜ) : FixedAt G q S := by
  obtain ⟨A, ha, hc⟩ := h
  exact ⟨Aᶜ, by simp [ha, triangleLift_compl], by simpa using hc⟩

/-- On the lift of a minimum shore, every vertex other than the source keeps a margin of two:
an original nonterminal crosses with at most half its input degree and gains two own-side triangle
neighbours; a triangle vertex crosses with nothing. The shore is not shrunk. -/
theorem padded_margin {G : WeightedGraph V} {x y : V} {S : Finset V} (hS : IsSTMinCut G x y S)
    {u : Padded V} (hu : u ∈ triangleLift S) (hux : u ≠ Sum.inl x) :
    2 * crossing (paddedGraph G) (triangleLift S) u + 2 ≤ (paddedGraph G).degree u := by
  rcases u with a | a
  · have ha : a ∈ S := by simpa [triangleLift] using hu
    have hax : a ≠ x := by simpa using hux
    have hay : a ≠ y := fun e => hS.2.1 (e ▸ ha)
    have half := nonterminal_half G hS hax hay
    have hd : (paddedGraph G).degree (Sum.inl a) = G.degree a + 2 := by
      simp [degree, Fintype.sum_sum_type, paddedGraph, embeddedGraph, triangleGraph]
      ring
    have hi := padded_incident_lift G ha
    simp only [crossing, ha, hu, ite_true] at half ⊢
    linarith [incident_add_compl G a S,
      incident_add_compl (paddedGraph G) (Sum.inl a) (triangleLift S)]
  · have hc := crossing_le_cut triangleGraph (triangleLift S) (Sum.inr a)
    rw [triangle_cut_lift] at hc
    have he : crossing (paddedGraph G) (triangleLift S) (Sum.inr a) =
        crossing triangleGraph (triangleLift S) (Sum.inr a) := by
      simp [crossing, incident, paddedGraph, embeddedGraph]
    rw [he]
    linarith [padded_min_degree G (Sum.inr a)]

/-- If the source is unfriendly on the lift of a minimum shore, the lift without the source is
friendly. -/
theorem padded_erase_friendly {G : WeightedGraph V} (hG : Unweighted G) {x y : V}
    {S : Finset V} (hS : IsSTMinCut G x y S)
    (hb : 5 * (paddedGraph G).degree (Sum.inl x) <
      6 * crossing (paddedGraph G) (triangleLift S) (Sum.inl x)) :
    Friendly (paddedGraph G) ((triangleLift S).erase (Sum.inl x)) := by
  have hm := padded_minCut_lift hS
  have hu := padded_unweighted hG
  intro v
  have hd := padded_min_degree G v
  by_cases hvx : v = Sum.inl x
  · subst v
    rw [crossing_erase_self _ hm.1]
    linarith
  by_cases hv : v ∈ triangleLift S
  · rw [crossing_erase_inside _ hm.1 hv hvx]
    linarith [padded_margin hS hv hvx, unweighted_edge_le_one hu v (Sum.inl x)]
  · have hmono := crossing_erase_outside (paddedGraph G) (s := Sum.inl x) hv
    by_cases hvy : v = Sum.inl y
    · subst v
      linarith [other_terminal_friendly hu hm (padded_min_degree G _) hb]
    · linarith [nonterminal_half _ hm hvx hvy]

/-- An unfriendly source on the lift of a minimum shore: the shore is restored by inserting the
source into the lift of the erased shore. -/
theorem fixedAt_of_unfriendly {G : WeightedGraph V} (hG : Unweighted G)
    {q : Padded V → Padded V} {w : ℝ} (hp : PreservesFriendlyUpTo (paddedGraph G) q w)
    {x y : V} {S : Finset V} (hS : IsSTMinCut G x y S)
    (hb : 5 * (paddedGraph G).degree (Sum.inl x) <
      6 * crossing (paddedGraph G) (triangleLift S) (Sum.inl x))
    (hc : G.cut S ≤ w ∨ 6 * (incident G x S + 2) ≤ w) : FixedAt G q S := by
  have hm := padded_minCut_lift hS
  have hw : (paddedGraph G).cut ((triangleLift S).erase (Sum.inl x)) ≤ w := by
    rcases hc with hc | hc
    · exact (cut_erase_lt_of_unfriendly _ hm.1 hb).le.trans (by rwa [padded_cut_lift])
    · rw [cut_erase _ hm.1]
      have hi := incident_add_compl (paddedGraph G) (Sum.inl x) (triangleLift S)
      rw [padded_incident_lift G hS.1] at hi
      simp only [crossing, hm.1, ite_true]
      linarith [st_cut_le_degree _ hm, incident_nonneg G x S]
  have hres := hp _ (padded_erase_friendly hG hS hb) hw
  refine ⟨insert (Sum.inl (Sum.inl x)) (lift q ((triangleLift S).erase (Sum.inl x))), ?_, ?_⟩
  · simp [hm.1]
  · rw [star_cut_lift_insert _ _ hres (notMem_erase _ _), insert_erase hm.1, padded_cut_lift]

/-- The source has at most `k` input neighbours on its own side of the supplied shore. -/
theorem fixedAt_of_own {G : WeightedGraph V} (hG : Unweighted G) {q : Padded V → Padded V}
    {w k : ℝ} (hp : PreservesFriendlyUpTo (paddedGraph G) q w) (hk : 6 * (k + 2) ≤ w)
    {x y : V} {S : Finset V} (hS : IsSTMinCut G x y S) (hown : incident G x S ≤ k) :
    FixedAt G q S := by
  have hm := padded_minCut_lift hS
  by_cases hx : 5 * (paddedGraph G).degree (Sum.inl x) <
      6 * crossing (paddedGraph G) (triangleLift S) (Sum.inl x)
  · exact fixedAt_of_unfriendly hG hp hS hx (Or.inr (by linarith))
  have hw : (paddedGraph G).cut (triangleLift S) ≤ w := by
    have hi := incident_add_compl (paddedGraph G) (Sum.inl x) (triangleLift S)
    rw [padded_incident_lift G hS.1] at hi
    simp only [crossing, hm.1, ite_true] at hx
    linarith [st_cut_le_degree _ hm]
  by_cases hy : 5 * (paddedGraph G).degree (Sum.inl y) <
      6 * crossing (paddedGraph G) (triangleLift S) (Sum.inl y)
  · apply FixedAt.of_compl
    apply fixedAt_of_unfriendly hG hp (st_compl _ hS) (by simpa [triangleLift_compl] using hy)
    exact Or.inl (by simpa [padded_cut_lift] using hw)
  have hf : Friendly (paddedGraph G) (triangleLift S) := by
    intro v
    by_cases h1 : v = Sum.inl x
    · subst v; exact le_of_not_gt hx
    by_cases h2 : v = Sum.inl y
    · subst v; exact le_of_not_gt hy
    linarith [nonterminal_half _ hm h1 h2, padded_min_degree G v]
  exact ⟨lift q (triangleLift S), originalShore_lift _ _,
    (star_cut_lift _ _ (hp _ hf hw)).trans (padded_cut_lift _ _)⟩

/-- **The fixed-cut property** ([LS], from [RAP] Theorem 7): each particular minimum `x`–`y`
shore `S` of `G` on which `x` has at most `k` neighbours inside, or `y` at most `k` outside, lifts
at equal cost: some shore `A` of the star of the padded graph has original part the triangle lift
of `S` (so its trace on `V` is `S`) and cost `c_G(S)`, when `6 (k + 2) ≤ w`. The supplied shore is
not changed. -/
theorem fixed_cut {G : WeightedGraph V} (hG : Unweighted G) {q : Padded V → Padded V} {w k : ℝ}
    (hp : PreservesFriendlyUpTo (paddedGraph G) q w) (hk : 6 * (k + 2) ≤ w) {x y : V}
    {S : Finset V} (hS : IsSTMinCut G x y S) (hown : incident G x S ≤ k ∨ incident G y Sᶜ ≤ k) :
    ∃ A : Finset (Padded V ⊕ Padded V), originalShore A = triangleLift S ∧
      originalShore (originalShore A) = S ∧ (star (paddedGraph G) q).cut A = G.cut S := by
  have h : FixedAt G q S := hown.elim (fixedAt_of_own hG hp hk hS)
    (fun h => FixedAt.of_compl (fixedAt_of_own hG hp hk (st_compl _ hS) h))
  obtain ⟨A, ha, hc⟩ := h
  exact ⟨A, ha, by simp [ha], hc⟩

/-- **The upper table** of an explicit graph on the doubled padded vertices: for each pair, a
minimum shore between the copies of the two vertices, restricted to `V`, with its `K`-value. -/
def upperTable (K : WeightedGraph (Padded V ⊕ Padded V)) : Answers V := fun x y =>
  ⟨originalShore (originalShore (offlineST K (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inl y)))),
    K.cut (offlineST K (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inl y)))⟩

theorem upperTable_min (K : WeightedGraph (Padded V ⊕ Padded V)) {x y : V} (hxy : x ≠ y) :
    IsSTMinCut K (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inl y))
      (offlineST K (Sum.inl (Sum.inl x)) (Sum.inl (Sum.inl y))) :=
  offlineST_correct K (by simp [hxy])

/-- **The upper table is valid**: its shores separate and cost at most their values. -/
theorem upperTable_ok (G : WeightedGraph V) (q : Padded V → Padded V) :
    UpperOK G (upperTable (star (paddedGraph G) q)) := by
  intro x y hxy
  have hA := upperTable_min (star (paddedGraph G) q) hxy
  refine ⟨by simpa [upperTable] using hA.1, by simpa [upperTable] using hA.2.1, ?_⟩
  exact (padded_cut_dominates G _).trans (star_cut_dominates _ q _)

/-- An exact lift makes the entry exact. -/
theorem upperTable_exact {G : WeightedGraph V} {q : Padded V → Padded V} {x y : V}
    (hxy : x ≠ y) (h : LiftExact (paddedGraph G) q (Sum.inl x) (Sum.inl y)) :
    Exact G (upperTable (star (paddedGraph G) q)) x y := by
  obtain ⟨S, A, hS, hAS, hc⟩ := h
  obtain ⟨hmin, hval⟩ := padded_minimum_extract G hS
  apply exact_of_value_le (upperTable_ok G q) hxy hmin
  have hA := upperTable_min (star (paddedGraph G) q) hxy
  have hxA : Sum.inl (Sum.inl x) ∈ A := (mem_originalShore A _).mp (hAS ▸ hS.1)
  have hyA : Sum.inl (Sum.inl y) ∉ A := fun h => hS.2.1 (hAS ▸ (mem_originalShore A _).mpr h)
  calc (upperTable (star (paddedGraph G) q) x y).value ≤ (star (paddedGraph G) q).cut A :=
        hA.2.2 A hxA hyA
    _ = (paddedGraph G).cut S := hc
    _ = G.cut (originalShore S) := hval

/-- **Exact below the threshold**: a minimum shore of value at most `w`. -/
theorem upperTable_exact_of_le {G : WeightedGraph V} (hG : Unweighted G)
    {q : Padded V → Padded V} {w : ℝ} (hp : PreservesFriendlyUpTo (paddedGraph G) q w)
    {x y : V} (hxy : x ≠ y) {S₀ : Finset V} (hS₀ : IsSTMinCut G x y S₀) (hw : G.cut S₀ ≤ w) :
    Exact G (upperTable (star (paddedGraph G) q)) x y :=
  upperTable_exact hxy (exists_exact_minimum_lift_upTo (padded_unweighted hG)
    (padded_min_degree G) q hp (by simp [hxy]) (padded_minCut_lift hS₀)
    (by rw [padded_cut_lift]; exact hw))

/-- **Exact by the fixed-cut property**: some minimum shore on which `x` has at most `k`
neighbours inside, or `y` at most `k` outside (`fixed_cut`). -/
theorem upperTable_exact_of_own {G : WeightedGraph V} (hG : Unweighted G)
    {q : Padded V → Padded V} {w k : ℝ} (hp : PreservesFriendlyUpTo (paddedGraph G) q w)
    (hk : 6 * (k + 2) ≤ w) {x y : V} (hxy : x ≠ y) {S₀ : Finset V} (hS₀ : IsSTMinCut G x y S₀)
    (hown : incident G x S₀ ≤ k ∨ incident G y S₀ᶜ ≤ k) :
    Exact G (upperTable (star (paddedGraph G) q)) x y := by
  obtain ⟨A, hA, -, hc⟩ := fixed_cut hG hp hk hS₀ hown
  exact upperTable_exact hxy ⟨triangleLift S₀, A, padded_minCut_lift hS₀, hA,
    hc.trans (padded_cut_lift G S₀).symm⟩

end Padded

end

end CutQueryComplexity.AllPairsSaving
