import CutQueryComplexity.UnitSTMinCut.Core
import CutQueryComplexity.CanonicalST.Counting.Main
import CutQueryComplexity.CanonicalST.Augmentation.Progress
import CutQueryComplexity.CanonicalST.LongEdge.Search

/-!
# Lemmas 31–33 of det-sparsifier.tex (Section 8)

* **Lemma 31** (`lem:shore-count`, few light candidates): for every graph `J ⊇ J₀`, at most
  `(2n)^{O(n/D)}` candidate shores `S ∈ 𝒜` have `c_J(S) ≤ n − 1` (`lem_shore_count`, with the
  explicit exponent `⌈64 n / D⌉`; `lem_shore_count_rpow`, with the real exponent `128 n / D`).
  A candidate is determined by its core trace (`CanonicalST.Counting.canonicalTrace_injective`),
  the seed graph `J₀` is supported in the core, so `c_{J₀}(S ∩ C) = c_{J₀}(S) ≤ c_J(S)`, and the
  library's count of core labelings that cut few edges of a graph of minimum degree `D`
  (`CanonicalST.Counting.coreLabelings_card_le`) applies. No property of `J` other than
  `J₀ ≤ J` is used, so `J` need not be supported in the core, contain `K`, or be simple.
  `lem_shore_count_prep` specializes to the preprocessing of `UnitSTMinCut/Core.lean` at
  `D = ⌈√n L⌉`.
* **Lemma 32** (`lem:short-augment`, sparse augmentation): if `f − k ≤ λ_J < f ≤ λ_G`, adding at
  most `√2 n √k` edges of `G ∖ J` to `J` supports an integral flow of value `f`
  (`lem_short_augment`). This is the library's
  `CanonicalST.Augmentation.exists_sparse_augmentation`, which already has the paper's bound;
  the restatement also counts the added edges with `WeightedGraph.edgeCount`.
* **Lemma 33** (`lem:long-edge`, long-edge search): for real potentials `φ_v ∈ [0, 1]` and
  `0 < σ < 1`, a public tree with `O(log(2n) + log(2/σ))` queries returns an edge of potential
  difference at least `σ/2`, or certifies that every edge has difference less than `σ`
  (`lem_long_edge`; program `LongEdgeReal.realLongEdge`, budget
  `72 ⌈log₂ m⌉ + 6 (⌈log₂ n⌉ + 1)` with `m = ⌊2/σ⌋ + 1` bins, at most
  `321 (log(2n) + log(2/σ))`, natural logarithms). The bins `⌊2φ_v/σ⌋` are computed from the
  public reals `φ, σ`; the rectangle schedule (`CanonicalST.LongEdge.family`, a deterministic
  list of `8 ⌈log₂ m⌉` bin assignments with three colours each, every rectangle joining only bins at
  distance at least two, and every such pair of bins separated by some rectangle) and the
  first-positive scan with one crossing-edge bisection (`CanonicalST.LongEdge.scanTests`) are
  the library's. *Deviation in the proof only:* the paper fixes the covering list by the
  probabilistic method (random marks and colours, `O(log(2m))` draws); the library constructs it
  explicitly. The statement is unchanged, and it holds for every nonnegatively weighted graph
  (an edge is a pair of positive weight), not only for unweighted ones.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CutQueryComplexity.UnitSTMinCut

open Finset WeightedGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Lemma 31: few light candidates -/

/-- **Lemma 31** (det-sparsifier.tex, `lem:shore-count`), general form: let `J₀` be a simple graph
supported in the core `C` with minimum degree at least `D ≥ 2` on `C`, and let `𝒜` be the fixed
family of canonical shores of `C` and `K` (`CanonicalST.canonicalFamily`). Then for **every**
graph `J` with `J₀ ≤ J`, at most `(2n)^{⌈64 n / D⌉}` shores `S ∈ 𝒜` have `c_J(S) ≤ n − 1`. -/
theorem shore_count_le (C : Finset V) (K J₀ : WeightedGraph V) {s t : V} (hst : s ≠ t)
    (hJ₀ : AllPairsAudit.Unweighted J₀) (hsupp : ∀ u v, u ∉ C ∨ v ∉ C → J₀.w u v = 0)
    {D : ℕ} (hD : 2 ≤ D) (hdeg : ∀ v ∈ C, (D : ℝ) ≤ J₀.degree v)
    (J : WeightedGraph V) (hJ : J₀.IsSubgraph J) :
    ((CanonicalST.canonicalFamily C K s t).filter
        (fun S => J.cut S ≤ (Fintype.card V : ℝ) - 1)).card ≤
      (2 * Fintype.card V) ^ ⌈64 * (Fintype.card V : ℝ) / (D : ℝ)⌉₊ := by
  set n := Fintype.card V
  have hn : 1 ≤ n := by simpa using card_le_univ ({s} : Finset V)
  calc ((CanonicalST.canonicalFamily C K s t).filter
        (fun S => J.cut S ≤ (n : ℝ) - 1)).card
      ≤ (CanonicalST.Counting.coreLabelings J₀ C n).card := by
        apply card_le_card_of_injOn (fun S : Finset V => S ∩ C)
        · intro S hS
          obtain ⟨-, hc⟩ := mem_filter.mp hS
          refine (CanonicalST.Counting.mem_coreLabelings J₀ C (S ∩ C) n).mpr
            ⟨inter_subset_right, ?_⟩
          have htr : J₀.cut (S ∩ C) = J₀.cut S :=
            CanonicalST.cut_eq_of_core_trace C J₀ hsupp (by rw [inter_assoc, inter_self])
          rw [htr]
          linarith [hJ.cut_le S]
        · intro S hS T hT he
          exact CanonicalST.Counting.canonicalTrace_injective C K hst
            (mem_filter.mp hS).1 (mem_filter.mp hT).1 he
    _ ≤ (2 * n) ^ CanonicalST.Counting.countExponent C.card n D :=
        CanonicalST.Counting.coreLabelings_card_le J₀ C hJ₀ hsupp hD (card_le_univ C) le_rfl
          hdeg
    _ ≤ (2 * n) ^ ⌈64 * (n : ℝ) / (D : ℝ)⌉₊ :=
        pow_le_pow_right' (by omega)
          (CanonicalST.Counting.countExponent_le_ambient (card_le_univ C) le_rfl)

/-- **Lemma 31** (det-sparsifier.tex, `lem:shore-count`): for the output `A` of the candidate-shore
preprocessing (any `A` with `CanonicalST.CoreSpec G D A`, `D ≥ 2`), the candidate shores
`𝒜 = CanonicalST.canonicalFamily A.C A.K s t`, and **every** graph `J ⊇ J₀ = A.J`, at most
`(2n)^{⌈64 n / D⌉}` candidates have `c_J(S) ≤ n − 1`. -/
theorem lem_shore_count {G : WeightedGraph V} {D : ℕ} {A : CanonicalST.CoreData V}
    (hA : CanonicalST.CoreSpec G D A) (hD : 2 ≤ D) {s t : V} (hst : s ≠ t)
    (J : WeightedGraph V) (hJ : A.J.IsSubgraph J) :
    ((CanonicalST.canonicalFamily A.C A.K s t).filter
        (fun S => J.cut S ≤ (Fintype.card V : ℝ) - 1)).card ≤
      (2 * Fintype.card V) ^ ⌈64 * (Fintype.card V : ℝ) / (D : ℝ)⌉₊ :=
  shore_count_le A.C A.K A.J hst A.J_unit hA.J_supported hD hA.min_degree J hJ

/-- With an empty core there is exactly one admissible trace, hence at most one candidate. -/
theorem canonicalFamily_card_le_one_of_empty (K : WeightedGraph V) (s t : V) :
    (CanonicalST.canonicalFamily ∅ K s t).card ≤ 1 := by
  have hsub : (univ.filter (CanonicalST.AdmissibleTrace (∅ : Finset V) s t)) ⊆ {∅} := by
    intro x hx
    have hx' := (mem_filter.mp hx).2.1
    simp only [subset_empty] at hx'
    simp [hx']
  calc (CanonicalST.canonicalFamily ∅ K s t).card
      ≤ (univ.filter (CanonicalST.AdmissibleTrace (∅ : Finset V) s t)).card := card_image_le
    _ ≤ ({∅} : Finset (Finset V)).card := card_le_card hsub
    _ = 1 := card_singleton _

/-- **Lemma 31 with an absolute constant in the exponent** (det-sparsifier.tex,
`lem:shore-count`): under the hypotheses of `shore_count_le`, at most `(2n)^{128 n / D}`
candidates have `c_J(S) ≤ n − 1`. (A nonempty core forces `D ≤ n − 1`, so
`⌈64 n / D⌉ ≤ 128 n / D`; an empty core has a single candidate.) -/
theorem shore_count_le_rpow (C : Finset V) (K J₀ : WeightedGraph V) {s t : V} (hst : s ≠ t)
    (hJ₀ : AllPairsAudit.Unweighted J₀) (hsupp : ∀ u v, u ∉ C ∨ v ∉ C → J₀.w u v = 0)
    {D : ℕ} (hD : 2 ≤ D) (hdeg : ∀ v ∈ C, (D : ℝ) ≤ J₀.degree v)
    (J : WeightedGraph V) (hJ : J₀.IsSubgraph J) :
    (((CanonicalST.canonicalFamily C K s t).filter
        (fun S => J.cut S ≤ (Fintype.card V : ℝ) - 1)).card : ℝ) ≤
      (2 * (Fintype.card V : ℝ)) ^ (128 * (Fintype.card V : ℝ) / (D : ℝ)) := by
  set n := Fintype.card V
  have hn : 1 ≤ n := by simpa using card_le_univ ({s} : Finset V)
  have hbase : (1 : ℝ) ≤ 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  rcases C.eq_empty_or_nonempty with hC | ⟨v, hv⟩
  · subst hC
    have h1 : (((CanonicalST.canonicalFamily ∅ K s t).filter
        (fun S => J.cut S ≤ (n : ℝ) - 1)).card : ℝ) ≤ 1 := by
      exact_mod_cast (card_filter_le _ _).trans (canonicalFamily_card_le_one_of_empty K s t)
    exact h1.trans (Real.one_le_rpow hbase (by positivity))
  · -- a core vertex has at least `D` and at most `n - 1` neighbours
    obtain ⟨hdeg', hcard⟩ := Core.degree_eq_card_adj hJ₀ v
    have hDn : D ≤ n := by
      have h := hdeg v hv
      rw [hdeg'] at h
      have : D ≤ (Core.adj J₀ v).card := by exact_mod_cast h
      omega
    have hDnR : (D : ℝ) ≤ n := by exact_mod_cast hDn
    have hx : (1 : ℝ) ≤ 64 * (n : ℝ) / D := by
      rw [le_div_iff₀ hDpos]
      linarith
    have hceil : (⌈64 * (n : ℝ) / (D : ℝ)⌉₊ : ℝ) ≤ 128 * (n : ℝ) / D := by
      have h1 := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 64 * (n : ℝ) / D by positivity)).le
      have h2 : 128 * (n : ℝ) / D = 2 * (64 * (n : ℝ) / D) := by ring
      linarith
    have hmain := shore_count_le C K J₀ hst hJ₀ hsupp hD hdeg J hJ
    have hmainR : (((CanonicalST.canonicalFamily C K s t).filter
        (fun S => J.cut S ≤ (n : ℝ) - 1)).card : ℝ) ≤
        (2 * (n : ℝ)) ^ (⌈64 * (n : ℝ) / (D : ℝ)⌉₊ : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hmain
    exact hmainR.trans (Real.rpow_le_rpow_of_exponent_le hbase hceil)

/-- **Lemma 31 with an absolute constant in the exponent**, for the output of the preprocessing
(any `A` with `CanonicalST.CoreSpec G D A`, `D ≥ 2`). -/
theorem lem_shore_count_rpow {G : WeightedGraph V} {D : ℕ} {A : CanonicalST.CoreData V}
    (hA : CanonicalST.CoreSpec G D A) (hD : 2 ≤ D) {s t : V} (hst : s ≠ t)
    (J : WeightedGraph V) (hJ : A.J.IsSubgraph J) :
    (((CanonicalST.canonicalFamily A.C A.K s t).filter
        (fun S => J.cut S ≤ (Fintype.card V : ℝ) - 1)).card : ℝ) ≤
      (2 * (Fintype.card V : ℝ)) ^ (128 * (Fintype.card V : ℝ) / (D : ℝ)) :=
  shore_count_le_rpow A.C A.K A.J hst A.J_unit hA.J_supported hD hA.min_degree J hJ

/-- **Lemma 31 for the preprocessing of Section 8** at `D = ⌈√n L⌉` (`Core.stDegree`), `n ≥ 2`:
on every simple graph `G`, for the output `A` of `Core.prepProgram`, the candidate family
`𝒜 = CanonicalST.canonicalFamily A.C A.K s t` and every graph `J ⊇ A.J`, at most
`(2n)^{⌈64 n / D⌉}` candidates have `c_J(S) ≤ n − 1`. -/
theorem lem_shore_count_prep {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G)
    (hn : 2 ≤ Fintype.card V) {s t : V} (hst : s ≠ t) (J : WeightedGraph V)
    (hJ : ((Core.prepProgram (Core.stDegree (Fintype.card V))).eval G.cut).J.IsSubgraph J) :
    ((CanonicalST.canonicalFamily
        ((Core.prepProgram (Core.stDegree (Fintype.card V))).eval G.cut).C
        ((Core.prepProgram (Core.stDegree (Fintype.card V))).eval G.cut).K s t).filter
        (fun S => J.cut S ≤ (Fintype.card V : ℝ) - 1)).card ≤
      (2 * Fintype.card V) ^
        ⌈64 * (Fintype.card V : ℝ) / (Core.stDegree (Fintype.card V) : ℝ)⌉₊ :=
  lem_shore_count (Core.prep_spec hG (Core.one_le_stDegree (by omega)) (by omega))
    (Core.two_le_stDegree hn) hst J hJ

/-! ## Lemma 32: sparse augmentation -/

/-- For a simple graph, the number of edges `edgeCount` equals the edge mass. -/
theorem edgeCount_eq_edgeMass {Q : WeightedGraph V} (hQ : AllPairsAudit.Unweighted Q) :
    (Q.edgeCount : ℝ) = Q.edgeMass := by
  have hQe : Q = SimpleGraph.toWeighted Q.support := by
    ext u v
    rw [SimpleGraph.toWeighted_w]
    rcases hQ u v with h | h
    · simp [WeightedGraph.support, h]
    · simp [WeightedGraph.support, h]
  have h := edgeMass_toWeighted Q.support
  rw [← hQe] at h
  rw [h]
  unfold WeightedGraph.edgeCount
  congr 1

/-- **Lemma 32** (det-sparsifier.tex, `lem:short-augment`, sparse augmentation): let `J ⊆ G` be
simple graphs, `s ≠ t`, and `f, k` naturals with `f − k ≤ λ_J < f ≤ λ_G`, where `λ_H` is the
minimum `s`–`t` cut value (`CanonicalST.Augmentation.terminalValue`). Then there is a set `Q` of
at most `√2 n √k` edges of `G ∖ J` (a simple subgraph of `G` with no edge of `J`) such that
`J + Q` is simple and supports an integral feasible `s`–`t` flow of value `f`
(`CanonicalST.Augmentation.FlowSpec`). This is the library's
`CanonicalST.Augmentation.exists_sparse_augmentation`, with the edges also counted by
`edgeCount`. -/
theorem lem_short_augment {J G : WeightedGraph V} (hJ : AllPairsAudit.Unweighted J)
    (hG : AllPairsAudit.Unweighted G) (hJG : J.IsSubgraph G) {s t : V} (hst : s ≠ t) {f k : ℕ}
    (hlower : (f : ℝ) - (k : ℝ) ≤ CanonicalST.Augmentation.terminalValue J s t)
    (hupper : CanonicalST.Augmentation.terminalValue J s t < f)
    (hfeas : (f : ℝ) ≤ CanonicalST.Augmentation.terminalValue G s t) :
    ∃ Q : WeightedGraph V, AllPairsAudit.Unweighted Q ∧ Q.IsSubgraph G ∧
      (∀ u v, 0 < Q.w u v → J.w u v = 0) ∧ AllPairsAudit.Unweighted (J.add Q) ∧
      (Q.edgeCount : ℝ) ≤ Real.sqrt 2 * Fintype.card V * Real.sqrt k ∧
      Q.edgeMass ≤ Real.sqrt 2 * Fintype.card V * Real.sqrt k ∧
      ∃ F : V → V → ℝ, CanonicalST.Augmentation.FlowSpec (J.add Q) s t f F := by
  obtain ⟨Q, hQ, hQG, hnew, hunit, hmass, F, hF⟩ :=
    CanonicalST.Augmentation.exists_sparse_augmentation hJ hG hJG hst hlower hupper hfeas
  exact ⟨Q, hQ, hQG, hnew, hunit, by rw [edgeCount_eq_edgeMass hQ]; exact hmass, hmass, F, hF⟩

/-! ## Lemma 33: long-edge search with real potentials -/

namespace LongEdgeReal

/-- The bin of a real potential `x`: `⌊2x/σ⌋` (det-sparsifier.tex, proof of `lem:long-edge`). -/
def binIndex (σ x : ℝ) : ℕ := ⌊2 * x / σ⌋₊

/-- The number of bins, `m = ⌊2/σ⌋ + 1`. -/
def binCount (σ : ℝ) : ℕ := ⌊2 / σ⌋₊ + 1

theorem bin_lower {σ x : ℝ} (hσ : 0 < σ) (hx : 0 ≤ x) : (binIndex σ x : ℝ) * (σ / 2) ≤ x := by
  have h := Nat.floor_le (show 0 ≤ 2 * x / σ by positivity)
  have he : (2 * x / σ) * (σ / 2) = x := by field_simp
  calc (binIndex σ x : ℝ) * (σ / 2) ≤ (2 * x / σ) * (σ / 2) :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = x := he

theorem bin_upper {σ x : ℝ} (hσ : 0 < σ) : x < ((binIndex σ x : ℝ) + 1) * (σ / 2) := by
  have h := Nat.lt_floor_add_one (2 * x / σ)
  have he : (2 * x / σ) * (σ / 2) = x := by field_simp
  calc x = (2 * x / σ) * (σ / 2) := he.symm
    _ < ((binIndex σ x : ℝ) + 1) * (σ / 2) := mul_lt_mul_of_pos_right h (by positivity)

/-- Every potential in `[0, 1]` lies in one of the `m` bins; the endpoint `1` lies in the last. -/
theorem binIndex_lt_count {σ x : ℝ} (hσ : 0 < σ) (hx : x ≤ 1) : binIndex σ x < binCount σ := by
  have h : 2 * x / σ ≤ 2 / σ := div_le_div_of_nonneg_right (by linarith) hσ.le
  have := Nat.floor_le_floor (R := ℝ) h
  unfold binIndex binCount
  omega

/-- A difference of at least `σ` spans two bins at distance at least two. -/
theorem bin_forward {σ x y : ℝ} (hσ : 0 < σ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hlen : σ ≤ |x - y|) :
    binIndex σ x + 2 ≤ binIndex σ y ∨ binIndex σ y + 2 ≤ binIndex σ x := by
  by_contra h
  have hxy : binIndex σ x ≤ binIndex σ y + 1 := by omega
  have hyx : binIndex σ y ≤ binIndex σ x + 1 := by omega
  have hxyR : (binIndex σ x : ℝ) ≤ (binIndex σ y : ℝ) + 1 := by exact_mod_cast hxy
  have hyxR : (binIndex σ y : ℝ) ≤ (binIndex σ x : ℝ) + 1 := by exact_mod_cast hyx
  have hη : 0 ≤ σ / 2 := by positivity
  have hmxy := mul_le_mul_of_nonneg_right hxyR hη
  have hmyx := mul_le_mul_of_nonneg_right hyxR hη
  have hxl := bin_lower hσ hx
  have hyl := bin_lower hσ hy
  have hxu := bin_upper (x := x) hσ
  have hyu := bin_upper (x := y) hσ
  have habs : |x - y| < σ := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  exact (not_lt_of_ge hlen) habs

theorem bin_gap_length {σ x y : ℝ} (hσ : 0 < σ) (hy : 0 ≤ y)
    (hgap : binIndex σ x + 2 ≤ binIndex σ y) : σ / 2 ≤ y - x := by
  have hgapR : (binIndex σ x : ℝ) + 2 ≤ (binIndex σ y : ℝ) := by exact_mod_cast hgap
  have hm := mul_le_mul_of_nonneg_right hgapR (show 0 ≤ σ / 2 by positivity)
  have hxu := bin_upper (x := x) hσ
  have hyl := bin_lower hσ hy
  nlinarith

/-- Two bins at distance at least two give a difference of at least `σ/2`. -/
theorem bin_backward {σ x y : ℝ} (hσ : 0 < σ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hgap : binIndex σ x + 2 ≤ binIndex σ y ∨ binIndex σ y + 2 ≤ binIndex σ x) :
    σ / 2 ≤ |x - y| := by
  rcases hgap with hgap | hgap
  · rw [abs_sub_comm]
    exact (bin_gap_length hσ hy hgap).trans (le_abs_self _)
  · exact (bin_gap_length hσ hx hgap).trans (le_abs_self _)

/-- The rectangle of assignment `A` and colour `r`: the vertices whose bin has colour `r`, split by
the bit `q` of the bin. -/
def binTestSets (b : V → ℕ) (A : CanonicalST.LongEdge.Assignment) (r : Fin 3) :
    Finset V × Finset V :=
  (univ.filter (fun v => A.p (b v) = r ∧ A.q (b v) = false),
   univ.filter (fun v => A.p (b v) = r ∧ A.q (b v) = true))

/-- The public rectangle schedule for a bin map `b` with `m` bins: the library's family of
`8 ⌈log₂ m⌉` assignments (`CanonicalST.LongEdge.family`), three colours each. -/
def binTests (b : V → ℕ) (m : ℕ) : List (Finset V × Finset V) :=
  ((CanonicalST.LongEdge.family m).product (univ : Finset (Fin 3)).toList).map
    (fun Ar => binTestSets b Ar.1 Ar.2)

omit [DecidableEq V] in
theorem binTests_length (b : V → ℕ) (m : ℕ) : (binTests b m).length = 24 * Nat.clog 2 m := by
  rw [binTests, List.length_map]
  calc ((CanonicalST.LongEdge.family m).product (univ : Finset (Fin 3)).toList).length =
        (CanonicalST.LongEdge.family m).length * (univ : Finset (Fin 3)).toList.length :=
      List.length_product _ _
    _ = 24 * Nat.clog 2 m := by
      simp only [CanonicalST.LongEdge.family_length, length_toList, card_univ, Fintype.card_fin]
      omega

omit [DecidableEq V] in
theorem binTests_disjoint (b : V → ℕ) (m : ℕ) : ∀ ST ∈ binTests b m, Disjoint ST.1 ST.2 := by
  intro ST hST
  obtain ⟨⟨A, r⟩, _, rfl⟩ := List.mem_map.mp hST
  apply disjoint_left.mpr
  intro v hv hw
  have hv := (mem_filter.mp hv).2.2
  have hw := (mem_filter.mp hw).2.2
  simp_all

theorem match_gap {ℓ i j : ℕ} {A : CanonicalST.LongEdge.Assignment}
    (hA : A ∈ CanonicalST.LongEdge.family ℓ) (hi : i < ℓ) (hj : j < ℓ)
    (hp : A.p i = A.p j) (hq : A.q i ≠ A.q j) : i + 2 ≤ j ∨ j + 2 ≤ i := by
  by_contra h
  have hc : i = j ∨ i + 1 = j ∨ j + 1 = i := by omega
  rcases hc with h | h | h
  · exact hq (congrArg A.q h)
  · exact CanonicalST.LongEdge.family_adjacent hA (i := i) (by omega)
      (by simpa only [h] using hp)
  · exact CanonicalST.LongEdge.family_adjacent hA (i := j) (by omega)
      (by simpa only [h] using hp.symm)

omit [DecidableEq V] in
/-- Every rectangle consists only of pairs of bins at distance at least two. -/
theorem binTests_sound {b : V → ℕ} {m : ℕ} (hb : ∀ v, b v < m) {ST : Finset V × Finset V}
    (hST : ST ∈ binTests b m) {u v : V} (hu : u ∈ ST.1) (hv : v ∈ ST.2) :
    b u + 2 ≤ b v ∨ b v + 2 ≤ b u := by
  obtain ⟨⟨A, r⟩, hAr, rfl⟩ := List.mem_map.mp hST
  have hA := (List.mem_product.mp hAr).1
  obtain ⟨hpu, hqu⟩ := (mem_filter.mp hu).2
  obtain ⟨hpv, hqv⟩ := (mem_filter.mp hv).2
  have hq : A.q (b u) ≠ A.q (b v) := by
    rw [hqu, hqv]
    decide
  exact match_gap hA (hb u) (hb v) (hpu.trans hpv.symm) hq

omit [DecidableEq V] in
/-- Every pair of bins at distance at least two is split by some rectangle. -/
theorem binTests_cover {b : V → ℕ} {m : ℕ} {u v : V} (hu : b u < m) (hv : b v < m)
    (hgap : b u + 2 ≤ b v ∨ b v + 2 ≤ b u) :
    ∃ ST ∈ binTests b m, (u ∈ ST.1 ∧ v ∈ ST.2) ∨ (v ∈ ST.1 ∧ u ∈ ST.2) := by
  obtain ⟨A, hA, hp, hq⟩ := CanonicalST.LongEdge.family_separates hu hv hgap
  refine ⟨binTestSets b A (A.p (b u)), ?_, ?_⟩
  · exact List.mem_map.mpr ⟨(A, A.p (b u)), List.mem_product.mpr
      ⟨hA, mem_toList.mpr (mem_univ _)⟩, rfl⟩
  · cases hqu : A.q (b u) <;> cases hqv : A.q (b v) <;> simp_all [binTestSets]

/-- The public query budget: `3` queries per rectangle and one crossing-edge bisection. -/
def realLongEdgeBudget (V : Type) [Fintype V] (σ : ℝ) : ℕ :=
  72 * Nat.clog 2 (binCount σ) + 6 * (Nat.clog 2 (Fintype.card V) + 1)

/-- **The long-edge search of Lemma 33** (det-sparsifier.tex, `lem:long-edge`) for real
potentials: test the rectangles of the public schedule for the bins `⌊2φ_v/σ⌋` in order, and at
the first positive test bisect both sides for an edge (`CanonicalST.LongEdge.scanTests`). The
tree depends only on `φ` and `σ`. -/
def realLongEdge (φ : V → ℝ) (σ : ℝ) :
    DTree (Finset V) ℝ (Option (V × V)) (realLongEdgeBudget V σ) :=
  (CanonicalST.LongEdge.scanTests (searchDepth V)
      (binTests (fun v => binIndex σ (φ v)) (binCount σ))).cast (by
    rw [binTests_length]
    unfold realLongEdgeBudget searchDepth
    ring)

/-- The two outcomes of Lemma 33: an edge of difference at least `σ/2`, or the certificate that
every edge has difference less than `σ`. -/
def Outcome (U : WeightedGraph V) (φ : V → ℝ) (σ : ℝ) : Option (V × V) → Prop
  | none => ∀ u v, 0 < U.w u v → |φ u - φ v| < σ
  | some (u, v) => 0 < U.w u v ∧ σ / 2 ≤ |φ u - φ v|

/-- **Correctness of the real long-edge search**, on every nonnegatively weighted graph. -/
theorem realLongEdge_correct (U : WeightedGraph V) (φ : V → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hφ : ∀ v, 0 ≤ φ v ∧ φ v ≤ 1) : Outcome U φ σ ((realLongEdge φ σ).eval U.cut) := by
  set b : V → ℕ := fun v => binIndex σ (φ v)
  have hb : ∀ v, b v < binCount σ := fun v => binIndex_lt_count hσ (hφ v).2
  have hs := CanonicalST.LongEdge.scanTests_correct U (searchDepth V)
    (Nat.le_pow_clog (by decide) _) (binTests b (binCount σ)) (binTests_disjoint b _)
  simp only [realLongEdge, DTree.eval_cast]
  cases he : (CanonicalST.LongEdge.scanTests (searchDepth V)
      (binTests b (binCount σ))).eval U.cut with
  | none =>
      simp only [he, CanonicalST.LongEdge.ScanResult] at hs
      intro u v huv
      by_contra hlen
      obtain ⟨ST, hST, hsep⟩ := binTests_cover (hb u) (hb v)
        (bin_forward hσ (hφ u).1 (hφ v).1 (not_lt.mp hlen))
      have hp : 0 < U.cross ST.1 ST.2 := by
        apply (U.cross_pos_iff _ _).mpr
        rcases hsep with ⟨hu, hv⟩ | ⟨hv, hu⟩
        · exact ⟨u, hu, v, hv, huv⟩
        · exact ⟨v, hv, u, hu, by simpa only [U.symm v u] using huv⟩
      rw [hs ST hST] at hp
      exact (lt_irrefl 0) hp
  | some e =>
      rcases e with ⟨u, v⟩
      simp only [he, CanonicalST.LongEdge.ScanResult] at hs
      obtain ⟨ST, hST, hu, hv, hp⟩ := hs
      exact ⟨hp, bin_backward hσ (hφ u).1 (hφ v).1 (binTests_sound hb hST hu hv)⟩

theorem realLongEdge_cost (φ : V → ℝ) (σ : ℝ) (read : Finset V → ℝ) :
    (realLongEdge φ σ).cost read ≤ realLongEdgeBudget V σ := DTree.cost_le _ _

/-! ### The logarithmic budget -/

/-- `⌈log₂ m⌉ ≤ log m / log 2 + 1` for `m ≥ 1`. -/
theorem clog_le_log_div {m : ℕ} (hm : 1 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ Real.log m / Real.log 2 + 1 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases Nat.lt_or_ge 1 m with h | h
  · have hk : 1 ≤ Nat.clog 2 m := Nat.clog_pos (by norm_num) h
    have hlt := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) h
    have hR : (2 : ℝ) ^ (Nat.clog 2 m).pred < m := by exact_mod_cast hlt
    have hlog := Real.log_lt_log (by positivity) hR
    rw [Real.log_pow] at hlog
    have hpred : (((Nat.clog 2 m).pred : ℕ) : ℝ) = (Nat.clog 2 m : ℝ) - 1 := by
      rw [Nat.pred_eq_sub_one, Nat.cast_sub hk, Nat.cast_one]
    rw [hpred] at hlog
    rw [← sub_le_iff_le_add, le_div_iff₀ hl2]
    exact hlog.le
  · have hm1 : m = 1 := by omega
    subst hm1
    simp

/-- `⌈log₂ n⌉ ≤ log(2n) / log 2`. -/
theorem clog_le_log_two_mul (n : ℕ) : (Nat.clog 2 n : ℝ) ≤ Real.log (2 * n) / Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h := clog_le_log_div hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [Real.log_mul (by norm_num) hn0, add_div, div_self hl2.ne']
    linarith

/-- `⌈log₂ m⌉ ≤ log(2/σ) / log 2 + 2` for the `m = ⌊2/σ⌋ + 1` bins, `0 < σ < 1`. -/
theorem clog_binCount_le {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) :
    (Nat.clog 2 (binCount σ) : ℝ) ≤ Real.log (2 / σ) / Real.log 2 + 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2σ : 2 < 2 / σ := by rw [lt_div_iff₀ hσ]; linarith
  have hm : ((binCount σ : ℕ) : ℝ) ≤ 2 * (2 / σ) := by
    unfold binCount
    push_cast
    have := Nat.floor_le (show (0 : ℝ) ≤ 2 / σ by positivity)
    linarith
  have hm1 : 1 ≤ binCount σ := by unfold binCount; omega
  have hlog : Real.log (binCount σ) ≤ Real.log 2 + Real.log (2 / σ) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by exact_mod_cast hm1) hm
  have h := clog_le_log_div hm1
  have hdiv : Real.log (binCount σ) / Real.log 2 ≤ 1 + Real.log (2 / σ) / Real.log 2 := by
    rw [div_le_iff₀ hl2, add_mul, one_mul, div_mul_cancel₀ _ hl2.ne']
    exact hlog
  linarith

/-- The constant of Lemma 33. -/
def longEdgeConst : ℝ := 321

/-- **The budget of Lemma 33 is `O(log(2n) + log(2/σ))`**: at most
`321 (log(2n) + log(2/σ))` for `0 < σ < 1`. -/
theorem realLongEdgeBudget_le {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) :
    (realLongEdgeBudget V σ : ℝ) ≤
      longEdgeConst * (Real.log (2 * Fintype.card V) + Real.log (2 / σ)) := by
  have hl2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hl2pos : 0 < Real.log 2 := by linarith
  have h2σ : 2 ≤ 2 / σ := by rw [le_div_iff₀ hσ]; linarith
  have ha : Real.log 2 ≤ Real.log (2 / σ) := Real.log_le_log (by norm_num) h2σ
  have hb : 0 ≤ Real.log (2 * (Fintype.card V : ℝ)) := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
    · simp [h0]
    · apply Real.log_nonneg
      have : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hpos
      linarith
  have hm := clog_binCount_le hσ hσ1
  have hn := clog_le_log_two_mul (Fintype.card V)
  set a := Real.log (2 / σ)
  set b := Real.log (2 * (Fintype.card V : ℝ))
  have hbudget : (realLongEdgeBudget V σ : ℝ) =
      72 * (Nat.clog 2 (binCount σ) : ℝ) + 6 * ((Nat.clog 2 (Fintype.card V) : ℝ) + 1) := by
    unfold realLongEdgeBudget
    push_cast
    ring
  rw [hbudget]
  -- clear the denominators `log 2`
  have hma : (Nat.clog 2 (binCount σ) : ℝ) * Real.log 2 ≤ a + 2 * Real.log 2 := by
    have := mul_le_mul_of_nonneg_right hm hl2pos.le
    rwa [add_mul, div_mul_cancel₀ _ hl2pos.ne'] at this
  have hnb : (Nat.clog 2 (Fintype.card V) : ℝ) * Real.log 2 ≤ b := by
    have := mul_le_mul_of_nonneg_right hn hl2pos.le
    rwa [div_mul_cancel₀ _ hl2pos.ne'] at this
  have key : (72 * (Nat.clog 2 (binCount σ) : ℝ) + 6 * ((Nat.clog 2 (Fintype.card V) : ℝ) + 1)) *
      Real.log 2 ≤ (longEdgeConst * (b + a)) * Real.log 2 := by
    unfold longEdgeConst
    nlinarith
  exact le_of_mul_le_mul_right key hl2pos

/-! ### Searching `G ∖ J` -/

/-- The search on `G ∖ J` for an explicit `J ≤ G`: each virtual cut costs one original query
(`deletionQuery`, `c_{G - J}(S) = c_G(S) - c_J(S)`). -/
def realDeletionLongEdge (J : WeightedGraph V) (φ : V → ℝ) (σ : ℝ) :
    DTree (Finset V) ℝ (Option (V × V)) (realLongEdgeBudget V σ) :=
  ((realLongEdge φ σ).substitute (deletionQuery J)).cast (Nat.mul_one _)

theorem realDeletionLongEdge_correct (G J : WeightedGraph V) (hJ : ∀ u v, J.w u v ≤ G.w u v)
    (φ : V → ℝ) {σ : ℝ} (hσ : 0 < σ) (hφ : ∀ v, 0 ≤ φ v ∧ φ v ≤ 1) :
    Outcome (G.subtract J) φ σ ((realDeletionLongEdge J φ σ).eval G.cut) := by
  have he : (fun S => (deletionQuery J S).eval G.cut) = (G.subtract J).cut :=
    funext (deletionQuery_eval G J hJ)
  simp only [realDeletionLongEdge, DTree.eval_cast, DTree.eval_substitute, he]
  exact realLongEdge_correct (G.subtract J) φ hσ hφ

theorem realDeletionLongEdge_cost (J : WeightedGraph V) (φ : V → ℝ) (σ : ℝ)
    (read : Finset V → ℝ) : (realDeletionLongEdge J φ σ).cost read ≤ realLongEdgeBudget V σ :=
  DTree.cost_le _ _

end LongEdgeReal

/-- **Lemma 33** (det-sparsifier.tex, `lem:long-edge`, long-edge search): there is an absolute
constant `K` such that for every finite vertex set `V` (of size `n`), all potentials
`φ_v ∈ [0, 1]` and every `0 < σ < 1`, one public deterministic tree with at most
`K (log(2n) + log(2/σ))` queries on every answer function returns, on every graph `U` accessed
by cut queries, either an edge (`0 < U.w u v`) with `|φ_u − φ_v| ≥ σ/2`, or `none`, certifying
that every edge has `|φ_u − φ_v| < σ`. Here `K = 321`; the graph may have arbitrary nonnegative
weights. -/
theorem lem_long_edge :
    ∃ K : ℝ, 0 < K ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (φ : V → ℝ) (σ : ℝ),
      0 < σ → σ < 1 → (∀ v, 0 ≤ φ v ∧ φ v ≤ 1) →
      ∃ q : ℕ, (q : ℝ) ≤ K * (Real.log (2 * Fintype.card V) + Real.log (2 / σ)) ∧
        ∃ T : DTree (Finset V) ℝ (Option (V × V)) q, (∀ read, T.cost read ≤ q) ∧
          ∀ U : WeightedGraph V, LongEdgeReal.Outcome U φ σ (T.eval U.cut) := by
  refine ⟨LongEdgeReal.longEdgeConst, by norm_num [LongEdgeReal.longEdgeConst], ?_⟩
  intro V _ _ φ σ hσ hσ1 hφ
  exact ⟨LongEdgeReal.realLongEdgeBudget V σ, LongEdgeReal.realLongEdgeBudget_le hσ hσ1,
    LongEdgeReal.realLongEdge φ σ, LongEdgeReal.realLongEdge_cost φ σ,
    fun U => LongEdgeReal.realLongEdge_correct U φ hσ hφ⟩

end
end CutQueryComplexity.UnitSTMinCut
