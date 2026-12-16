import CutQueryComplexity.AllPairs.Main
import CutQueryComplexity.UnitAllPairsMinCut.Core

/-! # The randomized core: one sparsifier, one partition, one recovery

Milestone M1 of `docs/RANDOMIZED_GOMORY_HU_PLAN.md`, following [RAP] pp. 1–2 (*Randomized all-pairs
minimum cut: an exact Gomory–Hu tree in `O(n^{3/2})` cut queries*).

The only randomness is the accuracy-`1/2` cut sparsifier `AllPairs.initialSparsifier`. On success it
returns `K` with `½ c_G ≤ c_K ≤ 3/2 c_G`, so `H = 2K` (`doubled K`) satisfies
`c_G ≤ c_H ≤ 3 c_G`, that is `UnitGlobalMinCut.Quality G id H 3` (`doubled_quality`). Everything after
the sparsifier is deterministic in the explicit graph `K`:

* `UnitAllPairsMinCut.friendlyPass id H 3` takes the offline leaves `leafMap id H t θ` with
  `θ = 6N`, `t = 1 + ⌊√θ⌋`, and shaves them at `τ = t` from validated degrees and leaf boundaries
  (`4N` queries). Starting from the identity map, which trivially preserves friendly cuts,
  `friendlyPass_spec` gives a block map `p` with `PreservesFriendly G p` and ordered boundary at
  most `218 N t`. This is [RAP]'s single partition and shaving step, with the library's
  friendliness threshold (friendly cuts of value at most `2N`) and shaving constants.
* `UnitAllPairsMinCut.recoverProg p (sqB N)` recovers every external row by sparse decoding with the
  deterministic family of `Recovery.lem_counts_ii` and validated singleton degrees; at most
  `finalCap N` queries once the boundary is at most `2 · KK N · 2^80`, which `218 N t` is.
* The output is the explicit block star `publicStar p R d`, equal to `star G p` on honest runs.

`coreComp_spec`: on a simple graph with at least two vertices and a good sparsifier, the output is
`star G p` for some `p` with `PreservesFriendly G p`, within `coreCap N = 4N + finalCap N` queries.
`coreTree K` compiles the computation at the public cap `coreCap N`, so that the cap holds on every
oracle, including after a failed sparsifier. `starProgram σ` binds the sparsifier to `coreTree`;
`starProgram_failure` bounds the probability that its output is not such a star by the
sparsifier's failure probability `baseB V ^ (-σ)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CutQueryComplexity.RandomizedAllPairs

open WeightedGraph Finset AllPairsAudit AllPairs UnitGlobalMinCut UnitAllPairsMinCut Search
  Probability
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `H = 2K`: the sparsifier with doubled weights. -/
def doubled (K : WeightedGraph V) : WeightedGraph V := K.scale 2 (by norm_num)

/-- An accuracy-`1/2` sparsifier, doubled, has quality `3` on the identity map:
`c_G ≤ c_{2K} ≤ 3 c_G` for every shore. -/
theorem doubled_quality {G K : WeightedGraph V} (hK : IsCutSparsifier (1 / 2) G K) :
    Quality G id (doubled K) 3 := by
  intro T
  have h := hK.2 T
  rw [GHReduction.pull_id_shore]
  simp only [doubled, cut_scale]
  constructor <;> linarith [h.1, h.2]

/-- The identity map preserves every cut, in particular every friendly cut. -/
theorem preservesFriendly_id (G : WeightedGraph V) : PreservesFriendly G (id : V → V) :=
  fun _ _ _ u v h => by rw [show u = v from h]

/-- The core cap: `4N` for the friendly pass and `finalCap N` for recovery. Irreducible, so
that concrete instances such as `coreTree` on `Fin 6` elaborate without evaluating the index;
its value is `coreCap_eq`. -/
@[irreducible] def coreCap (N : ℕ) : ℕ := 4 * N + finalCap N

theorem coreCap_eq (N : ℕ) : coreCap N = 4 * N + finalCap N := by unfold coreCap; rfl

/-- **The deterministic core after the sparsifier**, as a computation in the explicit `K`. -/
def coreComp (K : WeightedGraph V) : Comp (Finset V) ℝ (WeightedGraph (V ⊕ V)) :=
  (friendlyPass id (doubled K) 3).bind fun p =>
    (recoverProg p (sqB (Fintype.card V))).map fun Rd => publicStar p Rd.1 Rd.2

/-- `passT N 3 ≤ 4 · sqB N`, since `6N < (3 sqB N)²`. -/
theorem passT_three_le (N : ℕ) : passT N 3 ≤ 4 * sqB N := by
  have hB := lt_sqB_sq N
  have hB1 := one_le_sqB N
  have hs : Nat.sqrt (passTheta N 3) < 3 * sqB N := by
    rw [Nat.sqrt_lt']
    unfold passTheta
    nlinarith
  unfold passT
  omega

/-- **The core.** On a simple graph with at least two vertices and an accuracy-`1/2`
sparsifier `K`, the computation returns the exact block star of a map that preserves friendly
cuts, within the core cap. -/
theorem coreComp_spec {G K : WeightedGraph V} (hG : Unweighted G) (hN : 2 ≤ Fintype.card V)
    (hK : IsCutSparsifier (1 / 2) G K) :
    ∃ p, PreservesFriendly G p ∧ (coreComp K).eval G.cut = star G p ∧
      (coreComp K).cost G.cut ≤ coreCap (Fintype.card V) := by
  set N := Fintype.card V
  obtain ⟨hp, hbd, -⟩ := friendlyPass_spec hG (by norm_num) (preservesFriendly_id G)
    (doubled_quality hK)
  set p := (friendlyPass id (doubled K) 3).eval G.cut
  have hbd' : (∑ b, G.cut (fiber p b)) ≤ 2 * (KK N : ℝ) * 2 ^ 80 := by
    have ht : (passT N 3 : ℝ) ≤ 4 * sqB N := by exact_mod_cast passT_three_le N
    have hKK : (KK N : ℝ) = N * sqB N := by unfold KK; push_cast; ring
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hsq : (0 : ℝ) ≤ sqB N := Nat.cast_nonneg _
    calc (∑ b, G.cut (fiber p b)) ≤ 218 * N * passT N 3 := by exact_mod_cast hbd
      _ ≤ 218 * N * (4 * sqB N) := by gcongr
      _ ≤ 2 * (KK N : ℝ) * 2 ^ 80 := by rw [hKK]; nlinarith
  refine ⟨p, hp, ?_, ?_⟩
  · simp only [coreComp, Comp.eval_bind, Comp.eval_map]
    rw [recoverProg_eval hG]
    exact publicStar_correct G p
  · simp only [coreComp, Comp.cost_bind, Comp.cost_map]
    have h1 : (friendlyPass id (doubled K) 3).cost G.cut = 4 * N :=
      friendlyPass_cost id (doubled K) 3 G.cut
    have h2 : (recoverProg p (sqB N)).cost G.cut ≤ finalCap N := recoverProg_cost hG p hN hbd'
    change (friendlyPass id (doubled K) 3).cost G.cut +
      (recoverProg p (sqB N)).cost G.cut ≤ coreCap N
    rw [coreCap_eq]
    omega

/-- The core compiled at the public cap: the cap holds on every oracle. -/
def coreTree (K : WeightedGraph V) :
    DTree (Finset V) ℝ (Option (WeightedGraph (V ⊕ V))) (coreCap (Fintype.card V)) :=
  (coreComp K).toDTree (coreCap (Fintype.card V))

theorem coreTree_spec {G K : WeightedGraph V} (hG : Unweighted G) (hN : 2 ≤ Fintype.card V)
    (hK : IsCutSparsifier (1 / 2) G K) :
    ∃ p, PreservesFriendly G p ∧ (coreTree K).eval G.cut = some (star G p) := by
  obtain ⟨p, hp, heval, hcost⟩ := coreComp_spec hG hN hK
  exact ⟨p, hp, by rw [coreTree, Comp.toDTree_eval _ _ hcost, heval]⟩

/-- The randomized budget: the sparsifier's public cap plus the core cap. Irreducible, like
`coreCap`; its value is `starBudget_eq`. -/
@[irreducible] def starBudget (V : Type) [Fintype V] (σ : ℝ) : ℕ :=
  sparsifierBudget V σ + coreCap (Fintype.card V)

theorem starBudget_eq (V : Type) [Fintype V] (σ : ℝ) :
    starBudget V σ = sparsifierBudget V σ + coreCap (Fintype.card V) := by
  unfold starBudget; rfl

/-- **The randomized star program**: draw the sparsifier, then run the deterministic core. -/
def starProgram (σ : ℝ) : RTree (Finset V) ℝ (Option (WeightedGraph (V ⊕ V))) (starBudget V σ) :=
  ((initialSparsifier V σ).bind fun answer => match answer with
    | none => RTree.pure (PMF.pure none)
    | some K => RTree.ofDeterministic (coreTree K)).cast (starBudget_eq V σ).symm

/-- The good outputs of the star program: the exact star of a map preserving friendly cuts. -/
def GoodStar (G : WeightedGraph V) (o : Option (WeightedGraph (V ⊕ V))) : Prop :=
  ∃ p, PreservesFriendly G p ∧ o = some (star G p)

/-- **Failure of the star program** is at most the sparsifier's failure probability. -/
theorem starProgram_failure (G : WeightedGraph V) (hG : Unweighted G) (hN : 2 ≤ Fintype.card V)
    {σ : ℝ} (hσ : 0 ≤ σ) :
    mass ((starProgram σ).eval G.cut) (fun o => ¬GoodStar G o) ≤
      ENNReal.ofReal (baseB V ^ (-σ)) := by
  rw [starProgram, RTree.eval_cast, RTree.eval_bind]
  refine (mass_bind_le_add ((initialSparsifier V σ).eval G.cut) _
    (fun o => ¬∃ K, o = some K ∧
      IsSparseCutSparsifier (1 / 2) (edgeBound V (paramc V σ (1 / 2))) G K)
    (fun o => ¬GoodStar G o)
    (δ := ENNReal.ofReal (baseB V ^ (-σ))) (ε := 0)
    (initialSparsifier_failure G (by omega) hσ) ?_).trans (by simp)
  intro answer hg
  obtain ⟨K, rfl, hK⟩ := not_not.mp hg
  obtain ⟨p, hp, ho⟩ := coreTree_spec hG hN hK.1
  simp only [RTree.eval_ofDeterministic, ho, mass_pure]
  have hgood : GoodStar G (some (star G p)) := ⟨p, hp, rfl⟩
  simp [hgood]

/-- Every supported run of the star program, on every oracle, respects its public budget. -/
theorem starProgram_cost (σ : ℝ) (oracle : Finset V → ℝ)
    {out : Option (WeightedGraph (V ⊕ V)) × ℕ}
    (ho : out ∈ (RTree.run oracle (starProgram (V := V) σ)).support) :
    out.2 ≤ starBudget V σ := RTree.cost_le _ _ ho

end

end CutQueryComplexity.RandomizedAllPairs
