import CutQueryComplexity.Certificate.LowerBound
import CutQueryComplexity.UndirectedClosure.CertificateSkeleton
import CutQueryComplexity.SupportForest.Support
import CutQueryComplexity.Primitive.Learn

/-! # At least `n − 1` cut queries for any finite distortion (Proposition 15)

Proposition `prop:lower` of `det-sparsifier.tex` (*Deterministic Sparsifiers and Exact Minimum
Cuts from Cut Queries*): for graphs with arbitrary nonnegative real weights, every deterministic
cut-query algorithm that outputs a graph approximating the cuts of its input with some finite
distortion makes at least `n − 1` queries on some input.

An algorithm is a deterministic tree
`T : DTree (Finset (Fin n)) ℝ (Option (WeightedGraph (Fin n))) q` of any budget `q`, run on the
honest cut oracle `G.cut`. As for the library's other graph-valued endpoints, it is correct on `G`
when it returns `some H` with the guarantee. The guarantee
`ApproximatesCuts G H α` is equation `eq:cut-sparsifier` of the paper: `1 ≤ α` and
`c_G(S) ≤ c_H(S) ≤ α c_G(S)` for every shore `S`. Inputs and outputs are `WeightedGraph`s, so
their weights are nonnegative, and the real factor `α` may depend on the input.

* `n_sub_one_le_cost_unitComplete`: for `n ≥ 2`, every such tree asks at least `n − 1` queries on
  the unit complete graph `Certificate.unitComplete (Fin n)`. For `n ≤ 1` the bound `n − 1 = 0`
  would be trivial.
* `exists_input_n_sub_one_le_cost`: the paper's wording, some input forces `n − 1` queries.
* `exists_tree_approximatesCuts`: the hypothesis is satisfiable, by exact reconstruction with
  distortion `1`, so the bound is not vacuous.

The proof follows the paper. Let `Q` be the set of shores that the tree asks on the unit complete
graph `K` (`Certificate.queriedShores`, at most `cost` of them). The answers `c_K(S)` for
`S ∈ Q` have a nonnegative completion `F` with at most `|Q|` positive unordered pairs
(`UndirectedClosure.exists_sparse_completion`: the paper's rank argument, which moves the
coefficients along a dependence until the positive columns are independent). The tree returns
the same output on `F`, since `F` answers every shore it asks as `K` does
(`Certificate.eval_eq_of_consistent`); together this is `exists_sparse_replay`. If the cost were
below `n − 1`, the support of `F` would have fewer than `n − 1` edges and so be disconnected,
giving a nonempty proper shore `S` with `c_F(S) = 0`
(`exists_zero_shore_of_edgeCount_add_one_lt`), while `c_K(S) = |S| |Sᶜ| ≥ 1`. The common output
`H` would then satisfy both `c_H(S) ≤ α · 0` and `c_H(S) ≥ c_K(S) ≥ 1`.
-/

set_option autoImplicit false

namespace CutQueryComplexity.DeterministicSparsifier

open WeightedGraph Certificate

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Cut approximation with a distortion -/

/-- `H` approximates the cuts of `G` with distortion `α`, equation `eq:cut-sparsifier` of
`det-sparsifier.tex`: `1 ≤ α` and `c_G(S) ≤ c_H(S) ≤ α c_G(S)` for every shore `S`, including
the shores of cut value zero. -/
def ApproximatesCuts (G H : WeightedGraph V) (α : ℝ) : Prop :=
  1 ≤ α ∧ ∀ S : Finset V, G.cut S ≤ H.cut S ∧ H.cut S ≤ α * G.cut S

/-- Every graph approximates its own cuts with distortion `1`. -/
theorem approximatesCuts_self (G : WeightedGraph V) : ApproximatesCuts G G 1 :=
  ⟨le_rfl, fun _ => ⟨le_rfl, (one_mul _).ge⟩⟩

/-- A finite distortion preserves cuts of value zero exactly. -/
theorem ApproximatesCuts.cut_eq_zero {G H : WeightedGraph V} {α : ℝ}
    (h : ApproximatesCuts G H α) {S : Finset V} (hS : G.cut S = 0) : H.cut S = 0 := by
  have h1 := (h.2 S).1
  have h2 := (h.2 S).2
  rw [hS] at h1
  rw [hS, mul_zero] at h2
  linarith

/-! ## Sparse supports have zero cuts -/

omit [DecidableEq V] in
/-- `edgeCount` is the number of edges of the positive support. -/
theorem natCard_support_edgeSet (F : WeightedGraph V) :
    Nat.card F.support.edgeSet = F.edgeCount := by
  classical
  unfold WeightedGraph.edgeCount
  rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]

omit [DecidableEq V] in
/-- A graph whose positive support is connected has at least `|V| − 1` positive edges. -/
theorem card_le_edgeCount_add_one_of_connected (F : WeightedGraph V)
    (hc : F.support.Connected) : Fintype.card V ≤ F.edgeCount + 1 := by
  have h := hc.card_vert_le_card_edgeSet_add_one
  rwa [Nat.card_eq_fintype_card, natCard_support_edgeSet] at h

/-- A graph with fewer than `|V| − 1` positive edges has a nonempty proper shore of cut value
zero. -/
theorem exists_zero_shore_of_edgeCount_add_one_lt (F : WeightedGraph V)
    (h : F.edgeCount + 1 < Fintype.card V) : ∃ S, ProperShore S ∧ F.cut S = 0 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine SupportForest.exists_zero_shore_of_not_connected F fun hc => ?_
  have := card_le_edgeCount_add_one_of_connected F hc
  omega

/-! ## Replay on a sparse completion -/

/-- The rank step in the proof of `prop:lower` of `det-sparsifier.tex`. For every deterministic
tree, with any output type, and every input `G`, there is a nonnegatively weighted graph `F` with
at most `T.cost G.cut` positive unordered pairs on which the tree returns the same output as on
`G`. In the proof, `F` is a sparse completion of the answers on the shores asked on `G`, so it
answers each of them as `G` does. -/
theorem exists_sparse_replay {O : Type} {q : ℕ} (T : DTree (Finset V) ℝ O q)
    (G : WeightedGraph V) :
    ∃ F : WeightedGraph V, F.edgeCount ≤ T.cost G.cut ∧ T.eval F.cut = T.eval G.cut := by
  obtain ⟨F, hFedges, hFans⟩ := UndirectedClosure.exists_sparse_completion
    (queriedShores T G) (fun S => G.cut S.val) ⟨G, fun _ => rfl⟩
  exact ⟨F, hFedges.trans (queriedShores_card_le T G),
    eval_eq_of_consistent T fun S hS => hFans ⟨S, hS⟩⟩

/-! ## The lower bound -/

/-- `prop:lower` of `det-sparsifier.tex` on an arbitrary vertex set with `|V| ≥ 2`. A
deterministic tree, of any budget, that returns on every nonnegatively weighted graph `G` on `V`
some graph `H` approximating the cuts of `G` with a finite distortion `α ≥ 1`, which may depend on
`G`, asks at least `|V| − 1` queries on the unit complete graph. -/
theorem card_sub_one_le_cost_unitComplete (hn : 2 ≤ Fintype.card V) {q : ℕ}
    (T : DTree (Finset V) ℝ (Option (WeightedGraph V)) q)
    (hT : ∀ G : WeightedGraph V, ∃ H, T.eval G.cut = some H ∧ ∃ α : ℝ, ApproximatesCuts G H α) :
    Fintype.card V - 1 ≤ T.cost (Certificate.unitComplete V).cut := by
  set K := Certificate.unitComplete V
  obtain ⟨F, hFedges, heval⟩ := exists_sparse_replay T K
  by_contra hlt
  push Not at hlt
  obtain ⟨S, hS, hS0⟩ := exists_zero_shore_of_edgeCount_add_one_lt F (by omega)
  obtain ⟨H, hH, α, hα⟩ := hT K
  obtain ⟨H', hH', α', hα'⟩ := hT F
  rw [heval, hH, Option.some_inj] at hH'
  subst hH'
  have h0 : H.cut S = 0 := hα'.cut_eq_zero hS0
  have h1 : 1 ≤ K.cut S := (one_le_mincutValue_unitComplete hn).trans (mincutValue_le K hS)
  have h2 : K.cut S ≤ H.cut S := (hα.2 S).1
  linarith

/-- **Proposition 15** (`prop:lower` of `det-sparsifier.tex`). Let `n ≥ 2`, and let `T` be a
deterministic cut-query tree, of any budget `q`, that on every nonnegatively weighted graph `G` on
`Fin n` returns some explicit weighted graph `H` with `c_G(S) ≤ c_H(S) ≤ α c_G(S)` for every shore
`S`, for some real `α ≥ 1` that may depend on `G`. Then `T` asks at least `n − 1` queries on the
honest cut oracle of the unit complete graph. -/
theorem n_sub_one_le_cost_unitComplete {n : ℕ} (hn : 2 ≤ n) {q : ℕ}
    (T : DTree (Finset (Fin n)) ℝ (Option (WeightedGraph (Fin n))) q)
    (hT : ∀ G : WeightedGraph (Fin n), ∃ H, T.eval G.cut = some H ∧
      ∃ α : ℝ, ApproximatesCuts G H α) :
    n - 1 ≤ T.cost (Certificate.unitComplete (Fin n)).cut := by
  have h := card_sub_one_le_cost_unitComplete (by rwa [Fintype.card_fin]) T hT
  rwa [Fintype.card_fin] at h

/-- `prop:lower` of `det-sparsifier.tex` in the paper's words: every deterministic cut-query tree
that outputs a graph approximating the cuts of its input with some finite distortion makes at
least `n − 1` queries on some input. -/
theorem exists_input_n_sub_one_le_cost {n : ℕ} (hn : 2 ≤ n) {q : ℕ}
    (T : DTree (Finset (Fin n)) ℝ (Option (WeightedGraph (Fin n))) q)
    (hT : ∀ G : WeightedGraph (Fin n), ∃ H, T.eval G.cut = some H ∧
      ∃ α : ℝ, ApproximatesCuts G H α) :
    ∃ G : WeightedGraph (Fin n), n - 1 ≤ T.cost G.cut :=
  ⟨_, n_sub_one_le_cost_unitComplete hn T hT⟩

/-- The hypothesis of `prop:lower` (`n_sub_one_le_cost_unitComplete`) is satisfiable for every
`n`, so the bound is not vacuous. Exact reconstruction (`reconstruct`, with `n + n(n − 1)/2`
queries) returns its input, which approximates its own cuts with distortion `1`. -/
theorem exists_tree_approximatesCuts (n : ℕ) :
    ∃ (q : ℕ) (T : DTree (Finset (Fin n)) ℝ (Option (WeightedGraph (Fin n))) q),
      ∀ G : WeightedGraph (Fin n), ∃ H, T.eval G.cut = some H ∧
        ∃ α : ℝ, ApproximatesCuts G H α :=
  ⟨_, reconstruct.map some, fun G =>
    ⟨G, by rw [DTree.eval_map, DTree.eval, reconstruct_run], 1, approximatesCuts_self G⟩⟩

end CutQueryComplexity.DeterministicSparsifier
