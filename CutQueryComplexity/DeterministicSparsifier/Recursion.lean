import CutQueryComplexity.DeterministicSparsifier.Interface
import CutQueryComplexity.DeterministicSparsifier.SpectralFacts
import CutQueryComplexity.DeterministicSparsifier.Middle
import CutQueryComplexity.Search.Subst
import CutQueryComplexity.Search.Combinators
import CutQueryComplexity.Graph.Operations

/-! # Recursive calls on the middle graphs (det-sparsifier.tex, §4.5, Proposition 14)

The proof of Proposition 14 (`prop:grid`) treats every middle graph `Q_ij` of Lemma 11
(`lem:middle`) in one of two ways. The graphs `Q_ih` involving the last type are learned exactly
("Graphs involving the last type"; for distinct types only the pairs across the two copies are
inspected). The graphs of two point-mass types are sparsified by the statement `𝒯(t', K_{t'})`
of the previous exponent ("Pairs of point-mass types"): `Q_jj` on the pool `C_j` padded to `M_j`
vertices; for `i < j`, the first side cut into groups of at most `M_j` vertices, the whole second
side kept in every piece, each piece padded to `2 M_j` vertices, a cut of a piece answered by two
rectangles of `Q_ij`, and the outputs summed. This file provides these three steps as generic
program combinators, independent of the attachment data, and at the end the facts that connect
them to the middle graphs of `Middle.lean`.

**Setting.** The original oracle has questions of any type `I` and real answers (`G.cut` with
`I = Finset V` in the application). The graph being processed is `Q : WeightedGraph W` on a
finite type `W` (`V` for `Q_ii`, the two copies `V ⊕ V` for `Q_ij`, `i < j`). It is accessed only
through a simulator `sim : Finset W → Comp I ℝ ℝ`; `Simulates o Q sim k` says that on the oracle
`o` every simulated cut `sim T` returns `c_Q(T)` with at most `k` queries (Lemma 11:
`midDiagQuery`/`midOffQuery` with `k = 6 ⌊log₂(2r)⌋²`, or `k = 6` for two point-mass types;
`simulates_midDiag`, `simulates_midOff`, `*_point`). All programs are total: they return
well-formed graphs on every oracle, depend only on public data (`Finset.equivFin` and
`Finset.toList` are choices on public sets), and the supports of their outputs are controlled on
every oracle (`*_support`).

**Combinators.**
1. `embedProg S m P sim` runs a program `P` for graphs on `Fin m` on a graph `Q` whose positive
   edges lie inside `S`, `|S| ≤ m`: `S` is enumerated by `enum S : Fin |S| ↪ W` (chosen from `S`
   alone), `Fin |S|` sits in `Fin m` by `Fin.castLE` (the other `m − |S|` vertices are isolated
   padding vertices, which need not exist in `W`), each shore `T` of `Fin m` is answered by `sim`
   on the elements of `S` whose index lies in `T` (`pullShore`), and the output is pulled back to
   `Fin |S|` and pushed to `W` (`liftOut`). A graph `H'` with `L_{Q'} ⪯ L_{H'} ⪯ β L_{Q'}` for
   the padded graph `Q'` has no edge at a padding vertex (test with its indicator), so nothing is
   lost (`SpectralApprox.comap_of_push`). `embedProg_spec`: `Q ⪯ H ⪯ β Q` and at most `k κ`
   queries when `P` has factor `β` and cost `κ` on every honest oracle; `embedProg_tspec` with
   the guarantee of Definition 6 (`TGuarantee`): cost `k · K m²/β`, at most `36 (m − 1)` edges.
2. `bipartiteProg X Y b P sim` handles a graph whose positive edges all join `X` to a disjoint `Y`:
   `X` is cut into `⌈|X|/b⌉` groups of at most `b` elements by the order of `enum X`
   (`sideGroup`, `numGroups`), the piece `crossPiece Q g Y` of a group `g` holds the edges between
   `g` and `Y` (the pieces sum to `Q`, `sum_crossPiece`), a cut of a piece is the sum of two
   rectangles of `Q` (`pieceSim`, six simulated cuts), each piece is processed by
   `embedProg (g ∪ Y) (2 b)` (`pieceRun`), and the outputs are summed. `bipartiteProg_spec`:
   `Q ⪯ H ⪯ β Q` with at most `⌈|X|/b⌉ · 6 k κ` queries; `bipartiteProg_tspec`: at most
   `24 k K (M_x + b) b / β` queries when `|X| ≤ M_x`, `|Y| ≤ b`, for every `M_x`; and
   `bipartiteProg_cost_le`: at most `48 k K M_x b / β` when `b ≤ M_x` (the paper's case
   `M_j ≤ M_i`; when `M_x < b`, exchange `X` and `Y`, `bipartite_comm`). The recursive outputs are
   arbitrary graphs on the supports of the pieces, so the output lies on `X ∪ Y` but may have edges
   inside `X` or inside `Y` (`bipartiteProg_support`).
3. `exactProg P sim` learns `Q` exactly when its positive edges lie in a given set `P` of ordered
   pairs (in one orientation): every listed pair `(a, b)` is a rectangle of singletons (three
   simulated cuts, `eq:rect`), and the learned values are clamped at `0` and symmetrized
   (`learnedGraph`). `exactProg_eval`: the output is `Q`; `exactProg_cost`: at most `3 k |P|`
   queries; `exactProg_spec`: `Q ⪯ H ⪯ 1 · Q`. `pairs_of_support`, `pairs_of_bipartite` give the
   pair sets `S × S` and `X × Y`.

`TGuarantee m β K P` is the body of Definition 6 (`def:T`) for one program, and `tProg hT m β` is
the program supplied by `hT : TStatement t K` (the empty program outside the range of
Definition 6), chosen from public data only.

**Application** (last section). `simulates_midDiag`, `simulates_midOff` and their point-mass
versions package Lemma 11 (`midDiagQuery_spec`, `midOffQuery_spec`) as `Simulates`;
`midDiag_support` (in `Middle.lean`) is the support hypothesis of `embedProg_spec` for
`S = C_i`, and `midOff_bipartite` that of `bipartiteProg_spec` for `X = inl '' C_i`,
`Y = inr '' C_j` (disjoint, `disjoint_inl_inr`).
-/

set_option autoImplicit false

namespace CutQueryComplexity.DeterministicSparsifier.Rec

open Finset Search

noncomputable section

/-! ## Definition 6 for one program -/

/-- The guarantee of Definition 6 (`def:T`) for one program `P` on `m` vertices with target `β`
and constant `K`: on every honest oracle `G.cut` of a graph on `Fin m`, the output has at most
`36 (m − 1)` positive edges and `G ⪯ H ⪯ β G`, with at most `K m² / β` queries. -/
def TGuarantee (m : ℕ) (β K : ℝ) (P : Comp (Finset (Fin m)) ℝ (WeightedGraph (Fin m))) : Prop :=
  ∀ G : WeightedGraph (Fin m), (P.eval G.cut).edgeCount ≤ 36 * (m - 1) ∧
    SpectralApprox G (P.eval G.cut) β ∧ (P.cost G.cut : ℝ) ≤ K * (m : ℝ) ^ 2 / β

/-- `TStatement t K` (Definition 6) is the existence of programs with `TGuarantee`. -/
theorem tStatement_iff (t K : ℝ) :
    TStatement t K ↔ ∀ m : ℕ, 2 ≤ m → ∀ β : ℝ, 2 ≤ β → β ≤ (m : ℝ) ^ (1 - t) →
      ∃ P : Comp (Finset (Fin m)) ℝ (WeightedGraph (Fin m)), TGuarantee m β K P :=
  Iff.rfl

/-- The program supplied by `TStatement t K` for `m` vertices and target `β`
(`Classical.choose` of the statement, which does not mention any graph), and the empty program
outside the range `2 ≤ m`, `2 ≤ β ≤ m^{1−t}` of Definition 6. -/
def tProg {t K : ℝ} (hT : TStatement t K) (m : ℕ) (β : ℝ) :
    Comp (Finset (Fin m)) ℝ (WeightedGraph (Fin m)) :=
  if h : 2 ≤ m ∧ 2 ≤ β ∧ β ≤ (m : ℝ) ^ (1 - t) then Classical.choose (hT m h.1 β h.2.1 h.2.2)
  else .pure 0

/-- In the range of Definition 6, `tProg` has the guarantee of Definition 6. -/
theorem tProg_spec {t K : ℝ} (hT : TStatement t K) {m : ℕ} {β : ℝ} (hm : 2 ≤ m) (hβ : 2 ≤ β)
    (hβm : β ≤ (m : ℝ) ^ (1 - t)) : TGuarantee m β K (tProg hT m β) := by
  rw [tProg, dite_eq_left ⟨hm, hβ, hβm⟩]
  exact Classical.choose_spec (hT m hm β hβ hβm)

/-- The cost bound of a guarantee is nonnegative (it bounds the cost on the zero graph). -/
theorem TGuarantee.cost_nonneg {m : ℕ} {β K : ℝ}
    {P : Comp (Finset (Fin m)) ℝ (WeightedGraph (Fin m))} (hP : TGuarantee m β K P) :
    0 ≤ K * (m : ℝ) ^ 2 / β :=
  (Nat.cast_nonneg _).trans (hP 0).2.2

/-! ## Simulated oracles -/

section Simulation

variable {I W : Type} [Fintype W] [DecidableEq W]

/-- `sim` simulates the cut oracle of `Q` on the oracle `o`: every simulated cut `sim T` returns
`c_Q(T)` and makes at most `k` queries to `o`. -/
structure Simulates (o : I → ℝ) (Q : WeightedGraph W) (sim : Finset W → Comp I ℝ ℝ) (k : ℕ) :
    Prop where
  eval_eq : ∀ T, (sim T).eval o = Q.cut T
  cost_le : ∀ T, (sim T).cost o ≤ k

variable {o : I → ℝ} {Q : WeightedGraph W} {sim : Finset W → Comp I ℝ ℝ} {k : ℕ}

/-- A program for the cut oracle of `Q` run through the simulator returns what it returns on the
honest oracle `Q.cut`. -/
theorem Simulates.subst_eval (h : Simulates o Q sim k) {β : Type} (c : Comp (Finset W) ℝ β) :
    (c.subst sim).eval o = c.eval Q.cut :=
  Comp.eval_subst _ _ _ h.eval_eq c

/-- A program for the cut oracle of `Q` run through the simulator costs at most `k` times its
cost on `Q.cut`. -/
theorem Simulates.subst_cost (h : Simulates o Q sim k) {β : Type} (c : Comp (Finset W) ℝ β) :
    (c.subst sim).cost o ≤ k * c.cost Q.cut :=
  Comp.cost_subst_le _ _ _ h.eval_eq h.cost_le c

/-- The rectangle `w_Q(A, B) = (c_Q(A) + c_Q(B) − c_Q(A ∪ B)) / 2` from three simulated cuts
(`eq:rect`, Lemma 3(a)). -/
def simRect (sim : Finset W → Comp I ℝ ℝ) (A B : Finset W) : Comp I ℝ ℝ :=
  (sim A).bind fun a => (sim B).bind fun b => (sim (A ∪ B)).map fun c => (a + b - c) / 2

/-- On an honest simulator, `simRect` returns the weight between disjoint sets. -/
theorem simRect_eval (h : Simulates o Q sim k) {A B : Finset W} (hAB : Disjoint A B) :
    (simRect sim A B).eval o = Q.cross A B := by
  simp only [simRect, Comp.eval_bind, Comp.eval_map, h.eval_eq]
  rw [Q.cross_eq_three_cuts hAB]

/-- A simulated rectangle costs at most `3 k` queries. -/
theorem simRect_cost (h : Simulates o Q sim k) (A B : Finset W) :
    (simRect sim A B).cost o ≤ 3 * k := by
  simp only [simRect, Comp.cost_bind, Comp.cost_map]
  have h1 := h.cost_le A
  have h2 := h.cost_le B
  have h3 := h.cost_le (A ∪ B)
  omega

end Simulation

/-! ## Relabelling along embeddings -/

section Relabel

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]

/-- **Padding loses nothing.** If `H` approximates the push-forward `f_* G` of a graph along an
embedding `f : A ↪ B` (`L_{f_* G} ⪯ L_H ⪯ α L_{f_* G}`), then `H` has no edge at a vertex `p`
outside the image of `f` (test with the indicator of `p`: `c_H({p}) ≤ α c_{f_* G}({p}) = 0`), and
the pull-back `f^* H` approximates `G` within `α`. -/
theorem SpectralApprox.comap_of_push {f : A ↪ B} {G : WeightedGraph A} {H : WeightedGraph B}
    {α : ℝ} (h : SpectralApprox (pushGraph f G) H α) : SpectralApprox G (comapGraph f H) α := by
  have hzero : ∀ u v, v ∉ Set.range f → H.w u v = 0 := by
    intro u v hv
    have hxf : (fun x => if x ∈ ({v} : Finset B) then (1 : ℝ) else 0) ∘ f = fun _ => 0 := by
      funext a
      simp only [Function.comp_apply, mem_singleton]
      exact ite_eq_right fun hav => hv ⟨a, hav⟩
    have h1 := (h (fun x => if x ∈ ({v} : Finset B) then (1 : ℝ) else 0)).2
    rw [quad_pushGraph, hxf, quad_indicator, H.cut_singleton] at h1
    have hq : quad G (fun _ => (0 : ℝ)) = 0 := by simp [quad]
    rw [hq, mul_zero] at h1
    have hle : H.w v u ≤ H.degree v :=
      single_le_sum (f := fun x => H.w v x) (fun x _ => H.nonneg v x) (mem_univ u)
    rw [H.symm]
    exact le_antisymm (hle.trans h1) (H.nonneg v u)
  intro y
  have hx : Function.extend f y 0 ∘ f = y := funext fun a => f.injective.extend_apply y 0 a
  have h1 := quad_pushGraph f G (Function.extend f y 0)
  have h2 := quad_comapGraph f H hzero (Function.extend f y 0)
  rw [hx] at h1 h2
  rw [← h1, h2]
  exact h _

/-- Pushing a graph forward along an embedding does not create edges. -/
theorem edgeCount_pushGraph_le (f : A ↪ B) (H : WeightedGraph A) :
    (pushGraph f H).edgeCount ≤ H.edgeCount := by
  classical
  unfold WeightedGraph.edgeCount
  rw [← card_map f.sym2Map]
  apply card_le_card
  intro e he
  induction e using Sym2.ind with
  | h u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      have hu : u ∈ Set.range f := by
        by_contra hu
        exact he (pushGraph_w_eq_zero f H (Or.inl hu))
      have hv : v ∈ Set.range f := by
        by_contra hv
        exact he (pushGraph_w_eq_zero f H (Or.inr hv))
      obtain ⟨i, rfl⟩ := hu
      obtain ⟨j, rfl⟩ := hv
      have hij : H.w i j ≠ 0 := by
        rw [← pushGraph_w_apply f H i j]
        exact he
      rw [mem_map]
      refine ⟨s(i, j), ?_, by simp⟩
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact hij

omit [DecidableEq B] in
/-- Pulling a graph back along an embedding does not create edges. -/
theorem edgeCount_comapGraph_le (f : A ↪ B) (H : WeightedGraph B) :
    (comapGraph f H).edgeCount ≤ H.edgeCount := by
  classical
  unfold WeightedGraph.edgeCount
  rw [← card_map f.sym2Map]
  apply card_le_card
  intro e he
  rw [mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  induction e' using Sym2.ind with
  | h i j =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he'
      rw [Function.Embedding.sym2Map_apply, Sym2.map_mk, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet]
      exact he'

end Relabel

/-! ## Combinator 1: a program for `Fin m` on a graph supported on `S`, `|S| ≤ m` -/

section Embed

variable {W : Type} [Fintype W] [DecidableEq W]

/-- The enumeration `Fin |S| ↪ W` of a set `S`, chosen from `S` alone (`Finset.equivFin`). -/
def enum (S : Finset W) : Fin S.card ↪ W :=
  S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

omit [Fintype W] [DecidableEq W] in
/-- The enumeration takes values in `S`. -/
theorem enum_mem (S : Finset W) (i : Fin S.card) : enum S i ∈ S := (S.equivFin.symm i).2

omit [Fintype W] [DecidableEq W] in
/-- The enumeration inverts `Finset.equivFin`. -/
theorem enum_equivFin (S : Finset W) {w : W} (hw : w ∈ S) : enum S (S.equivFin ⟨w, hw⟩) = w := by
  simp [enum]

omit [Fintype W] [DecidableEq W] in
/-- The enumeration is onto `S`. -/
theorem range_enum (S : Finset W) : Set.range (enum S) = ↑S := by
  ext w
  refine ⟨?_, fun hw => ⟨S.equivFin ⟨w, hw⟩, enum_equivFin S hw⟩⟩
  rintro ⟨i, rfl⟩
  exact enum_mem S i

omit [Fintype W] [DecidableEq W] in
/-- A graph whose positive edges lie inside `S` has no edge leaving `S`. -/
theorem w_eq_zero_of_support {Q : WeightedGraph W} {S : Finset W}
    (hQ : ∀ u v, Q.w u v ≠ 0 → u ∈ S ∧ v ∈ S) (u v : W) (hv : v ∉ S) : Q.w u v = 0 := by
  by_contra hne
  exact hv (hQ u v hne).2

/-- The shore of `W` asked for a shore `T` of `Fin m`: the elements of `S` whose index (in the
enumeration `enum S`, placed in `Fin m` by `Fin.castLE`) lies in `T`. -/
def pullShore (S : Finset W) {m : ℕ} (h : S.card ≤ m) (T : Finset (Fin m)) : Finset W :=
  (univ.filter fun i : Fin S.card => Fin.castLEEmb h i ∈ T).map (enum S)

/-- The graph on `Fin m` presented to the program: `Q` on the indices of `S`, with the vertices
`|S|, …, m − 1` isolated (padding). -/
def padGraph (S : Finset W) {m : ℕ} (h : S.card ≤ m) (Q : WeightedGraph W) :
    WeightedGraph (Fin m) :=
  pushGraph (Fin.castLEEmb h) (comapGraph (enum S) Q)

/-- The output on `Fin m` brought back to `W`: its edges between the indices of `S`, placed on
the corresponding elements of `S`. -/
def liftOut (S : Finset W) {m : ℕ} (h : S.card ≤ m) (H : WeightedGraph (Fin m)) :
    WeightedGraph W :=
  pushGraph (enum S) (comapGraph (Fin.castLEEmb h) H)

/-- If `Q` has no edge leaving `S`, a cut of the padded graph is the cut of `Q` at the pulled
shore. -/
theorem cut_padGraph {S : Finset W} {m : ℕ} (h : S.card ≤ m) {Q : WeightedGraph W}
    (hQ : ∀ u v, v ∉ S → Q.w u v = 0) (T : Finset (Fin m)) :
    (padGraph S h Q).cut T = Q.cut (pullShore S h T) := by
  rw [padGraph, cut_pushGraph, cut_comapGraph _ _ fun u v hv => hQ u v (by
    rwa [range_enum] at hv)]
  rfl

/-- If `Q` has no edge leaving `S`, an approximation of the padded graph brings back to an
approximation of `Q` with the same factor. -/
theorem approx_liftOut {S : Finset W} {m : ℕ} (h : S.card ≤ m) {Q : WeightedGraph W}
    (hQ : ∀ u v, v ∉ S → Q.w u v = 0) {H : WeightedGraph (Fin m)} {β : ℝ}
    (hH : SpectralApprox (padGraph S h Q) H β) : SpectralApprox Q (liftOut S h H) β :=
  SpectralApprox.pushGraph (fun u v hv => hQ u v (by rwa [range_enum] at hv))
    (SpectralApprox.comap_of_push hH)

omit [Fintype W] in
/-- The brought-back output has its edges inside `S`. -/
theorem liftOut_support (S : Finset W) {m : ℕ} (h : S.card ≤ m) (H : WeightedGraph (Fin m))
    {u v : W} (huv : (liftOut S h H).w u v ≠ 0) : u ∈ S ∧ v ∈ S := by
  have key : ∀ x : W, x ∉ S → x ∉ Set.range (enum S) := fun x hx => by
    rw [range_enum]; exact hx
  refine ⟨?_, ?_⟩
  · by_contra hu
    exact huv (pushGraph_w_eq_zero _ _ (Or.inl (key u hu)))
  · by_contra hv
    exact huv (pushGraph_w_eq_zero _ _ (Or.inr (key v hv)))

/-- Bringing the output back does not create edges. -/
theorem edgeCount_liftOut_le (S : Finset W) {m : ℕ} (h : S.card ≤ m) (H : WeightedGraph (Fin m)) :
    (liftOut S h H).edgeCount ≤ H.edgeCount :=
  (edgeCount_pushGraph_le _ _).trans (edgeCount_comapGraph_le _ _)

/-- **Combinator 1** (the recursive call on `Q_jj` in the proof of Proposition 14, `prop:grid`).
Run the program `P` for graphs on `Fin m` on the graph `Q` accessed through `sim`, where `Q` is
supported on `S` and `|S| ≤ m`: every shore `T` of `Fin m` is answered by `sim (pullShore S h T)`,
and the output is brought back to `W` by `liftOut`. When `|S| > m` the program returns the empty
graph without queries. The program depends only on `S`, `m`, `P` and `sim`. -/
def embedProg {I : Type} (S : Finset W) (m : ℕ)
    (P : Comp (Finset (Fin m)) ℝ (WeightedGraph (Fin m))) (sim : Finset W → Comp I ℝ ℝ) :
    Comp I ℝ (WeightedGraph W) :=
  if h : S.card ≤ m then (P.subst fun T => sim (pullShore S h T)).map (liftOut S h)
  else .pure 0

variable {I : Type} {o : I → ℝ} {Q : WeightedGraph W} {sim : Finset W → Comp I ℝ ℝ} {k : ℕ}

/-- The padded simulator answers the cut queries of the padded graph. -/
theorem Simulates.pad (hsim : Simulates o Q sim k) {S : Finset W} {m : ℕ} (h : S.card ≤ m)
    (hQ : ∀ u v, v ∉ S → Q.w u v = 0) :
    Simulates o (padGraph S h Q) (fun T => sim (pullShore S h T)) k :=
  ⟨fun T => by rw [hsim.eval_eq, cut_padGraph h hQ], fun _ => hsim.cost_le _⟩

/-- On an honest simulator, `embedProg` returns the brought-back output of `P` on the honest
oracle of the padded graph. -/
theorem embedProg_eval (hsim : Simulates o Q sim k) {S : Finset W}
    (hQ : ∀ u v, Q.w u v ≠ 0 → u ∈ S ∧ v ∈ S) {m : ℕ} (hS : S.card ≤ m)
    (P : Comp (Finset (Fin m)) ℝ (WeightedGraph (Fin m))) :
    (embedProg S m P sim).eval o = liftOut S hS (P.eval (padGraph S hS Q).cut) := by
  rw [embedProg, dite_eq_left hS, Comp.eval_map,
    (hsim.pad hS (w_eq_zero_of_support hQ)).subst_eval]

/-- On an honest simulator, `embedProg` costs at most `k` times the cost of `P` on the honest
oracle of the padded graph. -/
theorem embedProg_cost_le (hsim : Simulates o Q sim k) {S : Finset W}
    (hQ : ∀ u v, Q.w u v ≠ 0 → u ∈ S ∧ v ∈ S) {m : ℕ} (hS : S.card ≤ m)
    (P : Comp (Finset (Fin m)) ℝ (WeightedGraph (Fin m))) :
    (embedProg S m P sim).cost o ≤ k * P.cost (padGraph S hS Q).cut := by
  rw [embedProg, dite_eq_left hS, Comp.cost_map]
  exact (hsim.pad hS (w_eq_zero_of_support hQ)).subst_cost P

/-- **Combinator 1, specification.** Let `Q` be supported on `S` with `|S| ≤ m`, accessed
through an honest simulator with at most `k` queries per cut. If `P` returns `G ⪯ H ⪯ β G` and
costs at most `κ` on the honest oracle of every graph on `Fin m`, then `embedProg S m P sim`
returns `Q ⪯ H ⪯ β Q` with at most `k κ` queries. -/
theorem embedProg_spec (hsim : Simulates o Q sim k) {S : Finset W}
    (hQ : ∀ u v, Q.w u v ≠ 0 → u ∈ S ∧ v ∈ S) {m : ℕ} (hS : S.card ≤ m)
    {P : Comp (Finset (Fin m)) ℝ (WeightedGraph (Fin m))} {β κ : ℝ}
    (happrox : ∀ G : WeightedGraph (Fin m), SpectralApprox G (P.eval G.cut) β)
    (hcost : ∀ G : WeightedGraph (Fin m), (P.cost G.cut : ℝ) ≤ κ) :
    SpectralApprox Q ((embedProg S m P sim).eval o) β ∧
      ((embedProg S m P sim).cost o : ℝ) ≤ k * κ := by
  refine ⟨?_, ?_⟩
  · rw [embedProg_eval hsim hQ hS]
    exact approx_liftOut hS (w_eq_zero_of_support hQ) (happrox _)
  · have h1 : ((embedProg S m P sim).cost o : ℝ) ≤ (k : ℝ) * P.cost (padGraph S hS Q).cut := by
      exact_mod_cast embedProg_cost_le hsim hQ hS P
    exact h1.trans (mul_le_mul_of_nonneg_left (hcost _) (Nat.cast_nonneg k))

omit [Fintype W] in
/-- On every oracle, the output of `embedProg` has its edges inside `S`. -/
theorem embedProg_support (S : Finset W) (m : ℕ)
    (P : Comp (Finset (Fin m)) ℝ (WeightedGraph (Fin m))) (sim : Finset W → Comp I ℝ ℝ)
    (o : I → ℝ) {u v : W} (huv : ((embedProg S m P sim).eval o).w u v ≠ 0) : u ∈ S ∧ v ∈ S := by
  unfold embedProg at huv
  split at huv
  · rename_i h
    rw [Comp.eval_map] at huv
    exact liftOut_support S h _ huv
  · exact absurd rfl huv

/-- On an honest simulator, the output of `embedProg` has at most as many edges as the output of
`P` on the padded graph; in particular at most `E` if `P` outputs at most `E` edges on every honest
oracle. -/
theorem embedProg_edgeCount (hsim : Simulates o Q sim k) {S : Finset W}
    (hQ : ∀ u v, Q.w u v ≠ 0 → u ∈ S ∧ v ∈ S) {m : ℕ} (hS : S.card ≤ m)
    {P : Comp (Finset (Fin m)) ℝ (WeightedGraph (Fin m))} {E : ℕ}
    (hE : ∀ G : WeightedGraph (Fin m), (P.eval G.cut).edgeCount ≤ E) :
    ((embedProg S m P sim).eval o).edgeCount ≤ E := by
  rw [embedProg_eval hsim hQ hS]
  exact (edgeCount_liftOut_le S hS _).trans (hE _)

/-- **Combinator 1 with the guarantee of Definition 6.** If `P` satisfies `TGuarantee m β K P`,
then `embedProg S m P sim` returns `Q ⪯ H ⪯ β Q` with at most `k · K m² / β` queries and at most
`36 (m − 1)` positive edges. -/
theorem embedProg_tspec (hsim : Simulates o Q sim k) {S : Finset W}
    (hQ : ∀ u v, Q.w u v ≠ 0 → u ∈ S ∧ v ∈ S) {m : ℕ} (hS : S.card ≤ m)
    {P : Comp (Finset (Fin m)) ℝ (WeightedGraph (Fin m))} {β K : ℝ} (hP : TGuarantee m β K P) :
    SpectralApprox Q ((embedProg S m P sim).eval o) β ∧
      ((embedProg S m P sim).cost o : ℝ) ≤ k * (K * (m : ℝ) ^ 2 / β) ∧
      ((embedProg S m P sim).eval o).edgeCount ≤ 36 * (m - 1) :=
  ⟨(embedProg_spec hsim hQ hS (fun G => (hP G).2.1) (fun G => (hP G).2.2)).1,
    (embedProg_spec hsim hQ hS (fun G => (hP G).2.1) (fun G => (hP G).2.2)).2,
    embedProg_edgeCount hsim hQ hS fun G => (hP G).1⟩

end Embed

/-! ## Combinator 2: bipartite pieces -/

section Bipartite

variable {W : Type} [Fintype W] [DecidableEq W]

/-- The piece of `Q` between `A` and `B`: the edges of `Q` with one endpoint in `A` and the other
in `B`. -/
def crossPiece (Q : WeightedGraph W) (A B : Finset W) : WeightedGraph W where
  w u v := if (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) then Q.w u v else 0
  symm u v := by
    have hswap : ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) ↔ ((v ∈ A ∧ u ∈ B) ∨ (v ∈ B ∧ u ∈ A)) := by
      tauto
    by_cases h : (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)
    · rw [ite_eq_left h, ite_eq_left (hswap.mp h), Q.symm]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (hswap.mpr h')]
  nonneg u v := by
    split
    · exact Q.nonneg u v
    · exact le_rfl
  diag v := by
    split
    · exact Q.diag v
    · rfl

omit [Fintype W] in
/-- The piece between `A` and `B` has its edges inside `A ∪ B`. -/
theorem crossPiece_support (Q : WeightedGraph W) (A B : Finset W) {u v : W}
    (huv : (crossPiece Q A B).w u v ≠ 0) : u ∈ A ∪ B ∧ v ∈ A ∪ B := by
  by_contra hc
  apply huv
  change (if (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) then Q.w u v else 0) = 0
  rw [ite_eq_right]
  rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
  · exact hc ⟨mem_union_left _ hu, mem_union_right _ hv⟩
  · exact hc ⟨mem_union_right _ hu, mem_union_left _ hv⟩

/-- A cut of the piece between disjoint `A` and `B` is the sum of two rectangles of `Q`:
`c(T) = w_Q(T ∩ A, B ∖ T) + w_Q(T ∩ B, A ∖ T)`. -/
theorem cut_crossPiece (Q : WeightedGraph W) {A B : Finset W} (hAB : Disjoint A B)
    (T : Finset W) :
    (crossPiece Q A B).cut T = Q.cross (T ∩ A) (B \ T) + Q.cross (T ∩ B) (A \ T) := by
  simp only [WeightedGraph.cut_eq_sum_ite, WeightedGraph.cross_eq_sum_ite, crossPiece,
    ← sum_add_distrib]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have hu : u ∈ A → u ∉ B := fun ha hb => disjoint_left.mp hAB ha hb
  have hv : v ∈ A → v ∉ B := fun ha hb => disjoint_left.mp hAB ha hb
  by_cases huT : u ∈ T <;> by_cases huA : u ∈ A <;> by_cases huB : u ∈ B <;>
    by_cases hvT : v ∈ T <;> by_cases hvA : v ∈ A <;> by_cases hvB : v ∈ B <;>
    simp_all

omit [Fintype W] in
/-- The two sides of a rectangle of a piece cut are disjoint. -/
theorem disjoint_shore_inter_sdiff (T A B : Finset W) : Disjoint (T ∩ A) (B \ T) :=
  disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 (mem_inter.mp ha).1

/-- A simulated cut of the piece between `A` and `B`: the two rectangles `w_Q(T ∩ A, B ∖ T)` and
`w_Q(T ∩ B, A ∖ T)`, six simulated cuts of `Q` ("a cut of a piece is a sum of two rectangles of
`Q_ij`", proof of Proposition 14). -/
def pieceSim {I : Type} (sim : Finset W → Comp I ℝ ℝ) (A B T : Finset W) : Comp I ℝ ℝ :=
  (simRect sim (T ∩ A) (B \ T)).bind fun r₁ =>
    (simRect sim (T ∩ B) (A \ T)).map fun r₂ => r₁ + r₂

variable {I : Type} {o : I → ℝ} {Q : WeightedGraph W} {sim : Finset W → Comp I ℝ ℝ} {k : ℕ}

/-- For disjoint `A`, `B`, the piece simulator answers the cuts of the piece with at most `6 k`
queries. -/
theorem Simulates.piece (hsim : Simulates o Q sim k) {A B : Finset W} (hAB : Disjoint A B) :
    Simulates o (crossPiece Q A B) (pieceSim sim A B) (6 * k) := by
  refine ⟨fun T => ?_, fun T => ?_⟩
  · simp only [pieceSim, Comp.eval_bind, Comp.eval_map]
    rw [simRect_eval hsim (disjoint_shore_inter_sdiff T A B),
      simRect_eval hsim (disjoint_shore_inter_sdiff T B A), cut_crossPiece Q hAB]
  · simp only [pieceSim, Comp.cost_bind, Comp.cost_map]
    have h1 := simRect_cost hsim (T ∩ A) (B \ T)
    have h2 := simRect_cost hsim (T ∩ B) (A \ T)
    omega

/-- The `g`-th group of the side `X` for the group size `b`: the elements whose index in the
enumeration `enum X` lies in `[g b, (g + 1) b)`. The groups depend only on `X` and `b`. -/
def sideGroup (X : Finset W) (b g : ℕ) : Finset W :=
  (univ.filter fun i : Fin X.card => i.val / b = g).map (enum X)

/-- The number `⌈|X| / b⌉` of groups. -/
def numGroups (X : Finset W) (b : ℕ) : ℕ := (X.card + b - 1) / b

omit [Fintype W] [DecidableEq W] in
/-- The groups lie in `X`. -/
theorem sideGroup_subset (X : Finset W) (b g : ℕ) : sideGroup X b g ⊆ X := by
  intro w hw
  obtain ⟨i, -, rfl⟩ := mem_map.mp hw
  exact enum_mem X i

omit [Fintype W] [DecidableEq W] in
/-- A group has at most `b` elements. -/
theorem card_sideGroup_le (X : Finset W) {b : ℕ} (hb : 0 < b) (g : ℕ) :
    (sideGroup X b g).card ≤ b := by
  rw [sideGroup, card_map]
  calc (univ.filter fun i : Fin X.card => i.val / b = g).card ≤ (range b).card := by
        apply card_le_card_of_injOn (fun i => i.val % b)
        · intro i _
          simp only [coe_range, Set.mem_Iio]
          exact Nat.mod_lt _ hb
        · intro i hi j hj hij
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
          apply Fin.ext
          rw [← Nat.div_add_mod i.val b, ← Nat.div_add_mod j.val b, hi, hj]
          simp only at hij
          rw [hij]
    _ = b := card_range b

omit [Fintype W] [DecidableEq W] in
/-- Distinct groups are disjoint. -/
theorem sideGroup_disjoint (X : Finset W) (b : ℕ) {g g' : ℕ} (h : g ≠ g') :
    Disjoint (sideGroup X b g) (sideGroup X b g') := by
  rw [sideGroup, sideGroup, disjoint_map]
  exact disjoint_filter.mpr fun i _ hi hj => h (hi.symm.trans hj)

omit [Fintype W] [DecidableEq W] in
/-- An element lies in at most one group. -/
theorem eq_of_mem_sideGroup {X : Finset W} {b g g' : ℕ} {u : W} (hu : u ∈ sideGroup X b g)
    (hu' : u ∈ sideGroup X b g') : g = g' := by
  by_contra h
  exact disjoint_left.mp (sideGroup_disjoint X b h) hu hu'

omit [Fintype W] [DecidableEq W] in
/-- The groups cover `X`: `|X| ≤ ⌈|X|/b⌉ b`. -/
theorem card_le_numGroups_mul (X : Finset W) {b : ℕ} (hb : 0 < b) :
    X.card ≤ numGroups X b * b := by
  unfold numGroups
  have h1 := Nat.div_add_mod (X.card + b - 1) b
  have h2 := Nat.mod_lt (X.card + b - 1) hb
  rw [Nat.mul_comm]
  omega

omit [Fintype W] [DecidableEq W] in
/-- `⌈|X|/b⌉ b ≤ |X| + b − 1`. -/
theorem numGroups_mul_le (X : Finset W) (b : ℕ) : numGroups X b * b ≤ X.card + b - 1 :=
  Nat.div_mul_le_self _ _

omit [Fintype W] [DecidableEq W] in
/-- Every element of `X` lies in one of the groups `g < ⌈|X|/b⌉`. -/
theorem exists_mem_sideGroup (X : Finset W) {b : ℕ} (hb : 0 < b) {u : W} (hu : u ∈ X) :
    ∃ g < numGroups X b, u ∈ sideGroup X b g := by
  refine ⟨(X.equivFin ⟨u, hu⟩).val / b, ?_, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hb]
    exact lt_of_lt_of_le (X.equivFin ⟨u, hu⟩).isLt (card_le_numGroups_mul X hb)
  · rw [sideGroup, mem_map]
    exact ⟨X.equivFin ⟨u, hu⟩, by simp, enum_equivFin X hu⟩

omit [Fintype W] [DecidableEq W] in
/-- "Joining `X` to `Y`" is symmetric in `X` and `Y`. -/
theorem bipartite_comm {X Y : Finset W}
    (hQ : ∀ u v, Q.w u v ≠ 0 → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)) :
    ∀ u v, Q.w u v ≠ 0 → (u ∈ Y ∧ v ∈ X) ∨ (u ∈ X ∧ v ∈ Y) :=
  fun u v huv => (hQ u v huv).symm

omit [Fintype W] in
/-- **The pieces partition the edges.** If the positive edges of `Q` all join `X` to a disjoint
set `Y`, the pieces `crossPiece Q (sideGroup X b g) Y`, `g < ⌈|X|/b⌉`, sum to `Q`. -/
theorem sum_crossPiece {X Y : Finset W} {b : ℕ} (hb : 0 < b) (hXY : Disjoint X Y)
    (hQ : ∀ u v, Q.w u v ≠ 0 → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)) :
    WeightedGraph.sumGraphs ((range (numGroups X b)).toList.map
      fun g => crossPiece Q (sideGroup X b g) Y) = Q := by
  ext u v
  rw [WeightedGraph.sumGraphs_w, List.map_map]
  change (List.map (fun g => (crossPiece Q (sideGroup X b g) Y).w u v)
    (range (numGroups X b)).toList).sum = Q.w u v
  rw [Finset.sum_map_toList]
  by_cases h0 : Q.w u v = 0
  · rw [h0]
    refine sum_eq_zero fun g _ => ?_
    change (if (u ∈ sideGroup X b g ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ sideGroup X b g) then Q.w u v
      else 0) = 0
    rw [h0, ite_self]
  · rcases hQ u v h0 with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
    · obtain ⟨g₀, hg₀, hu₀⟩ := exists_mem_sideGroup X hb huX
      rw [sum_eq_single g₀]
      · exact ite_eq_left (Or.inl ⟨hu₀, hvY⟩)
      · intro g _ hg
        refine ite_eq_right ?_
        rintro (⟨hu, -⟩ | ⟨huY, -⟩)
        · exact hg (eq_of_mem_sideGroup hu hu₀)
        · exact disjoint_left.mp hXY huX huY
      · intro h
        exact absurd (mem_range.mpr hg₀) h
    · obtain ⟨g₀, hg₀, hv₀⟩ := exists_mem_sideGroup X hb hvX
      rw [sum_eq_single g₀]
      · exact ite_eq_left (Or.inr ⟨huY, hv₀⟩)
      · intro g _ hg
        refine ite_eq_right ?_
        rintro (⟨-, hvY⟩ | ⟨-, hv⟩)
        · exact disjoint_left.mp hXY hvX hvY
        · exact hg (eq_of_mem_sideGroup hv hv₀)
      · intro h
        exact absurd (mem_range.mpr hg₀) h

/-- The run on the piece of the group `g`: `embedProg` on the support `sideGroup X b g ∪ Y`,
padded to `2 b` vertices, with the piece cuts answered by `pieceSim`. -/
def pieceRun (X Y : Finset W) (b : ℕ)
    (P : Comp (Finset (Fin (2 * b))) ℝ (WeightedGraph (Fin (2 * b))))
    (sim : Finset W → Comp I ℝ ℝ) (g : ℕ) : Comp I ℝ (WeightedGraph W) :=
  embedProg (sideGroup X b g ∪ Y) (2 * b) P (pieceSim sim (sideGroup X b g) Y)

/-- **Combinator 2** (the recursive call on `Q_ij`, `i < j`, in the proof of Proposition 14,
`prop:grid`). For a graph `Q` (accessed through `sim`) whose positive edges join `X` to a
disjoint `Y`: cut `X` into the groups `sideGroup X b g`, `g < ⌈|X|/b⌉`, of at most `b` elements,
keep the whole of `Y` in every piece, run `embedProg` on each piece padded to `2 b` vertices
(each piece cut answered by two simulated rectangles of `Q`, `pieceSim`), and sum the outputs.
The program depends only on `X`, `Y`, `b`, `P` and `sim`. -/
def bipartiteProg (X Y : Finset W) (b : ℕ)
    (P : Comp (Finset (Fin (2 * b))) ℝ (WeightedGraph (Fin (2 * b))))
    (sim : Finset W → Comp I ℝ ℝ) : Comp I ℝ (WeightedGraph W) :=
  (Comp.mapList (pieceRun X Y b P sim) (range (numGroups X b)).toList).map
    WeightedGraph.sumGraphs

omit [Fintype W] in
/-- The output of `bipartiteProg` is the sum of the outputs of the pieces (on every oracle). -/
theorem bipartiteProg_eval_eq (X Y : Finset W) (b : ℕ)
    (P : Comp (Finset (Fin (2 * b))) ℝ (WeightedGraph (Fin (2 * b))))
    (sim : Finset W → Comp I ℝ ℝ) (o : I → ℝ) :
    (bipartiteProg X Y b P sim).eval o = WeightedGraph.sumGraphs
      ((range (numGroups X b)).toList.map fun g => (pieceRun X Y b P sim g).eval o) := by
  simp only [bipartiteProg, Comp.eval_map, Comp.eval_mapList]

omit [Fintype W] in
/-- The cost of `bipartiteProg` is the sum of the costs of the pieces (on every oracle). -/
theorem bipartiteProg_cost_eq (X Y : Finset W) (b : ℕ)
    (P : Comp (Finset (Fin (2 * b))) ℝ (WeightedGraph (Fin (2 * b))))
    (sim : Finset W → Comp I ℝ ℝ) (o : I → ℝ) :
    ((bipartiteProg X Y b P sim).cost o : ℝ) =
      ∑ g ∈ range (numGroups X b), ((pieceRun X Y b P sim g).cost o : ℝ) := by
  simp only [bipartiteProg, Comp.cost_map, Comp.cost_mapList, Nat.cast_list_sum, List.map_map]
  exact Finset.sum_map_toList _ _

/-- One piece: on an honest simulator, the piece between a group and `Y` is supported on
`sideGroup X b g ∪ Y`, of at most `2 b` elements, and is simulated with `6 k` queries per cut. -/
theorem piece_spec (hsim : Simulates o Q sim k) {X Y : Finset W} {b : ℕ} (hb : 0 < b)
    (hXY : Disjoint X Y) (hY : Y.card ≤ b) (g : ℕ) :
    Simulates o (crossPiece Q (sideGroup X b g) Y) (pieceSim sim (sideGroup X b g) Y) (6 * k) ∧
      (∀ u v, (crossPiece Q (sideGroup X b g) Y).w u v ≠ 0 →
        u ∈ sideGroup X b g ∪ Y ∧ v ∈ sideGroup X b g ∪ Y) ∧
      (sideGroup X b g ∪ Y).card ≤ 2 * b :=
  ⟨hsim.piece (disjoint_of_subset_left (sideGroup_subset X b g) hXY),
    fun _ _ huv => crossPiece_support Q _ Y huv,
    (card_union_le _ _).trans (by have := card_sideGroup_le X hb g; omega)⟩

/-- **Combinator 2, specification.** Let the positive edges of `Q` join `X` to a disjoint `Y`
with `|Y| ≤ b`, `b ≥ 1`, and let `Q` be accessed through an honest simulator with at most `k`
queries per cut. If `P` returns `G ⪯ H ⪯ β G` and costs at most `κ` on the honest oracle of every
graph on `Fin (2 b)`, then `bipartiteProg X Y b P sim` returns `Q ⪯ H ⪯ β Q` with at most
`⌈|X|/b⌉ · 6 k κ` queries. -/
theorem bipartiteProg_spec (hsim : Simulates o Q sim k) {X Y : Finset W} {b : ℕ} (hb : 0 < b)
    (hXY : Disjoint X Y) (hY : Y.card ≤ b)
    (hQ : ∀ u v, Q.w u v ≠ 0 → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X))
    {P : Comp (Finset (Fin (2 * b))) ℝ (WeightedGraph (Fin (2 * b)))} {β κ : ℝ}
    (happrox : ∀ G : WeightedGraph (Fin (2 * b)), SpectralApprox G (P.eval G.cut) β)
    (hcost : ∀ G : WeightedGraph (Fin (2 * b)), (P.cost G.cut : ℝ) ≤ κ) :
    SpectralApprox Q ((bipartiteProg X Y b P sim).eval o) β ∧
      ((bipartiteProg X Y b P sim).cost o : ℝ) ≤ numGroups X b * (6 * k * κ) := by
  have hpiece : ∀ g : ℕ,
      SpectralApprox (crossPiece Q (sideGroup X b g) Y) ((pieceRun X Y b P sim g).eval o) β ∧
        ((pieceRun X Y b P sim g).cost o : ℝ) ≤ ((6 * k : ℕ) : ℝ) * κ := fun g => by
    obtain ⟨hs, hsupp, hcard⟩ := piece_spec hsim hb hXY hY g
    exact embedProg_spec hs hsupp hcard happrox hcost
  refine ⟨?_, ?_⟩
  · rw [bipartiteProg_eval_eq]
    have hsum := SpectralApprox.sumGraphs_map (range (numGroups X b)).toList
      (F := fun g => crossPiece Q (sideGroup X b g) Y)
      (F' := fun g => (pieceRun X Y b P sim g).eval o) (fun g _ => (hpiece g).1)
    rwa [sum_crossPiece hb hXY hQ] at hsum
  · rw [bipartiteProg_cost_eq]
    calc (∑ g ∈ range (numGroups X b), ((pieceRun X Y b P sim g).cost o : ℝ))
        ≤ (range (numGroups X b)).card • (((6 * k : ℕ) : ℝ) * κ) :=
          sum_le_card_nsmul _ _ _ fun g _ => (hpiece g).2
      _ = numGroups X b * (6 * k * κ) := by
          rw [card_range, nsmul_eq_mul]
          push_cast
          ring

omit [Fintype W] [DecidableEq W] in
/-- A positive weight of a sum of graphs is a positive weight of one of the summands. -/
theorem exists_mem_of_sumGraphs_ne_zero (gs : List (WeightedGraph W)) {u v : W}
    (h : (WeightedGraph.sumGraphs gs).w u v ≠ 0) : ∃ G ∈ gs, G.w u v ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  rw [WeightedGraph.sumGraphs_w]
  exact List.sum_eq_zero fun x hx => by
    obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hx
    exact hc G hG

omit [Fintype W] in
/-- On every oracle, the output of `bipartiteProg` has its edges inside `X ∪ Y`. -/
theorem bipartiteProg_support (X Y : Finset W) (b : ℕ)
    (P : Comp (Finset (Fin (2 * b))) ℝ (WeightedGraph (Fin (2 * b))))
    (sim : Finset W → Comp I ℝ ℝ) (o : I → ℝ) {u v : W}
    (huv : ((bipartiteProg X Y b P sim).eval o).w u v ≠ 0) : u ∈ X ∪ Y ∧ v ∈ X ∪ Y := by
  rw [bipartiteProg_eval_eq] at huv
  obtain ⟨G, hG, hGuv⟩ := exists_mem_of_sumGraphs_ne_zero _ huv
  obtain ⟨g, -, rfl⟩ := List.mem_map.mp hG
  obtain ⟨hu, hv⟩ := embedProg_support _ _ P _ o hGuv
  have hsub : sideGroup X b g ∪ Y ⊆ X ∪ Y :=
    union_subset_union (sideGroup_subset X b g) subset_rfl
  exact ⟨hsub hu, hsub hv⟩

omit [DecidableEq W] in
/-- The positive edges of a sum of graphs are at most the sum of the counts. -/
theorem edgeCount_sumGraphs_le (gs : List (WeightedGraph W)) :
    (WeightedGraph.sumGraphs gs).edgeCount ≤ (gs.map WeightedGraph.edgeCount).sum := by
  induction gs with
  | nil => simp [WeightedGraph.sumGraphs]
  | cons G gs ih =>
      simp only [WeightedGraph.sumGraphs, List.map_cons, List.sum_cons]
      exact (edgeCount_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- On an honest simulator, the output of `bipartiteProg` has at most `⌈|X|/b⌉ E` positive edges
if `P` outputs at most `E` edges on every honest oracle. -/
theorem bipartiteProg_edgeCount (hsim : Simulates o Q sim k) {X Y : Finset W} {b : ℕ}
    (hb : 0 < b) (hXY : Disjoint X Y) (hY : Y.card ≤ b)
    {P : Comp (Finset (Fin (2 * b))) ℝ (WeightedGraph (Fin (2 * b)))} {E : ℕ}
    (hE : ∀ G : WeightedGraph (Fin (2 * b)), (P.eval G.cut).edgeCount ≤ E) :
    ((bipartiteProg X Y b P sim).eval o).edgeCount ≤ numGroups X b * E := by
  rw [bipartiteProg_eval_eq]
  refine (edgeCount_sumGraphs_le _).trans ?_
  rw [List.map_map]
  have hle : ∀ g ∈ (range (numGroups X b)).toList,
      (WeightedGraph.edgeCount ∘ fun g => (pieceRun X Y b P sim g).eval o) g ≤ E := fun g _ => by
    obtain ⟨hs, hsupp, hcard⟩ := piece_spec hsim hb hXY hY g
    exact embedProg_edgeCount hs hsupp hcard hE
  calc _ ≤ ((range (numGroups X b)).toList.map fun _ => E).sum := List.sum_le_sum hle
    _ = numGroups X b * E := by
      rw [List.map_const', List.sum_replicate, length_toList, card_range, smul_eq_mul]

/-- The cost bound of a guarantee on `2 b` vertices, `b ≥ 1`, forces `K / β ≥ 0`. -/
theorem TGuarantee.div_nonneg {b : ℕ} (hb : 0 < b) {β K : ℝ}
    {P : Comp (Finset (Fin (2 * b))) ℝ (WeightedGraph (Fin (2 * b)))}
    (hP : TGuarantee (2 * b) β K P) : 0 ≤ K / β := by
  have hκ := hP.cost_nonneg
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h4 : K * ((2 * b : ℕ) : ℝ) ^ 2 / β = 4 * (b : ℝ) ^ 2 * (K / β) := by push_cast; ring
  rw [h4] at hκ
  exact nonneg_of_mul_nonneg_right hκ (mul_pos (by norm_num) (pow_pos hb' 2))

/-- **Combinator 2 with the guarantee of Definition 6.** If moreover `|X| ≤ M_x` and `P`
satisfies `TGuarantee (2 b) β K P`, then `bipartiteProg X Y b P sim` returns `Q ⪯ H ⪯ β Q` with
at most `24 k K (M_x + b) b / β` queries (since `⌈|X|/b⌉ b ≤ M_x + b`) and at most
`⌈|X|/b⌉ · 36 (2 b − 1)` positive edges. -/
theorem bipartiteProg_tspec (hsim : Simulates o Q sim k) {X Y : Finset W} {b Mx : ℕ}
    (hb : 0 < b) (hXY : Disjoint X Y) (hX : X.card ≤ Mx) (hY : Y.card ≤ b)
    (hQ : ∀ u v, Q.w u v ≠ 0 → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X))
    {P : Comp (Finset (Fin (2 * b))) ℝ (WeightedGraph (Fin (2 * b)))} {β K : ℝ}
    (hP : TGuarantee (2 * b) β K P) :
    SpectralApprox Q ((bipartiteProg X Y b P sim).eval o) β ∧
      ((bipartiteProg X Y b P sim).cost o : ℝ) ≤ 24 * k * K * (Mx + b) * b / β ∧
      ((bipartiteProg X Y b P sim).eval o).edgeCount ≤ numGroups X b * (36 * (2 * b - 1)) := by
  obtain ⟨happ, hcost⟩ := bipartiteProg_spec hsim hb hXY hY hQ (fun G => (hP G).2.1)
    (fun G => (hP G).2.2)
  refine ⟨happ, hcost.trans ?_, bipartiteProg_edgeCount hsim hb hXY hY fun G => (hP G).1⟩
  -- `⌈|X|/b⌉ · 6 k · K (2b)²/β ≤ 24 k K (M_x + b) b / β`
  have hc := hP.div_nonneg hb
  have hNb : (numGroups X b : ℝ) * b ≤ Mx + b := by
    have := numGroups_mul_le X b
    have h2 : numGroups X b * b ≤ Mx + b := by omega
    exact_mod_cast h2
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  calc (numGroups X b : ℝ) * (6 * k * (K * ((2 * b : ℕ) : ℝ) ^ 2 / β))
      = 24 * k * b * (K / β) * ((numGroups X b : ℝ) * b) := by push_cast; ring
    _ ≤ 24 * k * b * (K / β) * (Mx + b) := by
        apply mul_le_mul_of_nonneg_left hNb
        positivity
    _ = 24 * k * K * (Mx + b) * b / β := by ring

/-- **Combinator 2, the cost when `b ≤ M_x`** (the paper's case: the first side is the pool
`C_i` with `M_i ≥ M_j`, cut into groups of the size `M_j` of the second side `C_j`): at most
`48 k K M_x b / β` queries. When `M_x < b`, exchange the roles of `X` and `Y` instead
(`bipartite_comm`). -/
theorem bipartiteProg_cost_le (hsim : Simulates o Q sim k) {X Y : Finset W} {b Mx : ℕ}
    (hb : 0 < b) (hbM : b ≤ Mx) (hXY : Disjoint X Y) (hX : X.card ≤ Mx) (hY : Y.card ≤ b)
    (hQ : ∀ u v, Q.w u v ≠ 0 → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X))
    {P : Comp (Finset (Fin (2 * b))) ℝ (WeightedGraph (Fin (2 * b)))} {β K : ℝ}
    (hP : TGuarantee (2 * b) β K P) :
    ((bipartiteProg X Y b P sim).cost o : ℝ) ≤ 48 * k * K * Mx * b / β := by
  refine (bipartiteProg_tspec hsim hb hXY hX hY hQ hP).2.1.trans ?_
  have hc := hP.div_nonneg hb
  have hbM' : (b : ℝ) ≤ Mx := by exact_mod_cast hbM
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  calc 24 * k * K * (Mx + b) * b / β = 24 * k * b * (K / β) * (Mx + b) := by ring
    _ ≤ 24 * k * b * (K / β) * (2 * Mx) := by
        apply mul_le_mul_of_nonneg_left (by linarith)
        positivity
    _ = 48 * k * K * Mx * b / β := by ring

end Bipartite

/-! ## Combinator 3: exact learning on given pairs -/

section Exact

variable {W : Type} [Fintype W] [DecidableEq W]

/-- The graph of a table of learned weights: `L p` is the learned value of a listed pair `p` and
`none` for the others. The weight of `uv`, `u ≠ v`, is the larger of the values of its two
orientations (`0` for an unlisted orientation), clamped at `0`, so that every table gives a
graph. -/
def learnedGraph (L : W × W → Option ℝ) : WeightedGraph W where
  w u v := if u = v then 0 else max 0 (max ((L (u, v)).getD 0) ((L (v, u)).getD 0))
  symm u v := by
    by_cases h : u = v
    · subst h; rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), max_comm ((L (u, v)).getD 0)]
  nonneg u v := by
    split
    · exact le_rfl
    · exact le_max_left _ _
  diag v := ite_eq_left rfl

/-- **Combinator 3** (exact learning of the graphs `Q_ih` involving the last type, proof of
Proposition 14, `prop:grid`): learn the weight of every listed pair `(a, b) ∈ P` by the rectangle
of the singletons `{a}`, `{b}` (three simulated cuts) and return the graph of the learned weights.
The program depends only on `P` and `sim`. -/
def exactProg {I : Type} (P : Finset (W × W)) (sim : Finset W → Comp I ℝ ℝ) :
    Comp I ℝ (WeightedGraph W) :=
  (Comp.tabulate (fun p : W × W => simRect sim {p.1} {p.2}) P.toList).map learnedGraph

variable {I : Type} {o : I → ℝ} {Q : WeightedGraph W} {sim : Finset W → Comp I ℝ ℝ} {k : ℕ}

/-- A simulated rectangle of two distinct singletons is the weight of the pair. -/
theorem simRect_singleton (hsim : Simulates o Q sim k) {u v : W} (huv : u ≠ v) :
    (simRect sim {u} {v}).eval o = Q.w u v := by
  rw [simRect_eval hsim (disjoint_singleton.mpr huv)]
  simp [WeightedGraph.cross]

/-- **Combinator 3, output.** If every positive edge `uv` of `Q` has `(u, v)` or `(v, u)` in
`P`, then on an honest simulator `exactProg P sim` returns `Q` itself. -/
theorem exactProg_eval (hsim : Simulates o Q sim k) {P : Finset (W × W)}
    (hQ : ∀ u v, Q.w u v ≠ 0 → (u, v) ∈ P ∨ (v, u) ∈ P) : (exactProg P sim).eval o = Q := by
  rw [exactProg, Comp.eval_map]
  ext u v
  change (if u = v then 0 else max 0 (max
    (((Comp.tabulate (fun p : W × W => simRect sim {p.1} {p.2}) P.toList).eval o (u, v)).getD 0)
    (((Comp.tabulate (fun p : W × W => simRect sim {p.1} {p.2}) P.toList).eval o (v, u)).getD 0)))
    = Q.w u v
  by_cases huv : u = v
  · subst huv
    rw [ite_eq_left rfl, Q.diag]
  rw [ite_eq_right huv]
  simp only [Comp.eval_tabulate, mem_toList, simRect_singleton hsim huv,
    simRect_singleton hsim (Ne.symm huv), Q.symm v u]
  have h0 := Q.nonneg u v
  by_cases h1 : (u, v) ∈ P <;> by_cases h2 : (v, u) ∈ P <;>
    simp only [h1, h2, ↓reduceIte, Option.getD_some, Option.getD_none]
  · rw [max_self, max_eq_right h0]
  · rw [max_eq_left h0, max_eq_right h0]
  · rw [max_eq_right h0, max_eq_right h0]
  · have hz : Q.w u v = 0 := by
      by_contra hne
      rcases hQ u v hne with h | h
      · exact h1 h
      · exact h2 h
    rw [hz, max_self, max_self]

/-- **Combinator 3, cost.** `exactProg P sim` makes at most `3 k |P|` queries. -/
theorem exactProg_cost (hsim : Simulates o Q sim k) (P : Finset (W × W)) :
    (exactProg P sim).cost o ≤ 3 * k * P.card := by
  rw [exactProg, Comp.cost_map]
  have h := Comp.cost_tabulate_le o (fun p : W × W => simRect sim {p.1} {p.2}) P.toList
    (c := 3 * k) fun p _ => simRect_cost hsim _ _
  rwa [length_toList] at h

/-- **Combinator 3, specification.** If every positive edge of `Q` is listed in `P` in one
orientation, then on an honest simulator `exactProg P sim` returns `H = Q` (so `Q ⪯ H ⪯ 1 · Q`)
with at most `3 k |P|` queries. -/
theorem exactProg_spec (hsim : Simulates o Q sim k) {P : Finset (W × W)}
    (hQ : ∀ u v, Q.w u v ≠ 0 → (u, v) ∈ P ∨ (v, u) ∈ P) :
    SpectralApprox Q ((exactProg P sim).eval o) 1 ∧
      ((exactProg P sim).cost o : ℝ) ≤ 3 * k * P.card := by
  refine ⟨by rw [exactProg_eval hsim hQ]; exact SpectralApprox.refl Q le_rfl, ?_⟩
  exact_mod_cast exactProg_cost hsim P

omit [Fintype W] in
/-- On every oracle, the positive edges of the output of `exactProg` are listed in `P` in one
orientation. -/
theorem exactProg_support (P : Finset (W × W)) (sim : Finset W → Comp I ℝ ℝ) (o : I → ℝ)
    {u v : W} (huv : ((exactProg P sim).eval o).w u v ≠ 0) : (u, v) ∈ P ∨ (v, u) ∈ P := by
  by_contra hc
  push Not at hc
  apply huv
  rw [exactProg, Comp.eval_map]
  change (if u = v then 0 else max 0 (max
    (((Comp.tabulate (fun p : W × W => simRect sim {p.1} {p.2}) P.toList).eval o (u, v)).getD 0)
    (((Comp.tabulate (fun p : W × W => simRect sim {p.1} {p.2}) P.toList).eval o (v, u)).getD 0)))
    = 0
  simp [Comp.eval_tabulate, hc.1, hc.2]

/-- On every oracle, the output of `exactProg` has at most `|P|` positive edges. -/
theorem exactProg_edgeCount (P : Finset (W × W)) (sim : Finset W → Comp I ℝ ℝ) (o : I → ℝ) :
    ((exactProg P sim).eval o).edgeCount ≤ P.card :=
  edgeCount_le_card_of_cover _ P fun _ _ huv => exactProg_support P sim o huv

omit [Fintype W] [DecidableEq W] in
/-- The pairs of `S × S` cover the edges of a graph supported on `S`. -/
theorem pairs_of_support {Q : WeightedGraph W} {S : Finset W}
    (hQ : ∀ u v, Q.w u v ≠ 0 → u ∈ S ∧ v ∈ S) (u v : W) (huv : Q.w u v ≠ 0) :
    (u, v) ∈ S ×ˢ S ∨ (v, u) ∈ S ×ˢ S :=
  Or.inl (mem_product.mpr (hQ u v huv))

omit [Fintype W] [DecidableEq W] in
/-- The pairs of `X × Y` cover, in one orientation, the edges of a graph whose edges join `X`
to `Y`. -/
theorem pairs_of_bipartite {Q : WeightedGraph W} {X Y : Finset W}
    (hQ : ∀ u v, Q.w u v ≠ 0 → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)) (u v : W) (huv : Q.w u v ≠ 0) :
    (u, v) ∈ X ×ˢ Y ∨ (v, u) ∈ X ×ˢ Y := by
  rcases hQ u v huv with h | h
  · exact Or.inl (mem_product.mpr h)
  · exact Or.inr (mem_product.mpr ⟨h.2, h.1⟩)

end Exact

/-! ## The middle graphs of Lemma 11

The hypotheses of the combinators for the middle graphs `Q_ij` of Lemma 11 (`lem:middle`):
the simulators `midDiagQuery`, `midOffQuery` (with the cached degrees `d = d^{ij}`), and the
supports: `Q_ii` lies on the pool `C_i` (`midDiag_support`, already in the form used by
`embedProg_spec`; `pairs_of_support` gives the pairs `C_i × C_i` for `exactProg`), and `Q_ij`,
`i < j`, joins the left copy `inl '' C_i` to the right copy `inr '' C_j` (`midOff_bipartite`,
used by `bipartiteProg_spec`; `pairs_of_bipartite` gives the pairs `inl '' C_i × inr '' C_j`,
"only the pairs across the two copies", for `exactProg`). -/

section Middle

open Routing

variable {V : Type} [Fintype V] [DecidableEq V] {G : WeightedGraph V} {D : RouteData V}
  {ℓ : ℕ → ℝ}

/-- Lemma 11 for `Q_ii`, `1 ≤ i`: `midDiagQuery` simulates `Q_ii` on `G.cut` with at most
`6 ⌊log₂(2r)⌋²` queries per cut. -/
theorem simulates_midDiag (hD : D.Valid G ℓ) {i : ℕ} (hi : 1 ≤ i) {d : V → ℝ}
    (hd : ∀ v, d v = pairDeg G D i i v) :
    Simulates G.cut (midDiag G D i) (midDiagQuery D d i) (6 * Nat.log 2 (2 * D.r) ^ 2) :=
  ⟨fun T => (midDiagQuery_spec hD hi hd T).1, fun T => (midDiagQuery_spec hD hi hd T).2.1⟩

/-- Lemma 11 for `Q_ii` of a point-mass type (`1 ≤ i < h`): six queries per cut. -/
theorem simulates_midDiag_point (hD : D.Valid G ℓ) {i : ℕ} (hi : 1 ≤ i) (hih : i < D.h)
    {d : V → ℝ} (hd : ∀ v, d v = pairDeg G D i i v) :
    Simulates G.cut (midDiag G D i) (midDiagQuery D d i) 6 :=
  ⟨fun T => (midDiagQuery_spec hD hi hd T).1,
    fun T => ((midDiagQuery_spec hD hi hd T).2.2 hih).le⟩

/-- Lemma 11 for `Q_ij`, `1 ≤ i < j`: `midOffQuery` simulates `Q_ij` on `G.cut` with at most
`6 ⌊log₂(2r)⌋²` queries per cut. -/
theorem simulates_midOff (hD : D.Valid G ℓ) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) {d : V → ℝ}
    (hd : ∀ v, d v = pairDeg G D i j v) :
    Simulates G.cut (midOff G D i j) (midOffQuery D d i j) (6 * Nat.log 2 (2 * D.r) ^ 2) :=
  ⟨fun T => (midOffQuery_spec hD hi hij hd T).1,
    fun T => (midOffQuery_spec hD hi hij hd T).2.1⟩

/-- Lemma 11 for `Q_ij` of two point-mass types (`1 ≤ i < j < h`): six queries per cut. -/
theorem simulates_midOff_point (hD : D.Valid G ℓ) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hjh : j < D.h) {d : V → ℝ} (hd : ∀ v, d v = pairDeg G D i j v) :
    Simulates G.cut (midOff G D i j) (midOffQuery D d i j) 6 :=
  ⟨fun T => (midOffQuery_spec hD hi hij hd T).1,
    fun T => ((midOffQuery_spec hD hi hij hd T).2.2 hjh).le⟩

/-- Lemma 11 for `Q_ii` when every vertex of type `i` has a point-mass distribution in the
learned routing data (`midDiagQuery_cost_point`): six queries per cut. -/
theorem simulates_midDiag_pointMass (hD : D.Valid G ℓ) {i : ℕ} (hi : 1 ≤ i) {d : V → ℝ}
    (hd : ∀ v, d v = pairDeg G D i i v)
    (hp : ∀ v, D.type v = i → ∃ a, ∀ b, D.p v b = if b = a then 1 else 0) :
    Simulates G.cut (midDiag G D i) (midDiagQuery D d i) 6 :=
  ⟨fun T => (midDiagQuery_spec hD hi hd T).1,
    fun T => (midDiagQuery_cost_point D d hp T G.cut).le⟩

/-- Lemma 11 for `Q_ij`, `1 ≤ i < j`, when every vertex of type `i` or `j` has a point-mass
distribution in the learned routing data (`midOffQuery_cost_point`): six queries per cut. -/
theorem simulates_midOff_pointMass (hD : D.Valid G ℓ) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    {d : V → ℝ} (hd : ∀ v, d v = pairDeg G D i j v)
    (hp : ∀ v, (D.type v = i ∨ D.type v = j) → ∃ a, ∀ b, D.p v b = if b = a then 1 else 0) :
    Simulates G.cut (midOff G D i j) (midOffQuery D d i j) 6 :=
  ⟨fun T => (midOffQuery_spec hD hi hij hd T).1,
    fun T => (midOffQuery_cost_point D d hp T G.cut).le⟩

omit [Fintype V] [DecidableEq V] in
/-- The two copies are disjoint. -/
theorem disjoint_inl_inr (A B : Finset V) :
    Disjoint (A.map Function.Embedding.inl) (B.map Function.Embedding.inr) := by
  rw [disjoint_left]
  intro x hx hy
  obtain ⟨a, -, rfl⟩ := mem_map.mp hx
  obtain ⟨b, -, hb⟩ := mem_map.mp hy
  exact Sum.inr_ne_inl hb

omit [DecidableEq V] in
/-- `Q_ij`, `1 ≤ i, j`, joins the left copy `inl '' C_i` to the right copy `inr '' C_j`. -/
theorem midOff_bipartite (hD : D.Valid G ℓ) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (u v : V ⊕ V)
    (h : (midOff G D i j).w u v ≠ 0) :
    (u ∈ (D.pool i).map Function.Embedding.inl ∧ v ∈ (D.pool j).map Function.Embedding.inr) ∨
      (u ∈ (D.pool j).map Function.Embedding.inr ∧ v ∈ (D.pool i).map Function.Embedding.inl) := by
  rcases u with a | b <;> rcases v with a' | b'
  · exact absurd rfl h
  · obtain ⟨ha, hb⟩ := midOff_support hD hi hj h
    exact Or.inl ⟨mem_map_of_mem _ ha, mem_map_of_mem _ hb⟩
  · rw [(midOff G D i j).symm] at h
    obtain ⟨ha, hb⟩ := midOff_support hD hi hj h
    exact Or.inr ⟨mem_map_of_mem _ hb, mem_map_of_mem _ ha⟩
  · exact absurd rfl h

end Middle

end

end CutQueryComplexity.DeterministicSparsifier.Rec
