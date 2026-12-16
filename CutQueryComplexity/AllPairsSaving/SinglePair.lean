import CutQueryComplexity.AllPairsSaving.Shave
import CutQueryComplexity.AllPairs.Representation
import CutQueryComplexity.InterblockDecode.Decode

/-! # The deterministic single-pair program ([LS] Theorem 1, one pair)

Milestone M4 of `docs/RANDOMIZED_GOMORY_HU_PLAN.md`, steps 1–5. Write `n = |V|`, `L = log 2n`.

Parameters (`pairEps`, `pairT`, `pairM`, `pairBeta`): accuracy `ε = 1/(L² + 4)`, threshold
`t₀ = ⌈√n / L⌉`, remaining-edge bound `M = ⌈72 ε n² / t₀ + 4 t₀ n⌉` and family log-size
`β = 14 (n^{3/2} + M L)`.

`pairTree H s t` is one public deterministic tree, built from an explicit graph `H`:

1. offline: `sel = refineSel (nearMin H s t ε) t₀`, the selected near-minimum `H`-shores, and the old
   blocks `key sel` (`NearMin.lean`);
2. `checkedStats (key sel)` measures every degree and every degree out of the old block (`3n`
   queries) and checks each vertex's counts separately (natural numbers within capacity bounds),
   with the public default `0, 0` if one check fails;
3. `refineMap` shaves the old blocks from the validated statistics;
4. `decoder` (M2) learns the refined interblock graph against the M3 family
   `graphFamily (key sel) q M` with log-size bound `β`;
5. offline: the minimum `s`–`t` shore of the explicit block star `publicStar q R d`, restricted to
   `V`.

`pairTree_correct`: if `G` is simple and `(1 − ε) c_G ≤ c_H ≤ (1 + ε) c_G` (no support condition),
the output is `some S` with `S` a minimum `s`–`t` shore of `G`. The chosen minimum shore
`S* = terminalShore G s t` (any minimum shore would do) is near-minimum, so the old blocks are fine
for it; after shaving every refined block has a side of at most one vertex on `S*` (`thin`); such a shore lifts to the star at equal cost
(`star_cut_thinLift`), and every star shore costs at least its restriction (`star_cut_dominates`).
The interblock graph is in the family by `residual_mem_graphFamily`, with the bound on `∑ (c_G(S) −
k)` from `cut_le_of_mem_nearMin`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CutQueryComplexity.AllPairsSaving

open Finset WeightedGraph AllPairsAudit InterblockDecode CanonicalST.Augmentation
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {B : Type} [Fintype B] [DecidableEq B]

/-! ## Thin shores lift to the block star -/

/-- The lift of a shore that is thin on the blocks: a proxy is inside when at least two vertices of
its block are. -/
def thinLift (q : V → B) (S : Finset V) : Finset (V ⊕ B) :=
  S.disjSum (univ.filter fun b => 1 < (fiber q b ∩ S).card)

@[simp] theorem mem_thinLift_inl (q : V → B) (S : Finset V) (u : V) :
    Sum.inl u ∈ thinLift q S ↔ u ∈ S := by simp [thinLift]

@[simp] theorem mem_thinLift_inr (q : V → B) (S : Finset V) (b : B) :
    Sum.inr b ∈ thinLift q S ↔ 1 < (fiber q b ∩ S).card := by simp [thinLift]

/-- **Thin lift** ([LS] p. 4): if every block has a side of at most one vertex on `S`, the lift
costs exactly `c_G(S)` in the block star. -/
theorem star_cut_thinLift (G : WeightedGraph V) (q : V → B) {S : Finset V}
    (hthin : ∀ b, (fiber q b ∩ S).card ≤ 1 ∨ (fiber q b \ S).card ≤ 1) :
    (star G q).cut (thinLift q S) = G.cut S := by
  have he : 2 * (star G q).cut (thinLift q S) = 2 * G.cut S := by
    rw [star_cut_energy, two_cut_eq_energy]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    by_cases huv : u = v
    · subst huv
      simp [G.diag]
    by_cases hq : q u = q v
    · rw [ite_eq_left hq]
      congr 1
      have hu' : u ∈ fiber q (q u) := by simp
      have hv' : v ∈ fiber q (q u) := by simp [hq]
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
      · have h2 : 1 < (fiber q (q u) ∩ S).card :=
          one_lt_card.mpr ⟨u, mem_inter.mpr ⟨hu', hu⟩, v, mem_inter.mpr ⟨hv', hv⟩, huv⟩
        simp [separated, hu, hv, h2]
      · by_cases hP : 1 < (fiber q (q u) ∩ S).card <;> simp [separated, hu, hv, hP]
      · by_cases hP : 1 < (fiber q (q u) ∩ S).card <;> simp [separated, hu, hv, hP]
      · have h2 : 1 < (fiber q (q u) \ S).card :=
          one_lt_card.mpr ⟨u, mem_sdiff.mpr ⟨hu', hu⟩, v, mem_sdiff.mpr ⟨hv', hv⟩, huv⟩
        have h1 : ¬1 < (fiber q (q u) ∩ S).card := by
          rcases hthin (q u) with h | h <;> omega
        simp [separated, hu, hv, h1]
    · rw [ite_eq_right hq]
      simp [separated]
  linarith

/-- **The star's minimum is a minimum cut** when some minimum shore is thin on the blocks. -/
theorem star_min_of_thin {G : WeightedGraph V} {s t : V} (hst : s ≠ t) (q : V → B)
    {S : Finset V} (hS : IsSTMinCut G s t S)
    (hthin : ∀ b, (fiber q b ∩ S).card ≤ 1 ∨ (fiber q b \ S).card ≤ 1) :
    IsSTMinCut G s t (originalShore (terminalShore (star G q) (Sum.inl s) (Sum.inl t))) := by
  have hst' : (Sum.inl s : V ⊕ B) ≠ Sum.inl t := fun h => hst (Sum.inl_injective h)
  have hA := terminalShore_spec (star G q) hst'
  refine ⟨(mem_originalShore _ _).mpr hA.1,
    fun h => hA.2.1 ((mem_originalShore _ _).mp h), fun T hs ht => ?_⟩
  calc G.cut (originalShore (terminalShore (star G q) (Sum.inl s) (Sum.inl t)))
      ≤ (star G q).cut (terminalShore (star G q) (Sum.inl s) (Sum.inl t)) :=
        star_cut_dominates G q _
    _ ≤ (star G q).cut (thinLift q S) :=
        hA.2.2 _ ((mem_thinLift_inl q S s).mpr hS.1)
          (fun h => hS.2.1 ((mem_thinLift_inl q S t).mp h))
    _ = G.cut S := star_cut_thinLift G q hthin
    _ ≤ G.cut T := hS.2.2 T hs ht

/-! ## Parameters -/

/-- `L = log 2n`. -/
def pairLog (n : ℕ) : ℝ := Real.log (2 * n)

/-- The sparsifier accuracy `ε = 1 / (L² + 4)`. -/
def pairEps (n : ℕ) : ℝ := 1 / (pairLog n ^ 2 + 4)

/-- The refinement threshold `t₀ = ⌈√n / L⌉`. -/
def pairT (n : ℕ) : ℕ := ⌈Real.sqrt n / pairLog n⌉₊

/-- The bound on the remaining edges, `M = ⌈72 ε n² / t₀ + 4 t₀ n⌉`. -/
def pairM (n : ℕ) : ℕ := ⌈72 * pairEps n * (n : ℝ) ^ 2 / pairT n + 4 * pairT n * n⌉₊

/-- The log-size bound of the candidate family, `β = 14 (n^{3/2} + M L)`. -/
def pairBeta (n : ℕ) : ℝ := 14 * ((n : ℝ) ^ (3 / 2 : ℝ) + pairM n * pairLog n)

theorem pairLog_pos {n : ℕ} (hn : 1 ≤ n) : 0 < pairLog n := by
  unfold pairLog
  apply Real.log_pos
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem pairEps_pos (n : ℕ) : 0 < pairEps n := by
  unfold pairEps
  positivity

theorem pairEps_le (n : ℕ) : pairEps n ≤ 1 / 4 := by
  unfold pairEps
  apply one_div_le_one_div_of_le (by norm_num)
  nlinarith [sq_nonneg (pairLog n)]

theorem one_le_pairT {n : ℕ} (hn : 1 ≤ n) : 1 ≤ pairT n := by
  unfold pairT
  apply Nat.one_le_iff_ne_zero.mpr
  intro h
  rw [Nat.ceil_eq_zero] at h
  have h1 : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have h2 := div_pos h1 (pairLog_pos hn)
  linarith

/-! ## The program -/

/-- The selected near-minimum shores of `H`. -/
def pairSel (H : WeightedGraph V) (s t : V) : Finset (Finset V) :=
  refineSel (nearMin H s t (pairEps (Fintype.card V))) (pairT (Fintype.card V))

/-- The budget of the decoder of M2 at log-size bound `b`. -/
def decBudget (V : Type) [Fintype V] (b : ℝ) : ℕ :=
  Fintype.card (TestIdx V (rounds (Fintype.card V) b)) * 3 + Fintype.card (V ⊕ V) * 3

/-- The public budget of the single-pair program. Irreducible; its value is `pairBudget_eq`. -/
@[irreducible] def pairBudget (V : Type) [Fintype V] : ℕ :=
  3 * Fintype.card V + decBudget V (pairBeta (Fintype.card V))

theorem pairBudget_eq (V : Type) [Fintype V] :
    pairBudget V = 3 * Fintype.card V + decBudget V (pairBeta (Fintype.card V)) := by
  unfold pairBudget; rfl

/-- The offline answer: the minimum `s`–`t` shore of the explicit block star, on `V`. -/
def pairAnswer (p : V → Finset (Finset V)) (de : (V → ℝ) × (V → ℝ)) (s t : V)
    (R : WeightedGraph V) : Finset V :=
  originalShore (terminalShore
    (AllPairs.publicStar (refineMap p de.1 de.2 (pairT (Fintype.card V))) R de.1)
    (Sum.inl s) (Sum.inl t))

/-- **The deterministic single-pair program** built from an explicit graph `H`. -/
def pairTree (H : WeightedGraph V) (s t : V) :
    DTree (Finset V) ℝ (Option (Finset V)) (pairBudget V) :=
  ((checkedStats (key (pairSel H s t))).bind fun de =>
    (decoder (refineMap (key (pairSel H s t)) de.1 de.2 (pairT (Fintype.card V)))
      (graphFamily (key (pairSel H s t))
        (refineMap (key (pairSel H s t)) de.1 de.2 (pairT (Fintype.card V)))
        (pairM (Fintype.card V)))
      (pairBeta (Fintype.card V))).map
      (Option.map (pairAnswer (key (pairSel H s t)) de s t))).cast
        (by rw [pairBudget_eq]; rfl)

/-- The program on an arbitrary oracle: the validated statistics drive the rest. -/
theorem pairTree_eval_read (H : WeightedGraph V) (s t : V) (read : Finset V → ℝ) :
    (pairTree H s t).eval read =
      ((decoder (refineMap (key (pairSel H s t))
          (guardStats (key (pairSel H s t)) ((stats (key (pairSel H s t))).eval read)).1
          (guardStats (key (pairSel H s t)) ((stats (key (pairSel H s t))).eval read)).2
          (pairT (Fintype.card V)))
        (graphFamily (key (pairSel H s t)) (refineMap (key (pairSel H s t))
          (guardStats (key (pairSel H s t)) ((stats (key (pairSel H s t))).eval read)).1
          (guardStats (key (pairSel H s t)) ((stats (key (pairSel H s t))).eval read)).2
          (pairT (Fintype.card V))) (pairM (Fintype.card V)))
        (pairBeta (Fintype.card V))).eval read).map
        (pairAnswer (key (pairSel H s t))
          (guardStats (key (pairSel H s t)) ((stats (key (pairSel H s t))).eval read)) s t) := by
  rw [pairTree, DTree.eval_cast, DTree.eval_bind, checkedStats_eval_read, DTree.eval_map]

/-- The program on a simple graph: the true statistics, so the shaved map `shaveMap`. -/
theorem pairTree_eval {G : WeightedGraph V} (hG : Unweighted G) (H : WeightedGraph V) (s t : V) :
    (pairTree H s t).eval G.cut =
      ((decoder (shaveMap G (key (pairSel H s t)) (pairT (Fintype.card V)))
        (graphFamily (key (pairSel H s t)) (shaveMap G (key (pairSel H s t))
          (pairT (Fintype.card V))) (pairM (Fintype.card V)))
        (pairBeta (Fintype.card V))).eval G.cut).map
        (pairAnswer (key (pairSel H s t))
          (G.degree, fun v => incident G v (fiber (key (pairSel H s t))
            (key (pairSel H s t) v))ᶜ) s t) := by
  rw [pairTree, DTree.eval_cast, DTree.eval_bind, checkedStats_eval _ hG, DTree.eval_map]
  rfl

/-- In a simple graph the minimum `s`–`t` cut value is at most `n`. -/
theorem terminalValue_le_card {G : WeightedGraph V} (hG : Unweighted G) {s t : V} (hst : s ≠ t) :
    terminalValue G s t ≤ Fintype.card V := by
  have h1 := terminalValue_le_cut G hst (mem_singleton_self s)
    (fun h => hst (mem_singleton.mp h).symm)
  rw [G.cut_singleton] at h1
  have h2 : G.degree s = incident G s univ := rfl
  have h3 := AllPairs.incident_le_card hG s univ
  rw [card_univ] at h3
  linarith

/-- **Correctness of the single-pair program**: on every simple graph with at least two vertices,
given a `(1 ± ε)` cut sparsifier `H`, the output is a minimum `s`–`t` shore. -/
theorem pairTree_correct (hn : 2 ≤ Fintype.card V) (H : WeightedGraph V) {s t : V} (hst : s ≠ t)
    {G : WeightedGraph V} (hG : Unweighted G)
    (hH : ∀ S : Finset V, (1 - pairEps (Fintype.card V)) * G.cut S ≤ H.cut S ∧
      H.cut S ≤ (1 + pairEps (Fintype.card V)) * G.cut S) :
    ∃ S, (pairTree H s t).eval G.cut = some S ∧ IsSTMinCut G s t S := by
  set n := Fintype.card V with hn_def
  have hn1 : 1 ≤ n := by omega
  set ε := pairEps n with hε_def
  set t₀ := pairT n with ht₀
  set sel := pairSel H s t with hsel_def
  set p := key sel with hp_def
  set q := shaveMap G p t₀ with hq_def
  have hε0 : 0 < ε := pairEps_pos n
  have hε4 : ε ≤ 1 / 4 := pairEps_le n
  have ht₀1 : 1 ≤ t₀ := one_le_pairT hn1
  obtain ⟨hsub, hcard, hfine⟩ := refineSel_spec (nearMin H s t ε) ht₀1
  -- a chosen minimum shore and a unit flow
  have hS := terminalShore_spec G hst
  obtain ⟨k, f, hf, hk⟩ := exists_unitFlow hG hst
  have hkn : k ≤ n := by
    have := terminalValue_le_card hG hst
    rw [← hk] at this
    exact_mod_cast this
  have hsel : ∀ S ∈ sel, s ∈ S ∧ t ∉ S := fun S hS' => by
    obtain ⟨h1, h2, -⟩ := mem_nearMin.mp (hsub hS')
    exact ⟨h1, h2⟩
  -- the remaining-edge bound
  have hM : 9 * ∑ S ∈ sel, (G.cut S - k) + 4 * t₀ * n ≤ pairM n := by
    have hterm : ∀ S ∈ sel, G.cut S - k ≤ 8 * ε * n := by
      intro S hS'
      have h1 := cut_le_of_mem_nearMin hε0.le hε4 hH (hsub hS') hS
      have h2 : G.cut (terminalShore G s t) = k := hk.symm
      have h3 : (k : ℝ) ≤ n := by exact_mod_cast hkn
      rw [h2] at h1
      nlinarith
    have hsum : ∑ S ∈ sel, (G.cut S - k) ≤ sel.card * (8 * ε * n) := by
      calc ∑ S ∈ sel, (G.cut S - k) ≤ ∑ _S ∈ sel, 8 * ε * (n : ℝ) := sum_le_sum hterm
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    have ht₀R : (0 : ℝ) < t₀ := by exact_mod_cast ht₀1
    have hcardR : (sel.card : ℝ) * t₀ ≤ n := by exact_mod_cast hcard
    have hsel_le : (sel.card : ℝ) ≤ n / t₀ := by rw [le_div_iff₀ ht₀R]; exact hcardR
    have hmain : 9 * ∑ S ∈ sel, (G.cut S - k) ≤ 72 * ε * (n : ℝ) ^ 2 / t₀ := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h8 : 0 ≤ 8 * ε * (n : ℝ) := by positivity
      calc 9 * ∑ S ∈ sel, (G.cut S - k) ≤ 9 * (sel.card * (8 * ε * n)) := by linarith
        _ ≤ 9 * ((n / t₀) * (8 * ε * n)) := by gcongr
        _ = 72 * ε * (n : ℝ) ^ 2 / t₀ := by field_simp; ring
    calc 9 * ∑ S ∈ sel, (G.cut S - k) + 4 * t₀ * n
        ≤ 72 * ε * (n : ℝ) ^ 2 / t₀ + 4 * t₀ * n := by linarith
      _ ≤ pairM n := Nat.le_ceil _
  -- the interblock graph is in the family, and the decoder returns it
  have hmem := residual_mem_graphFamily hG hf hst hkn sel hsel t₀ (pairM n) hM
  have hspec := graphFamily_spec p q (pairM n) hn1
  have hdec := (decoder_spec q (graphFamily p q (pairM n)) (pairBeta n) hn hspec.1 hspec.2.1 G
    hG).2 hmem
  -- thinness of the chosen minimum shore
  have hfine' : ∀ b : Finset (Finset V), (fiber p b ∩ terminalShore G s t).card ≤ t₀ ∨
      (fiber p b \ terminalShore G s t).card ≤ t₀ := by
    intro b
    have := hfine _ (mem_nearMin_of_min hε0.le (by linarith) hH hS) b
    rwa [blockOf_eq_fiber] at this
  have hthin := thin hG hS p t₀ hfine'
  refine ⟨_, ?_, star_min_of_thin hst q hS hthin⟩
  rw [pairTree_eval hG, hdec, Option.map_some]
  simp only [pairAnswer]
  rw [show refineMap (key (pairSel H s t)) G.degree
      (fun v => incident G v (fiber (key (pairSel H s t)) (key (pairSel H s t) v))ᶜ)
      (pairT (Fintype.card V)) = q from rfl, AllPairs.publicStar_correct]

end

end CutQueryComplexity.AllPairsSaving
