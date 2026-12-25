import CutQueryComplexity.DirectedCertificate.Completion.Terminal
import CutQueryComplexity.Discovery.ResidualPreparation
import CutQueryComplexity.Model.Prog
import CutQueryComplexity.Model.Reduction

set_option autoImplicit false

/-! # Directed-to-undirected terminal cut transfer with public imbalances -/

namespace CutQueryComplexity.Cut48.TerminalSymmetrization

open Finset DirectedCertificate DirectedCertificate.Completion

variable {V : Type} [DecidableEq V] [Fintype V]

private theorem cut_star_of_mem (r : V) (f : V → ℝ) (S : Finset V) (hr : r ∈ S) :
    (Discovery.star r f).cut S = ∑ v ∈ Sᶜ, max 0 (f v) := by
  unfold WeightedGraph.cut
  rw [sum_eq_single_of_mem r hr]
  · refine sum_congr rfl fun v hv => ?_
    have hne : v ≠ r := fun h => (mem_compl.mp hv) (h ▸ hr)
    simp [Discovery.star_w, hne]
  · intro u hu hne
    exact sum_eq_zero fun v hv => by
      have hne' : v ≠ r := fun h => (mem_compl.mp hv) (h ▸ hr)
      simp [Discovery.star_w, hne, hne']

private theorem cut_star_of_not_mem (r : V) (f : V → ℝ) (S : Finset V) (hr : r ∉ S) :
    (Discovery.star r f).cut S = ∑ v ∈ S, max 0 (f v) := by
  simpa only [WeightedGraph.cut_compl, compl_compl] using
    (cut_star_of_mem r f Sᶜ (mem_compl.mpr hr))

/-- The imbalances of the two terminals are not needed in the added stars. -/
def interior (G : WeightedDiGraph V) (s t : V) (v : V) : ℝ :=
  if v = s ∨ v = t then 0 else G.imbalance v

/-- An ordinary nonnegative undirected graph on the same vertices. -/
noncomputable def auxiliary (G : WeightedDiGraph V) (s t : V) : WeightedGraph V :=
  (G.sym.add (Discovery.star t (interior G s t))).add
    (Discovery.star s (fun v => -interior G s t v))

/-- Offset independent of the chosen terminal shore. -/
noncomputable def offset (G : WeightedDiGraph V) (s t : V) : ℝ :=
  (∑ v, max 0 (-interior G s t v)) - G.imbalance s

theorem terminal_cut_eq (G : WeightedDiGraph V) (s t : V)
    {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    (auxiliary G s t).cut S = 2 * G.out S + offset G s t := by
  have hb : ∑ v ∈ S, interior G s t v = (∑ v ∈ S, G.imbalance v) - G.imbalance s := by
    rw [← sum_erase_add S (interior G s t) hs, ← sum_erase_add S G.imbalance hs]
    have he :
        (∑ v ∈ S.erase s, interior G s t v) = ∑ v ∈ S.erase s, G.imbalance v := by
      refine sum_congr rfl fun v hv => ?_
      have hvt : v ≠ t := fun h => ht (h ▸ mem_of_mem_erase hv)
      simp [interior, ne_of_mem_erase hv, hvt]
    rw [he]
    simp [interior]
  have harm (v : V) :
      max 0 (interior G s t v) = interior G s t v + max 0 (-interior G s t v) := by
    rcases le_total 0 (interior G s t v) with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), add_zero]
    · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), add_neg_cancel]
  unfold auxiliary offset
  rw [WeightedGraph.cut_add, WeightedGraph.cut_add, cut_star_of_not_mem _ _ _ ht,
    cut_star_of_mem _ _ _ hs]
  simp only [harm, sum_add_distrib]
  have hsum := sum_add_sum_compl S (fun v => max 0 (-interior G s t v))
  have hout := G.two_mul_out S
  linarith

theorem minCut_iff (G : WeightedDiGraph V) (s t : V) (S : Finset V) :
    IsSTMinCut (auxiliary G s t) s t S ↔ IsTerminalMinCut G s t S := by
  constructor
  · rintro ⟨hs, ht, h⟩
    refine ⟨hs, ht, fun T hs' ht' => ?_⟩
    have hh := h T hs' ht'
    rw [terminal_cut_eq G s t hs ht, terminal_cut_eq G s t hs' ht'] at hh
    linarith
  · rintro ⟨hs, ht, h⟩
    refine ⟨hs, ht, fun T hs' ht' => ?_⟩
    rw [terminal_cut_eq G s t hs ht, terminal_cut_eq G s t hs' ht']
    have hh := h T hs' ht'
    linarith

/-- Public imbalance suffices to simulate every auxiliary cut, not merely
terminal cuts. The two queried shores are complements. -/
noncomputable def simulate (b : V → ℝ) (s t : V) (S : Finset V) :
    DTree (Finset V) ℝ ℝ 2 :=
  DTree.query S fun c => DTree.query Sᶜ fun d =>
    DTree.pure (c + d +
      (Discovery.star t (fun v => if v = s ∨ v = t then 0 else b v)).cut S +
      (Discovery.star s (fun v => -(if v = s ∨ v = t then 0 else b v))).cut S)

theorem simulate_correct (G : WeightedDiGraph V) (s t : V) (S : Finset V) :
    (simulate G.imbalance s t S).eval G.out = (auxiliary G s t).cut S := by
  simp [simulate, auxiliary, interior, G.sym_cut]
  congr 2

/-- Two original calls per listed vertex, producing the full imbalance array
when the list covers the vertex set. -/
def learnImbalance : List V → Prog (Finset V) ℝ (V → ℝ)
  | [] => .pure (fun _ => 0)
  | v :: vs =>
      (Prog.ask {v}).bind fun a =>
        (Prog.ask ({v}ᶜ)).bind fun b =>
          (learnImbalance vs).map fun acc w => if w = v then a - b else acc w

theorem learnImbalance_cost (read : Finset V → ℝ) (vs : List V) :
    (learnImbalance vs).cost read = 2 * vs.length := by
  induction vs with
  | nil => simp [learnImbalance]
  | cons v vs ih => simp [learnImbalance, ih]; omega

theorem learnImbalance_correct (G : WeightedDiGraph V) (vs : List V) (w : V)
    (hw : w ∈ vs) : (learnImbalance vs).eval G.out w = G.imbalance w := by
  induction vs with
  | nil => simp at hw
  | cons v vs ih =>
      by_cases he : w = v
      · subst w
        simp [learnImbalance, WeightedDiGraph.out_singleton,
          WeightedDiGraph.out_compl_singleton, WeightedDiGraph.imbalance]
      · simp only [learnImbalance, Prog.eval_bind, Prog.eval_ask, Prog.eval_map, ite_eq_right he]
        exact ih (List.mem_cons.mp hw |>.resolve_left he)

noncomputable def imbalanceTree : DTree (Finset V) ℝ (V → ℝ) (2 * Fintype.card V) :=
  ((learnImbalance (univ : Finset V).toList).toDTree _).map fun b => b.getD (fun _ => 0)

theorem imbalanceTree_correct (G : WeightedDiGraph V) :
    (imbalanceTree (V := V)).eval G.out = G.imbalance := by
  rw [imbalanceTree, DTree.eval_map, Prog.toDTree_eval]
  · funext w
    exact learnImbalance_correct G _ w (by simp)
  · simp [learnImbalance_cost]

/-- A native deterministic reduction: pay 2n original probes to acquire the
imbalance and two probes for each subsequent undirected black-box query. -/
noncomputable def compile {q : ℕ} (s t : V)
    (T : DTree (Finset V) ℝ (Finset V) q) :
    DTree (Finset V) ℝ (Finset V) (2 * Fintype.card V + q * 2) :=
  imbalanceTree.bind fun b => T.substitute (simulate b s t)

theorem compile_solves {q : ℕ} (s t : V)
    (T : DTree (Finset V) ℝ (Finset V) q)
    (solves : T.Solves (fun H : WeightedGraph V => H.cut)
      (fun H S => IsSTMinCut H s t S)) :
    (compile s t T).Solves (fun G : WeightedDiGraph V => G.out)
      (fun G S => IsTerminalMinCut G s t S) := by
  intro G
  rw [compile, DTree.eval_bind, imbalanceTree_correct, DTree.eval_substitute]
  simp only [simulate_correct]
  exact (minCut_iff G s t _).mp (solves (auxiliary G s t))

#print axioms compile_solves

#print axioms minCut_iff
#print axioms simulate_correct
end CutQueryComplexity.Cut48.TerminalSymmetrization
