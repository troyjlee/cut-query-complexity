import CutQueryComplexity.Cut48.DirectedGlobal.ScanCompiler
import CutQueryComplexity.DirectedUnitST.Repair.ResidualSearch

/-!
# Compiling the scan to outgoing cuts for one token per endpoint pair

This uses the existing outgoing-cut partial-star/bisection primitive. It
requires public singleton values and a public possible orientation of each
unknown pair (the reverse unknown capacity is zero). This module deliberately
uses *one* support element per ordered endpoint pair. The up-to-two-copy
simulation and shortest-path augmentation needed for the full packing
algorithm are not claimed.
-/

namespace CutQueryComplexity.Cut48.DirectedGlobal

open Finset Set DirectedCertificate

variable {V : Type} [DecidableEq V] [Fintype V]

/-- Support elements for the endpoint-pair model. -/
noncomputable def endpointSupport (G : WeightedDiGraph V) : Finset (V × V) := by
  classical exact univ.filter (fun x => 0 < G.c x.1 x.2)

omit [Fintype V] in
/-- Implement one mask witness using existing star and neighbor primitives.
No hidden graph or zero-answer certificates occur in this program. -/
noncomputable def endpointMaskProg (singletons : V → ℝ) (outward : V → Finset V)
    (S : Finset (V × V)) : Prog (Finset V) ℝ (Option (V × V)) := by
  classical
  exact if h : S.Nonempty then
    let v := (Classical.choose h).1
    (DirectedUnitST.Repair.residualEdgeProg v (singletons v) (S.image Prod.snd) ∅
      (outward v) (fun _ => 0)).map (Option.map fun w => (v, w.1))
  else .pure none

/-- The worst-case cap also holds for inconsistent cut-query answers. -/
theorem endpointMaskProg_cost (singletons : V → ℝ) (outward : V → Finset V)
    (read : Finset V → ℝ) (S : Finset (V × V)) :
    (endpointMaskProg singletons outward S).cost read ≤
      2 * Nat.clog 2 (Fintype.card V) + 4 := by
  classical
  unfold endpointMaskProg
  split_ifs with h
  · simp only [Prog.cost_map]
    have hs := DirectedUnitST.Repair.residualEdgeProg_cost read (Classical.choose h).1
      (singletons (Classical.choose h).1) (S.image Prod.snd) ∅
      (outward (Classical.choose h).1) (fun _ => 0)
    have hc := Nat.clog_mono_right 2 (Finset.card_le_univ (S.image Prod.snd))
    omega
  · simp

/-- An original-query implementation that reports missing or present
support correctly for every single-tail mask. -/
theorem endpointMaskProg_spec (G : WeightedDiGraph V) (singletons : V → ℝ)
    (outward : V → Finset V) (hknown : ∀ v, singletons v = G.out {v})
    (horient : ∀ v w, G.c v w = if w ∈ outward v then G.sym.w v w else 0)
    (S : Finset (V × V)) (hS : singleTail Prod.fst S) :
    let r := (endpointMaskProg singletons outward S).eval G.out
    (r = none → Disjoint S (endpointSupport G)) ∧
    (∀ x, r = some x → x ∈ S ∧ x ∈ endpointSupport G) := by
  classical
  unfold endpointMaskProg
  split_ifs with h
  · let v := (Classical.choose h).1
    -- Reduce evaluation of the public map and resolve the scalar neighbor search.
    simp only [Prog.eval_map, hknown]
    have hent : ∀ w ∈ S.image Prod.snd \ (∅ : Finset V),
        G.c v w = if w ∈ outward v then G.sym.w v w else 0 :=
      fun w _ => horient v w
    have hknown0 : ∀ w ∈ S.image Prod.snd ∩ (∅ : Finset V), G.c v w = 0 := by simp
    by_cases hp : ∃ w ∈ S.image Prod.snd, 0 < G.c v w
    · obtain ⟨w, hW, hpos, hval⟩ := DirectedUnitST.Repair.residualEdgeProg_spec G v
        (S.image Prod.snd) ∅ (outward v) (fun _ => 0) (G.c v) hknown0 hent hp
      rw [hval]
      simp only [Option.map_some, reduceCtorEq, false_implies, true_and, Option.some.injEq]
      intro x hx
      obtain rfl := hx
      obtain ⟨y, hy, hey⟩ := Finset.mem_image.1 hW
      have hfirst : y.1 = v := hS y hy _ (Classical.choose_spec h)
      have heq : y = (v, w) := Prod.ext hfirst hey
      refine ⟨heq ▸ hy, ?_⟩
      simp only [endpointSupport, mem_filter]
      exact ⟨Finset.mem_univ _, hpos⟩
    · have hnone := (DirectedUnitST.Repair.residualEdgeProg_none_iff G v
        (S.image Prod.snd) ∅ (outward v) (fun _ => 0) (G.c v) hknown0 hent).2
          (fun w hw => le_of_not_gt (fun hz => hp ⟨w, hw, hz⟩))
      rw [hnone]
      simp only [Option.map_none, reduceCtorEq, true_implies, false_implies]
      refine ⟨Finset.disjoint_left.2 ?_, fun _ => trivial⟩
      intro x hx hxG
      have hxt : x.1 = v := hS x hx _ (Classical.choose_spec h)
      have hpos : 0 < G.c v x.2 := by
        have hxH : 0 < G.c x.1 x.2 := by simpa [endpointSupport] using hxG
        simpa [hxt] using hxH
      exact hp ⟨x.2, Finset.mem_image_of_mem _ hx, hpos⟩
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.1 h
    simp [he]

/-- A concrete original-cut program for the support-token case. -/
noncomputable def cutScanProg (M : Matroid (V × V)) (I : Set (V × V))
    (E : Finset (V × V)) (q : ℕ) (singletons : V → ℝ) (outward : V → Finset V) :
    Prog (Finset V) ℝ (ScanState (V × V) V) :=
  compiledScan M Prod.fst I E q (endpointMaskProg singletons outward)

/-- Total all-answer cost, after singleton values have already been read. -/
theorem cutScanProg_cost (M : Matroid (V × V)) (I : Set (V × V))
    (E : Finset (V × V)) (q : ℕ) (singletons : V → ℝ) (outward : V → Finset V)
    (read : Finset V → ℝ) :
    (cutScanProg M I E q singletons outward).cost read ≤
      2 * Fintype.card V * (2 * Nat.clog 2 (Fintype.card V) + 4) :=
  compiledScan_cost M Prod.fst I E q (endpointMaskProg singletons outward)
    read _ (fun S _ => endpointMaskProg_cost _ _ _ S)

/-- The fully compiled forward scan on the support-token graph. -/
theorem cutScanProg_spec (G : WeightedDiGraph V) (M : Matroid (V × V)) (I : Set (V × V))
    (E : Finset (V × V)) (q : ℕ) (singletons : V → ℝ) (outward : V → Finset V)
    (hknown : ∀ v, singletons v = G.out {v})
    (horient : ∀ v w, G.c v w = if w ∈ outward v then G.sym.w v w else 0)
    (hE : endpointSupport G ⊆ E) (hI : M.Indep I)
    (hcapI : ∀ v, fiberSize Prod.fst I v ≤ q) :
    let out := (cutScanProg M I E q singletons outward).eval G.out
    endpointSupport G ⊆ out.envelope ∧
    (out.answer = none → ∀ C ⊆ (out.envelope : Set (V × V)), M.Indep C →
      (∀ v, fiberSize Prod.fst C v ≤ q) → C.ncard ≤ I.ncard) ∧
    (∀ x, out.answer = some x →
      x ∈ endpointSupport G ∧ x ∉ I ∧ x ∉ M.closure I ∧
      TrueReach M Prod.fst I (endpointSupport G) q x.1) :=
  compiledScan_spec M Prod.fst I hE q hI hcapI (endpointMaskProg singletons outward)
    G.out (fun S h => (endpointMaskProg_spec G singletons outward hknown horient S h).1)
    (fun S x h => (endpointMaskProg_spec G singletons outward hknown horient S h).2 x)

end CutQueryComplexity.Cut48.DirectedGlobal
