import CutQueryComplexity.Cut48.DirectedGlobal.DoubleMask

/-! # Preservation of double-copy mask legality through the forward scan -/

namespace CutQueryComplexity.Cut48.DirectedGlobal

open Finset Set DirectedCertificate

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem escapes_iff_of_same_closure_tests {α : Type}
    (M : Matroid α) (tail : α → V) (I : Set α) (R : Set V) {x z : α}
    (hxI : x ∉ I) (hzI : z ∉ I)
    (heq : ∀ J ⊆ I, x ∈ M.closure J ↔ z ∈ M.closure J) :
    escapes M tail I R x ↔ escapes M tail I R z := by
  have hcl := heq I Subset.rfl
  by_cases hx : x ∈ M.closure I
  · have hz := hcl.1 hx
    have hf (y : α) (hy : y ∈ I) : y ∈ M.fundCircuit x I ↔ y ∈ M.fundCircuit z I := by
      have hxy : y ≠ x := fun h => hxI (h ▸ hy)
      have hzy : y ≠ z := fun h => hzI (h ▸ hy)
      rw [M.fundCircuit_eq_sInter hx, M.fundCircuit_eq_sInter hz]
      simp only [Set.mem_insert_iff, hxy, hzy, false_or]
      have hs : {J : Set α | J ⊆ I ∧ x ∈ M.closure J} =
          {J | J ⊆ I ∧ z ∈ M.closure J} := by
        ext J
        exact and_congr_right (heq J)
      rw [hs]
    have hgo (v : V) : circuitGoesTo M tail I x v ↔ circuitGoesTo M tail I z v := by
      unfold circuitGoesTo
      exact ⟨fun ⟨y,hy,hv,hc⟩ => ⟨y,hy,hv,(hf y hy).1 hc⟩,
        fun ⟨y,hy,hv,hc⟩ => ⟨y,hy,hv,(hf y hy).2 hc⟩⟩
    simp only [escapes, hcl, hgo]
  · have hz : z ∉ M.closure I := fun hz => hx (hcl.2 hz)
    simp [escapes, hx, hz]

omit [Fintype V] [DecidableEq V] in
/-- Unlearned copies are both outside the selected set and indistinguishable
in closure tests relative to that set. This does not assume that the copies
are matroid-parallel (they may be independently placed in distinct forests). -/
structure DoubleScanPairs (M : Matroid (DoubleToken V))
    (I : Set (DoubleToken V)) (known : V → Finset V) : Prop where
  unselected : ∀ v w, w ∉ known v → firstCopy v w ∉ I ∧ secondCopy v w ∉ I
  sameTests : ∀ v w, w ∉ known v → ∀ J ⊆ I,
    firstCopy v w ∈ M.closure J ↔ secondCopy v w ∈ M.closure J

omit [Fintype V] [DecidableEq V] in
theorem DoubleScanPairs.of_insert_indep {M : Matroid (DoubleToken V)}
    {I : Set (DoubleToken V)} {known : V → Finset V} (hI : M.Indep I)
    (hsel : ∀ v w, w ∉ known v → firstCopy v w ∉ I ∧ secondCopy v w ∉ I)
    (hground : ∀ v w, w ∉ known v → firstCopy v w ∈ M.E ∧ secondCopy v w ∈ M.E)
    (hswap : ∀ v w, w ∉ known v → ∀ J ⊆ I,
      M.Indep (insert (firstCopy v w) J) ↔ M.Indep (insert (secondCopy v w) J)) :
    DoubleScanPairs M I known := by
  refine ⟨hsel, fun v w hw J hJ => ?_⟩
  have h := hswap v w hw J hJ
  have ⟨hx, hz⟩ := hsel v w hw
  have ⟨gx, gz⟩ := hground v w hw
  rw [(hI.subset hJ).insert_indep_iff_of_notMem (fun he => hx (hJ he)),
    (hI.subset hJ).insert_indep_iff_of_notMem (fun he => hz (hJ he))] at h
  have hh : firstCopy v w ∉ M.closure J ↔ secondCopy v w ∉ M.closure J := by
    simpa [Set.mem_sdiff, gx, gz] using h
  simpa using not_congr hh

omit [Fintype V] in
/-- Global invariance of independence under swapping copies proves the
local closure tests: the swap fixes each subset of the selected set. -/
theorem DoubleScanPairs.of_swap {M : Matroid (DoubleToken V)}
    {I : Set (DoubleToken V)} {known : V → Finset V} (hI : M.Indep I)
    (hsel : ∀ v w, w ∉ known v → firstCopy v w ∉ I ∧ secondCopy v w ∉ I)
    (hground : ∀ v w, w ∉ known v → firstCopy v w ∈ M.E ∧ secondCopy v w ∈ M.E)
    (hperm : ∀ v w, w ∉ known v → ∀ J,
      M.Indep J ↔ M.Indep ((Equiv.swap (firstCopy v w) (secondCopy v w)) '' J)) :
    DoubleScanPairs M I known := by
  apply DoubleScanPairs.of_insert_indep hI hsel hground
  intro v w hw J hJ
  let x := firstCopy v w
  let z := secondCopy v w
  have hz : z ∉ insert x J := by
    intro hz
    rcases Set.mem_insert_iff.1 hz with h | h
    · simp [x, z, firstCopy, secondCopy] at h
    · exact (hsel v w hw).2 (hJ h)
  have h := hperm v w hw (insert x J)
  have he : (Equiv.swap x z) '' (insert x J) = insert z J := by
    rw [Equiv.image_swap_of_mem_of_notMem (Set.mem_insert _ _) hz]
    have hxJ : x ∉ J := fun hx => (hsel v w hw).1 (hJ hx)
    have hzx : z ≠ x := by simp [x, z, firstCopy, secondCopy]
    ext a
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h | h | h, hn⟩
      · exact Or.inl h
      · exact (hn h).elim
      · exact Or.inr h
    · rintro (rfl | h)
      · exact ⟨Or.inl rfl, hzx⟩
      · exact ⟨Or.inr (Or.inr h), fun he => hxJ (he ▸ h)⟩
  rw [he] at h
  exact h

omit [Fintype V] [DecidableEq V] in
theorem DoubleScanPairs.escapes_iff {M : Matroid (DoubleToken V)}
    {I : Set (DoubleToken V)} {known : V → Finset V}
    (H : DoubleScanPairs M I known) {v w : V} (hw : w ∉ known v) (R : Set V) :
    escapes M Prod.fst I R (firstCopy v w) ↔ escapes M Prod.fst I R (secondCopy v w) :=
  escapes_iff_of_same_closure_tests M Prod.fst I R
    (H.unselected _ _ hw).1 (H.unselected _ _ hw).2 (H.sameTests _ _ hw)

omit [Fintype V] in
theorem scanMask_admitsFirst {M : Matroid (DoubleToken V)}
    {I : Set (DoubleToken V)} {known : V → Finset V}
    (H : DoubleScanPairs M I known) (d : ScanState (DoubleToken V) V)
    (hd : admitsFirst known d.envelope) (u : V) :
    admitsFirst known (scanMask M Prod.fst I d u) := by
  intro v w hw hx
  obtain ⟨hE, _, ht, he⟩ := (mem_scanMask M Prod.fst I d u _).1 hx
  exact (mem_scanMask M Prod.fst I d u _).2
    ⟨hd v w hw hE, (H.unselected v w hw).1, ht, (H.escapes_iff hw _).2 he⟩

theorem scanUpdate_admitsFirst {M : Matroid (DoubleToken V)}
    {I : Set (DoubleToken V)} {known : V → Finset V}
    (H : DoubleScanPairs M I known) (d : ScanState (DoubleToken V) V)
    (hd : admitsFirst known d.envelope) (u : V) (r : Option (DoubleToken V)) :
    admitsFirst known (scanUpdate M Prod.fst I d u r).envelope := by
  classical
  cases r with
  | none =>
    intro v w hw hx
    obtain ⟨he, hn⟩ := Finset.mem_sdiff.1 hx
    apply Finset.mem_sdiff.2
    refine ⟨hd v w hw he, ?_⟩
    intro hm
    obtain ⟨_, _, ht, hesc⟩ := (mem_scanMask M Prod.fst I d u _).1 hm
    exact hn ((mem_scanMask M Prod.fst I d u _).2
      ⟨he, (H.unselected v w hw).2, ht, (H.escapes_iff hw _).1 hesc⟩)
  | some x =>
    have he : (scanUpdate M Prod.fst I d u (some x)).envelope = d.envelope := by
      simp only [scanUpdate]
      split_ifs <;> rfl
    rwa [he]

theorem scanRun_obeys_double {M : Matroid (DoubleToken V)}
    {I : Set (DoubleToken V)} {known : V → Finset V}
    (H : DoubleScanPairs M I known) (k : ℕ) (d : ScanState (DoubleToken V) V)
    (hd : admitsFirst known d.envelope) :
    obeys (fun S => singleTail Prod.fst S ∧ admitsFirst known S)
      (scanRun M Prod.fst I k d) := by
  classical
  induction k generalizing d with
  | zero => simp [scanRun, obeys]
  | succ k ih =>
    simp only [scanRun]
    split_ifs with hp
    · change (singleTail Prod.fst (scanMask M Prod.fst I d _) ∧
        admitsFirst known (scanMask M Prod.fst I d _)) ∧ ∀ r, obeys _ _
      exact ⟨⟨scanMask_singleTail M Prod.fst I d _, scanMask_admitsFirst H d hd _⟩,
        fun r => ih _ (scanUpdate_admitsFirst H d hd _ r)⟩
    · trivial

/-- The two-copy forward scan compiles to genuine outgoing cut queries. The
logical scan uses copies for matroid and tail tests, but never calls a
hidden-copy oracle. The learned capacity table is fixed for this scan. -/
noncomputable def doubleCutScanProg (M : Matroid (DoubleToken V)) (I : Set (DoubleToken V))
    (E : Finset (DoubleToken V)) (q : ℕ) (singletons : V → ℝ)
    (known outward : V → Finset V) (capacity : V → V → ℝ) :
    Prog (Finset V) ℝ (ScanState (DoubleToken V) V) :=
  compiledScan M Prod.fst I E q fun S => (doubleMaskLearnProg singletons known outward capacity S).map
    (Option.map Prod.fst)

theorem doubleCutScanProg_cost (M : Matroid (DoubleToken V)) (I : Set (DoubleToken V))
    (E : Finset (DoubleToken V)) (q : ℕ) (singletons : V → ℝ)
    (known outward : V → Finset V) (capacity : V → V → ℝ) (read : Finset V → ℝ) :
    (doubleCutScanProg M I E q singletons known outward capacity).cost read ≤
      2 * Fintype.card V * (2 * Nat.clog 2 (Fintype.card V) + 4) := by
  apply compiledScan_cost
  intro S _
  rw [Prog.cost_map]
  exact doubleMaskLearnProg_cost _ _ _ _ _ _

theorem doubleCutScanProg_spec (G : WeightedDiGraph V) (M : Matroid (DoubleToken V))
    (I : Set (DoubleToken V)) (E : Finset (DoubleToken V)) (q : ℕ) (singletons : V → ℝ)
    (known outward : V → Finset V) (capacity : V → V → ℝ)
    (hsing : ∀ v, singletons v = G.out {v})
    (hknown : ∀ v w, w ∈ known v → capacity v w = G.c v w)
    (horient : ∀ v w, w ∉ known v →
      G.c v w = if w ∈ outward v then G.sym.w v w else 0)
    (hE : doubleSupport G ⊆ E) (hfirst : admitsFirst known E)
    (hI : M.Indep I) (hcapI : ∀ v, fiberSize Prod.fst I v ≤ q)
    (hpair : DoubleScanPairs M I known) :
    let out := (doubleCutScanProg M I E q singletons known outward capacity).eval G.out
    doubleSupport G ⊆ out.envelope ∧
    (out.answer = none → ∀ C ⊆ (out.envelope : Set (DoubleToken V)), M.Indep C →
      (∀ v, fiberSize Prod.fst C v ≤ q) → C.ncard ≤ I.ncard) ∧
    (∀ x, out.answer = some x →
      x ∈ doubleSupport G ∧ x ∉ I ∧ x ∉ M.closure I ∧
      TrueReach M Prod.fst I (doubleSupport G) q x.1) := by
  classical
  let step := fun S => (doubleMaskLearnProg singletons known outward capacity S).map
    (Option.map Prod.fst)
  let valid := fun (S : Finset (DoubleToken V)) => singleTail Prod.fst S ∧ admitsFirst known S
  let ideal := fillMaskOracle valid (doubleSupport G) fun S => (step S).eval G.out
  have hi : MaskOracle (doubleSupport G) ideal := by
    apply fillMaskOracle_legal
    · intro S hv hn
      have h := (doubleMaskLearnProg_spec G singletons known outward capacity
        hsing hknown horient S hv.1 hv.2).1
      apply h
      simpa [step, Prog.eval_map] using hn
    · intro S x hv hx
      have h := (doubleMaskLearnProg_spec G singletons known outward capacity
        hsing hknown horient S hv.1 hv.2).2
      simp only [step, Prog.eval_map] at hx
      cases hr : (doubleMaskLearnProg singletons known outward capacity S).eval G.out with
      | none => simp [hr] at hx
      | some p =>
        have he : p.1 = x := by simpa [hr] using hx
        obtain ⟨hp, hs, _⟩ := h p.1 p.2 (by simpa only [Prod.eta] using hr)
        exact he ▸ ⟨hp, hs⟩
  have he := compileCalls_eval (scanProg M Prod.fst I E q) step valid
    (scanRun_obeys_double hpair _ _ hfirst) (real := G.out) (ideal := ideal)
    (fun S hs => by simp [ideal, fillMaskOracle, hs])
  dsimp only [doubleCutScanProg, compiledScan]
  rw [he]
  exact scanProg_spec M Prod.fst I hE q hI hcapI hi

end CutQueryComplexity.Cut48.DirectedGlobal
