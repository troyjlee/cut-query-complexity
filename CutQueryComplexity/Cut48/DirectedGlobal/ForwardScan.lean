import CutQueryComplexity.Cut48.DirectedGlobal.FailureEnvelope
import CutQueryComplexity.Model.Prog

/-!
# Bounded forward scan for implicit exchange search

The input operation is a witness query on a single-tail mask: it returns an
arbitrary actually present candidate from the mask or reports none. This
module counts such operations exactly and builds the dominating failure
envelope by deleting only masks proved empty. Compilation of this witness
operation to outgoing graph cuts, and shortest augmentations, are separate.
-/

namespace CutQueryComplexity.Cut48.DirectedGlobal

open Finset Set

variable {α V : Type} [DecidableEq α] [DecidableEq V] [Fintype V] [Finite α]

/-- The complete query contract for a partial-star witness search. -/
structure MaskOracle (A : Finset α) (read : Finset α → Option α) : Prop where
  none_correct : ∀ S, read S = none → Disjoint S A
  some_correct : ∀ S x, read S = some x → x ∈ S ∧ x ∈ A

/-- True compressed reachability from the initially deficient tail groups. -/
inductive TrueReach (M : Matroid α) (tail : α → V) (I : Set α) (A : Finset α)
    (q : ℕ) : V → Prop where
  | source {v : V} : fiberSize tail I v < q → TrueReach M tail I A q v
  | hop {x : α} {v : V} :
      TrueReach M tail I A q (tail x) → x ∈ A → x ∉ I →
      circuitGoesTo M tail I x v → TrueReach M tail I A q v

/-- The confirmed source or reached tails, retired tails, surviving envelope,
and possible actual addable witness. -/
structure ScanState (α V : Type) where
  envelope : Finset α
  reached : Finset V
  retired : Finset V
  answer : Option α

def ScanState.work (s : ScanState α V) : ℕ :=
  s.reachedᶜ.card + s.retiredᶜ.card

/-- All surviving candidates that could advance the search from tail `v`. -/
noncomputable def scanMask (M : Matroid α) (tail : α → V) (I : Set α)
    (d : ScanState α V) (v : V) : Finset α := by
  classical exact d.envelope.filter fun x => x ∉ I ∧ tail x = v ∧ escapes M tail I d.reached x

omit [DecidableEq α] [Fintype V] [Finite α] in
theorem mem_scanMask (M : Matroid α) (tail : α → V) (I : Set α)
    (d : ScanState α V) (v : V) (x : α) :
    x ∈ scanMask M tail I d v ↔
      x ∈ d.envelope ∧ x ∉ I ∧ tail x = v ∧ escapes M tail I d.reached x := by
  classical simp [scanMask]

/-- Update the search using the returned witness or a negative answer.
The guards allow an arbitrary answer oracle without overflowing the budget. -/
noncomputable def scanUpdate (M : Matroid α) (tail : α → V) (I : Set α)
    (d : ScanState α V) (v : V) : Option α → ScanState α V
  | none => { d with envelope := d.envelope \ scanMask M tail I d v,
                     retired := insert v d.retired }
  | some x => by
      classical
      exact if x ∈ scanMask M tail I d v then
        if x ∉ M.closure I then { d with answer := some x }
        else if h : ∃ w ∉ d.reached, circuitGoesTo M tail I x w then
          { d with reached := insert (Classical.choose h) d.reached }
        else d
      else d

/-- The initial scan has every deficient tail, and no retired rows. -/
noncomputable def initialScan (tail : α → V) (I : Set α) (E : Finset α) (q : ℕ) :
    ScanState α V := by
  classical exact ⟨E, univ.filter (fun v => fiberSize tail I v < q), ∅, none⟩

/-- The invariant holds for arbitrary witness choices satisfying the query
contract, not just the choices made by a canonical graph oracle. -/
structure ScanInvariant (M : Matroid α) (tail : α → V) (I : Set α) (A : Finset α)
    (q : ℕ) (d : ScanState α V) : Prop where
  contains : A ⊆ d.envelope
  retired_subset : d.retired ⊆ d.reached
  source_mem : ∀ v, fiberSize tail I v < q → v ∈ d.reached
  reach_sound : ∀ v ∈ d.reached, TrueReach M tail I A q v
  closed : ∀ x ∈ d.envelope, x ∉ I → tail x ∈ d.retired → ¬ escapes M tail I d.reached x
  answer_sound : ∀ x, d.answer = some x →
    x ∈ A ∧ x ∉ I ∧ x ∉ M.closure I ∧ TrueReach M tail I A q (tail x)

omit [DecidableEq α] [DecidableEq V] [Finite α] in
theorem initialScan_invariant (M : Matroid α) (tail : α → V) (I : Set α)
    {A E : Finset α} (hAE : A ⊆ E) (q : ℕ) :
    ScanInvariant M tail I A q (initialScan tail I E q) := by
  classical
  constructor
  · exact hAE
  · simp [initialScan]
  · intro v hv; simp [initialScan, hv]
  · intro v hv
    exact TrueReach.source ((mem_filter.1 hv).2)
  · simp [initialScan]
  · simp [initialScan]

omit [Finite α] in
/-- Each valid active operation either succeeds, or consumes one unit of the
total count of unreached and unretired tails. It preserves the certificate
that all retained candidates agree with all negative responses so far. -/
theorem scanUpdate_spec (M : Matroid α) (tail : α → V) (I : Set α)
    {A : Finset α} {q : ℕ} {d : ScanState α V}
    (hd : ScanInvariant M tail I A q d) {v : V} (hvr : v ∈ d.reached)
    (hvd : v ∉ d.retired) {read : Finset α → Option α} (hread : MaskOracle A read) :
    let d' := scanUpdate M tail I d v (read (scanMask M tail I d v))
    ScanInvariant M tail I A q d' ∧ (d'.answer = none → d'.work < d.work) := by
  classical
  cases he : read (scanMask M tail I d v) with
  | none =>
    simp only [scanUpdate]
    refine ⟨⟨?_, ?_, hd.source_mem, hd.reach_sound, ?_, hd.answer_sound⟩, ?_⟩
    · intro x hx
      exact Finset.mem_sdiff.2 ⟨hd.contains hx, fun hxM =>
        Finset.disjoint_left.1 (hread.none_correct _ he) hxM hx⟩
    · exact Finset.insert_subset hvr hd.retired_subset
    · intro x hx hxI hxD hxe
      rcases Finset.mem_insert.1 hxD with hxt | hxD
      · exact (Finset.mem_sdiff.1 hx).2
          ((mem_scanMask M tail I d v x).2 ⟨(Finset.mem_sdiff.1 hx).1, hxI, hxt, hxe⟩)
      · exact hd.closed x (Finset.mem_sdiff.1 hx).1 hxI hxD hxe
    · intro _
      dsimp [ScanState.work]
      rw [Finset.card_compl, Finset.card_compl, Finset.card_insert_of_notMem hvd,
        Finset.card_compl]
      have hc := Finset.card_le_univ (insert v d.retired)
      rw [Finset.card_insert_of_notMem hvd] at hc
      omega
  | some x =>
    have ⟨hxM, hxA⟩ := hread.some_correct _ _ he
    have ⟨_, hxI, hxt, hxe⟩ := (mem_scanMask M tail I d v x).1 hxM
    by_cases hxc : x ∉ M.closure I
    · simp only [scanUpdate, ite_eq_left hxM, ite_eq_left hxc]
      refine ⟨⟨hd.contains, hd.retired_subset, hd.source_mem, hd.reach_sound, hd.closed, ?_⟩, ?_⟩
      · intro y hy
        have : x = y := Option.some.inj hy
        subst y
        exact ⟨hxA, hxI, hxc, hd.reach_sound _ (hxt.symm ▸ hvr)⟩
      · intro h
        cases h
    · have hh : ∃ w ∉ d.reached, circuitGoesTo M tail I x w := hxe.resolve_left hxc
      have hw := Classical.choose_spec hh
      simp only [scanUpdate, ite_eq_left hxM, ite_eq_right hxc, dite_eq_left hh]
      refine ⟨⟨hd.contains, hd.retired_subset.trans (Finset.subset_insert _ _), ?_, ?_, ?_, hd.answer_sound⟩, ?_⟩
      · exact fun u hu => Finset.mem_insert_of_mem (hd.source_mem u hu)
      · intro u hu
        rcases Finset.mem_insert.1 hu with rfl | hu
        · exact TrueReach.hop (hd.reach_sound _ (hxt.symm ▸ hvr)) hxA hxI hw.2
        · exact hd.reach_sound _ hu
      · exact fun y hy hyI hyD hesc =>
          hd.closed y hy hyI hyD
            (escapes_antitone M tail I (fun _ h => Finset.mem_insert_of_mem h) hesc)
      · intro _
        dsimp [ScanState.work]
        simp only [Finset.card_compl, Finset.card_insert_of_notMem hw.1]
        have hc := Finset.card_le_univ (insert (Classical.choose hh) d.reached)
        rw [Finset.card_insert_of_notMem hw.1] at hc
        omega

/-- The operational scan. Each call uses at most one witness query and then
recurs on a strictly smaller public fuel bound. -/
noncomputable def scanRun (M : Matroid α) (tail : α → V) (I : Set α) :
    ℕ → ScanState α V → Prog (Finset α) (Option α) (ScanState α V)
  | 0, d => .pure d
  | k+1, d => by
    classical
    exact if hp : d.answer = none ∧ (d.reached \ d.retired).Nonempty then
      let v := Classical.choose hp.2
      (Prog.ask (scanMask M tail I d v)).bind fun r =>
        scanRun M tail I k (scanUpdate M tail I d v r)
    else .pure d

omit [Finite α] in
/-- A hard budget for every oracle, honest or not. -/
theorem scanRun_cost (M : Matroid α) (tail : α → V) (I : Set α)
    (read : Finset α → Option α) (k : ℕ) (d : ScanState α V) :
    (scanRun M tail I k d).cost read ≤ k := by
  classical
  induction k generalizing d with
  | zero => simp [scanRun]
  | succ k ih =>
    simp only [scanRun]
    split_ifs with hp
    · simp only [Prog.cost_bind, Prog.cost_ask, Prog.eval_ask]
      have := ih (scanUpdate M tail I d (Classical.choose hp.2)
        (read (scanMask M tail I d (Classical.choose hp.2))))
      omega
    · simp

omit [Finite α] in
/-- When the public fuel covers the current work, the result is a sound
success or an exhausted scan with every reached row retired. -/
theorem scanRun_complete (M : Matroid α) (tail : α → V) (I : Set α)
    {A : Finset α} {q : ℕ} {read : Finset α → Option α}
    (hread : MaskOracle A read) (k : ℕ) (d : ScanState α V)
    (hd : ScanInvariant M tail I A q d) (hw : d.answer = none → d.work ≤ k) :
    let out := (scanRun M tail I k d).eval read
    ScanInvariant M tail I A q out ∧ (out.answer = none → out.reached ⊆ out.retired) := by
  classical
  induction k generalizing d with
  | zero =>
    simp only [scanRun, Prog.eval_pure]
    refine ⟨hd, fun hn v hv => ?_⟩
    by_contra hvr
    have hc : 0 < d.retiredᶜ.card := Finset.card_pos.2 ⟨v, Finset.mem_compl.2 hvr⟩
    have := hw hn
    dsimp [ScanState.work] at this
    omega
  | succ k ih =>
    simp only [scanRun]
    split_ifs with hp
    · simp only [Prog.eval_bind, Prog.eval_ask]
      let v := Classical.choose hp.2
      have hvm := Finset.mem_sdiff.1 (Classical.choose_spec hp.2)
      obtain ⟨hd', hdw⟩ := scanUpdate_spec M tail I hd hvm.1 hvm.2 hread
      apply ih _ hd'
      intro hNone
      have hlt := hdw hNone
      have hle := hw hp.1
      omega
    · simp only [Prog.eval_pure]
      refine ⟨hd, fun hn v hv => ?_⟩
      by_contra hvr
      exact hp ⟨hn, ⟨v, Finset.mem_sdiff.2 ⟨hv, hvr⟩⟩⟩

/-- A fully fuel-capped search from all deficient tails. -/
noncomputable def scanProg (M : Matroid α) (tail : α → V) (I : Set α)
    (E : Finset α) (q : ℕ) : Prog (Finset α) (Option α) (ScanState α V) :=
  scanRun M tail I (2 * Fintype.card V) (initialScan tail I E q)

omit [Finite α] in
/-- At most twice the number of tail groups in charged witness operations. -/
theorem scanProg_cost (M : Matroid α) (tail : α → V) (I : Set α)
    (E : Finset α) (q : ℕ) (read : Finset α → Option α) :
    (scanProg M tail I E q).cost read ≤ 2 * Fintype.card V :=
  scanRun_cost M tail I read _ _

/-- For a failed bounded scan the output envelope still dominates the input,
and no feasible independent set on that envelope has larger rank. On success,
the result is a genuine addable candidate with a true reachable tail. -/
theorem scanProg_spec (M : Matroid α) (tail : α → V) (I : Set α)
    {A E : Finset α} (hAE : A ⊆ E) (q : ℕ) (hI : M.Indep I)
    (hcapI : ∀ v, fiberSize tail I v ≤ q)
    {read : Finset α → Option α} (hread : MaskOracle A read) :
    let out := (scanProg M tail I E q).eval read
    A ⊆ out.envelope ∧
    (out.answer = none → ∀ B ⊆ (out.envelope : Set α), M.Indep B →
      (∀ v, fiberSize tail B v ≤ q) → B.ncard ≤ I.ncard) ∧
    (∀ x, out.answer = some x →
      x ∈ A ∧ x ∉ I ∧ x ∉ M.closure I ∧ TrueReach M tail I A q (tail x)) := by
  classical
  have hw : (initialScan tail I E q).work ≤ 2 * Fintype.card V := by
    unfold ScanState.work
    have h1 := Finset.card_le_univ (initialScan tail I E q).reachedᶜ
    have h2 := Finset.card_le_univ (initialScan tail I E q).retiredᶜ
    omega
  obtain ⟨hd, hdone⟩ := scanRun_complete M tail I hread (2 * Fintype.card V)
    (initialScan tail I E q) (initialScan_invariant M tail I hAE q) (fun _ => hw)
  refine ⟨hd.contains, ?_, hd.answer_sound⟩
  intro hNone B hB hBI hcapB
  apply ncard_le_of_failure_envelope M tail hI hBI hB hcapB
  · intro v hv
    exact Nat.le_antisymm (hcapI v) (Nat.le_of_not_gt fun h => hv (hd.source_mem v h))
  · intro x hx hxI hxr
    exact hd.closed x hx hxI (hdone hNone hxr)

end CutQueryComplexity.Cut48.DirectedGlobal
