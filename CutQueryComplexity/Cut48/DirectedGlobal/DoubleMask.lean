import CutQueryComplexity.Cut48.DirectedGlobal.CutScan

/-! # Outgoing-cut mask search with two parallel copies

For an unlearned pair, including the second copy in the mask requires also
including the first copy. Learned pairs need no such restriction. Thus a
positive unknown star can be bisected without trying to count second copies
by themselves. The query also reveals the full capacity of the found pair.
-/

namespace CutQueryComplexity.Cut48.DirectedGlobal

open Finset Set DirectedCertificate
open DirectedUnitST.Repair

abbrev DoubleToken (V : Type) := V × V × Bool

variable {V : Type} [DecidableEq V] [Fintype V]

def firstCopy (v w : V) : DoubleToken V := (v, w, false)
def secondCopy (v w : V) : DoubleToken V := (v, w, true)

def copyThreshold (b : Bool) : ℝ := if b then 1 else 0

/-- For capacities in {0,1,2}, one token per unit of capacity. -/
noncomputable def doubleSupport (G : WeightedDiGraph V) : Finset (DoubleToken V) := by
  classical exact univ.filter fun x => copyThreshold x.2.2 < G.c x.1 x.2.1

omit [Fintype V] in
def admitsFirst (known : V → Finset V) (S : Finset (DoubleToken V)) : Prop :=
  ∀ v w, w ∉ known v → secondCopy v w ∈ S → firstCopy v w ∈ S

omit [Fintype V] in
noncomputable def doubleUnknownHeads (known : V → Finset V) (v : V)
    (S : Finset (DoubleToken V)) : Finset V := by
  classical
  exact (S.filter fun x => x.1 = v ∧ x.2.2 = false ∧ x.2.1 ∉ known v).image
    (fun x => x.2.1)

omit [Fintype V] in
theorem mem_doubleUnknownHeads (known : V → Finset V) (v w : V)
    (S : Finset (DoubleToken V)) :
    w ∈ doubleUnknownHeads known v S ↔ firstCopy v w ∈ S ∧ w ∉ known v := by
  classical
  simp only [doubleUnknownHeads, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨u,z,b⟩, ⟨hs, h₁, h₂, hk⟩, he⟩
    dsimp at h₁ h₂ he hk
    subst u; subst z; subst b
    exact ⟨hs, hk⟩
  · rintro ⟨hs, hk⟩
    exact ⟨firstCopy v w, ⟨hs, rfl, rfl, hk⟩, rfl⟩

omit [Fintype V] in
/-- Query only unknown pairs; the successful response carries the entire capacity. -/
noncomputable def doubleMaskLearnProg (singletons : V → ℝ)
    (known outward : V → Finset V) (capacity : V → V → ℝ)
    (S : Finset (DoubleToken V)) : Prog (Finset V) ℝ (Option (DoubleToken V × ℝ)) := by
  classical
  exact if hK : ∃ x ∈ S, x.2.1 ∈ known x.1 ∧ copyThreshold x.2.2 < capacity x.1 x.2.1 then
    let x := Classical.choose hK
    .pure (some (x, capacity x.1 x.2.1))
  else if hS : S.Nonempty then
    let v := (Classical.choose hS).1
    (residualEdgeProg v (singletons v) (doubleUnknownHeads known v S) ∅
      (outward v) (fun _ => 0)).map (Option.map fun (w,c) => (firstCopy v w, c))
  else .pure none

theorem doubleMaskLearnProg_cost (singletons : V → ℝ) (known outward : V → Finset V)
    (capacity : V → V → ℝ) (read : Finset V → ℝ) (S : Finset (DoubleToken V)) :
    (doubleMaskLearnProg singletons known outward capacity S).cost read ≤
      2 * Nat.clog 2 (Fintype.card V) + 4 := by
  classical
  unfold doubleMaskLearnProg
  split_ifs with hK hS
  · simp
  · simp only [Prog.cost_map]
    let v := (Classical.choose hS).1
    exact (residualEdgeProg_cost read v (singletons v) (doubleUnknownHeads known v S) ∅
      (outward v) (fun _ => 0)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2
        (card_le_univ (doubleUnknownHeads known v S)))) 4)
  · simp

theorem doubleMaskLearnProg_spec (G : WeightedDiGraph V) (singletons : V → ℝ)
    (known outward : V → Finset V) (capacity : V → V → ℝ)
    (hsing : ∀ v, singletons v = G.out {v})
    (hknown : ∀ v w, w ∈ known v → capacity v w = G.c v w)
    (horient : ∀ v w, w ∉ known v →
      G.c v w = if w ∈ outward v then G.sym.w v w else 0)
    (S : Finset (DoubleToken V)) (hS : singleTail Prod.fst S)
    (hfirst : admitsFirst known S) :
    let r := (doubleMaskLearnProg singletons known outward capacity S).eval G.out
    (r = none → Disjoint S (doubleSupport G)) ∧
    (∀ x c, r = some (x,c) → x ∈ S ∧ x ∈ doubleSupport G ∧ c = G.c x.1 x.2.1) := by
  classical
  simp only
  unfold doubleMaskLearnProg
  split_ifs with hK hn
  · dsimp only [Prog.eval_pure]
    refine ⟨(fun h => by cases h), ?_⟩
    intro x c h
    cases h
    obtain ⟨hx, hk, hp⟩ := Classical.choose_spec hK
    rw [hknown _ _ hk] at hp
    exact ⟨hx, by simpa [doubleSupport] using hp, hknown _ _ hk⟩
  · simp only [Prog.eval_map, hsing]
    let v := (Classical.choose hn).1
    let U := doubleUnknownHeads known v S
    have hk0 : ∀ w ∈ U ∩ (∅ : Finset V), G.c v w = 0 := by simp
    have hU : ∀ w ∈ U \ (∅ : Finset V),
        G.c v w = if w ∈ outward v then G.sym.w v w else 0 := by
      intro w hw
      exact horient v w ((mem_doubleUnknownHeads known v w S).1
        (mem_sdiff.1 hw).1).2
    by_cases hp : ∃ w ∈ U, 0 < G.c v w
    · obtain ⟨w, hw, hwpos, he⟩ := residualEdgeProg_spec G v U ∅ (outward v)
        (fun _ => 0) (G.c v) hk0 hU hp
      rw [he]
      refine ⟨(fun h => by cases h), ?_⟩
      intro x c hx
      cases hx
      exact ⟨((mem_doubleUnknownHeads known v w S).1 hw).1,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [copyThreshold, firstCopy] using hwpos⟩, rfl⟩
    · have he := (residualEdgeProg_none_iff G v U ∅ (outward v)
        (fun _ => 0) (G.c v) hk0 hU).2 (fun w hw => le_of_not_gt (fun hz => hp ⟨w,hw,hz⟩))
      rw [he]
      refine ⟨fun _ => Finset.disjoint_left.2 ?_, fun x c h => by cases h⟩
      rintro ⟨u,w,b⟩ hx hs
      have huv : u = v := hS _ hx _ (Classical.choose_spec hn)
      subst u
      have hc : copyThreshold b < G.c v w := by simpa [doubleSupport] using hs
      have hku : w ∉ known v := by
        intro hk
        exact hK ⟨(v,w,b), hx, hk, by rwa [hknown _ _ hk]⟩
      have hx' : firstCopy v w ∈ S := by
        cases b
        · exact hx
        · exact hfirst v w hku hx
      have hpos : 0 < G.c v w := by cases b <;> simp [copyThreshold] at hc <;> linarith
      exact hp ⟨w, (mem_doubleUnknownHeads known v w S).2 ⟨hx', hku⟩, hpos⟩
  · have hz : S = ∅ := Finset.not_nonempty_iff_eq_empty.1 hn
    simp [hz]

end CutQueryComplexity.Cut48.DirectedGlobal
