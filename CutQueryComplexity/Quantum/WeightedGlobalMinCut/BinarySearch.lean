import CutQueryComplexity.Quantum.WeightedGlobalMinCut.DualTools

set_option autoImplicit false

/-! # Binary search on a threshold, as a descriptor chain (plan, step 4)

Against a threshold oracle `F : ℕ → Bool` with `F θ = [s ≤ θ]` for an unknown `s < 2^m`,
`m` adaptive questions find `s`: level `t` asks `θ = lo + 2^(m-1-t) − 1` and keeps or raises the
lower end `lo` (`bsLo`, `bsLo_correct`). The answers form the transcript `bsTranscript`, and
`bsDecode` recovers `lo` from the transcript alone.

At the dual level each question, once the earlier answers are fixed, is one threshold decision.
If every threshold decision has a promise dual of cost `c`, the whole transcript has one of
cost `m c` (`hasDualOn_bsTranscript`, by the library's descriptor chain
`hasDualOn_transcript`).
-/

namespace CutQueryComplexity.Quantum.WeightedGlobalMinCut

open QuantumQueryComplexity

noncomputable section

/-- One step: keep `lo` on a positive answer, else raise it by `2^(m-1-t)`. -/
def bsStep (m t lo : ℕ) (b : Bool) : ℕ := if b then lo else lo + 2 ^ (m - 1 - t)

/-- The threshold asked at level `t` when the lower end is `lo`. -/
def bsThreshold (m t lo : ℕ) : ℕ := lo + 2 ^ (m - 1 - t) - 1

/-- The lower end after `t` levels, computed from a sequence of answers. -/
def bsLoOf (m : ℕ) (ans : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 => bsStep m t (bsLoOf m ans t) (ans t)

/-- The lower end after `t` levels of the search against the threshold oracle `F`. -/
def bsLo (m : ℕ) (F : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 => bsStep m t (bsLo m F t) (F (bsThreshold m t (bsLo m F t)))

/-- The answer at level `t`. -/
def bsAns (m : ℕ) (F : ℕ → Bool) (t : ℕ) : Bool := F (bsThreshold m t (bsLo m F t))

theorem bsLo_eq_bsLoOf (m : ℕ) (F : ℕ → Bool) : ∀ t, bsLo m F t = bsLoOf m (bsAns m F) t
  | 0 => rfl
  | t + 1 => by
      rw [bsLo, bsLoOf, ← bsLo_eq_bsLoOf m F t]
      rfl

/-- The lower end after `t` levels depends only on the first `t` answers. -/
theorem bsLoOf_congr (m : ℕ) {a b : ℕ → Bool} : ∀ t, (∀ i < t, a i = b i) →
    bsLoOf m a t = bsLoOf m b t
  | 0, _ => rfl
  | t + 1, h => by
      rw [bsLoOf, bsLoOf, bsLoOf_congr m t fun i hi => h i (by omega), h t (by omega)]

/-- **Binary search is correct**: against `F θ = [s ≤ θ]` with `s < 2^m`, the lower end after
`m` levels is `s`. -/
theorem bsLo_correct (m : ℕ) (F : ℕ → Bool) (s : ℕ) (hs : s < 2 ^ m)
    (hF : ∀ θ, F θ = decide (s ≤ θ)) : bsLo m F m = s := by
  have inv : ∀ t, t ≤ m → bsLo m F t ≤ s ∧ s < bsLo m F t + 2 ^ (m - t) := by
    intro t
    induction t with
    | zero => intro _; simpa [bsLo] using hs
    | succ t ih =>
        intro ht
        obtain ⟨h1, h2⟩ := ih (by omega)
        have hpow : 2 ^ (m - t) = 2 ^ (m - 1 - t) + 2 ^ (m - 1 - t) := by
          rw [show m - t = (m - 1 - t) + 1 by omega, pow_succ]
          ring
        have hpos : 0 < 2 ^ (m - 1 - t) := pow_pos (by norm_num) _
        have hidx : m - (t + 1) = m - 1 - t := by omega
        rw [bsLo, hF, bsStep, bsThreshold, hidx]
        by_cases hle : s ≤ bsLo m F t + 2 ^ (m - 1 - t) - 1
        · rw [decide_eq_true hle, ite_eq_left rfl]
          omega
        · rw [decide_eq_false hle]
          simp only [Bool.false_eq_true, ite_false]
          omega
  have := inv m le_rfl
  simp only [Nat.sub_self, pow_zero] at this
  omega

section Transcript

variable {ι : Type} [Fintype ι] [DecidableEq ι] {σ : Type} [DecidableEq σ]
  {X : Type} [Fintype X] [DecidableEq X]

/-- The transcript of the `m` answers on input `x`, for the threshold family `thr x`. -/
def bsTranscript (m : ℕ) (thr : X → ℕ → Bool) (x : X) : Fin m → Bool :=
  fun i => bsAns m (thr x) i

/-- The lower end recomputed from a transcript alone. -/
def bsDecode (m : ℕ) (tr : Fin m → Bool) : ℕ :=
  bsLoOf m (fun i => if h : i < m then tr ⟨i, h⟩ else false) m

omit [Fintype X] [DecidableEq X] in
theorem bsDecode_bsTranscript (m : ℕ) (thr : X → ℕ → Bool) (x : X) :
    bsDecode m (bsTranscript m thr x) = bsLo m (thr x) m := by
  rw [bsLo_eq_bsLoOf, bsDecode]
  exact bsLoOf_congr m m fun i hi => by simp [bsTranscript, hi]

/-- **The transcript costs `m c`**: once the earlier answers are fixed, each question is one
threshold decision of cost `c`. -/
theorem hasDualOn_bsTranscript (read : X → ι → σ) (thr : X → ℕ → Bool) {c : ℝ}
    (hc : ∀ θ, HasDualOn read (fun x => thr x θ) c) (m : ℕ) :
    HasDualOn read (bsTranscript m thr) ((m : ℝ) * c) := by
  refine hasDualOn_transcript (read := read) (Dfun := fun (i : Fin m) x => bsAns m (thr x) i)
    (d₀ := false) (g := c) (fun j t => ?_)
  set L := bsLoOf m (fun i => if h : i < m then t ⟨i, h⟩ else false) j
  have hfib : ∀ z : Fiber (preTrans (fun (i : Fin m) x => bsAns m (thr x) i) false (j : ℕ)) t,
      thr z.val (bsThreshold m j L) = bsAns m (thr z.val) j := by
    intro z
    simp only [bsAns]
    rw [bsLo_eq_bsLoOf]
    congr 2
    refine (bsLoOf_congr m j fun i hi => ?_).symm
    have hz := congrFun z.2 ⟨i, by omega⟩
    simp only [preTrans, hi, ite_true] at hz
    simp [hz, show i < m by omega]
  exact ((hc (bsThreshold m j L)).comap
    (fun z : Fiber (preTrans (fun (i : Fin m) x => bsAns m (thr x) i) false (j : ℕ)) t =>
      z.val)).ofEq hfib

end Transcript

end

end CutQueryComplexity.Quantum.WeightedGlobalMinCut
