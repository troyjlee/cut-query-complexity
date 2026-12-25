
import CutQueryComplexity.DirectedCertificate.Completion.Terminal
import CutQueryComplexity.MatVecLowerBound.Averaging
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Precision-dependent lower bounds for directed all-pairs minimum cut

A matrix of arc capacities is stored on a public one-way bipartition. A queried
shore returns one rectangle sum, but the complete vector of minimum cut values
recovers every matrix entry.
-/

namespace CutQueryComplexity.Cut48.Precision

open Finset
open DirectedCertificate DirectedCertificate.Completion

variable {a b : ℕ}

/-- Public left and right vertex classes. -/
abbrev Vert (a b : ℕ) := Fin a ⊕ Fin b

/-- The contribution of a one-way bipartite matrix to a shore. -/
def rectangle {R : Type*} [AddCommMonoid R] (X : Fin a → Fin b → R)
    (S : Finset (Vert a b)) : R :=
  ∑ i : Fin a, ∑ j : Fin b, if Sum.inl i ∈ S ∧ Sum.inr j ∉ S then X i j else 0

/-- A nonnegative matrix of one-way left-to-right capacities. -/
def digraph (X : Fin a → Fin b → ℝ) (hX : ∀ i j, 0 ≤ X i j) : WeightedDiGraph (Vert a b) where
  c u v := match u, v with
    | .inl i, .inr j => X i j
    | _, _ => 0
  nonneg u v := by cases u <;> cases v <;> first | exact hX _ _ | exact le_rfl
  diag v := by cases v <;> rfl

theorem out_digraph (X : Fin a → Fin b → ℝ) (hX : ∀ i j, 0 ≤ X i j)
    (S : Finset (Vert a b)) :
    (digraph X hX).out S = rectangle X S := by

  classical
  let G := digraph X hX
  change G.out S = _
  have houter : (Finset.univ.filter fun u : Vert a b => u ∈ S) = S := by ext; simp
  have hinner : (Finset.univ.filter fun v : Vert a b => v ∉ S) = Sᶜ := by ext; simp
  calc
    G.out S = ∑ u ∈ S, ∑ v : Vert a b, if v ∉ S then G.c u v else 0 := by
      unfold WeightedDiGraph.out
      refine Finset.sum_congr rfl ?_
      intro u _
      rw [← Finset.sum_filter, hinner]
    _ = ∑ u : Vert a b, if u ∈ S then
        (∑ v : Vert a b, if v ∉ S then G.c u v else 0) else 0 := by
      rw [← Finset.sum_filter, houter]
    _ = ∑ u : Vert a b, ∑ v : Vert a b,
        if u ∈ S ∧ v ∉ S then G.c u v else 0 := by
      refine Finset.sum_congr rfl ?_
      intro u _
      by_cases hu : u ∈ S <;> simp [hu]
    _ = rectangle X S := by
      simp [Fintype.sum_sum_type, G, digraph, rectangle]

/-- A shore exposing only a particular possible arc. -/
noncomputable def cellShore (i : Fin a) (j : Fin b) : Finset (Vert a b) := by
  classical
  exact insert (Sum.inl i) (Finset.univ.filter fun v => match v with
    | .inr l => l ≠ j
    | .inl _ => False)

@[simp] theorem inl_mem_cellShore (i k : Fin a) (j : Fin b) :
    Sum.inl k ∈ cellShore i j ↔ k = i := by simp [cellShore]

@[simp] theorem inr_mem_cellShore (i : Fin a) (j l : Fin b) :
    Sum.inr l ∈ cellShore i j ↔ l ≠ j := by simp [cellShore]

@[simp] theorem rectangle_cellShore {R : Type*} [AddCommMonoid R]
    (X : Fin a → Fin b → R) (i : Fin a) (j : Fin b) :
    rectangle X (cellShore i j) = X i j := by
  classical
  unfold rectangle
  simp only [inl_mem_cellShore, inr_mem_cellShore, not_not]
  rw [Finset.sum_eq_single i]
  · simp
  · intro u _ h
    simp [h]
  · simp

/-- The true minimum s–t cut value recovers the corresponding matrix entry. -/
theorem terminalValue_digraph_cell (X : Fin a → Fin b → ℝ)
    (hX : ∀ i j, 0 ≤ X i j) (i : Fin a) (j : Fin b) :
    terminalValue (digraph X hX) (Sum.inl i) (Sum.inr j) = X i j := by
  have hmin : IsTerminalMinCut (digraph X hX) (Sum.inl i) (Sum.inr j) (cellShore i j) := by
    refine ⟨by simp, by simp, ?_⟩
    intro S hi hj
    rw [out_digraph, out_digraph, rectangle_cellShore]
    unfold rectangle
    calc
      X i j = (if Sum.inl i ∈ S ∧ Sum.inr j ∉ S then X i j else 0) := by simp [hi, hj]
      _ ≤ ∑ l : Fin b, if Sum.inl i ∈ S ∧ Sum.inr l ∉ S then X i l else 0 :=
        Finset.single_le_sum (f := fun l => if Sum.inl i ∈ S ∧ Sum.inr l ∉ S then X i l else 0)
          (fun l _ => by split <;> first | exact hX _ _ | exact le_rfl) (Finset.mem_univ j)
      _ ≤ _ :=
        Finset.single_le_sum
          (f := fun k => ∑ l : Fin b, if Sum.inl k ∈ S ∧ Sum.inr l ∉ S then X k l else 0)
          (fun k _ => Finset.sum_nonneg fun l _ => by split <;> first | exact hX _ _ | exact le_rfl)
          (Finset.mem_univ i)
  rw [← hmin.out_eq_terminalValue, out_digraph, rectangle_cellShore]


/-- Integer matrices with entries between zero and W, inclusive. -/
abbrev Bounded (a b W : ℕ) := Fin a → Fin b → Fin (W + 1)

theorem card_bounded (a b W : ℕ) :
    Fintype.card (Bounded a b W) = (W + 1) ^ (a * b) := by
  simp only [Bounded, Fintype.card_fun, Fintype.card_fin, ← pow_mul]
  rw [Nat.mul_comm b a]

variable {W : ℕ}

def graphOf (X : Bounded a b W) : WeightedDiGraph (Vert a b) :=
  digraph (fun i j => (X i j).val) (fun i j => by positivity)

@[simp] theorem terminalValue_graphOf (X : Bounded a b W) (i : Fin a) (j : Fin b) :
    terminalValue (graphOf X) (Sum.inl i) (Sum.inr j) = (X i j).val :=
  terminalValue_digraph_cell _ _ _ _

theorem natCast_rectangle (X : Fin a → Fin b → ℕ) (S : Finset (Vert a b)) :
    ((rectangle X S : ℕ) : ℝ) = rectangle (fun i j => (X i j : ℝ)) S := by
  simp only [rectangle, Nat.cast_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split <;> simp_all

/-- Every cut answer fits in an alphabet of size a b W + 1. -/
def code (X : Bounded a b W) (S : Finset (Vert a b)) : Fin (a * b * W + 1) :=
  ⟨rectangle (fun i j => (X i j).val) S, by
    apply Nat.lt_succ_of_le
    calc
      _ ≤ ∑ _i : Fin a, ∑ _j : Fin b, W := by
        apply sum_le_sum
        intro i _
        apply sum_le_sum
        intro j _
        split
        · exact Nat.le_of_lt_succ (X i j).isLt
        · exact Nat.zero_le W
      _ = _ := by simp [Nat.mul_comm, Nat.mul_left_comm]⟩

theorem out_graphOf_eq_code (X : Bounded a b W) (S : Finset (Vert a b)) :
    (graphOf X).out S = ((code X S).val : ℝ) := by
  rw [graphOf, out_digraph]
  exact (natCast_rectangle _ _).symm

/-- A value certificate, even restricting competitors to known one-way bipartite
support and integer capacities in the stated range. -/
def IsBoundedAllPairsCertificate (X : Bounded a b W) (Q : Finset (Finset (Vert a b))) : Prop :=
  ∀ Y : Bounded a b W, Consistent (graphOf X) (graphOf Y) Q →
    ∀ s t : Vert a b, terminalValue (graphOf Y) s t = terminalValue (graphOf X) s t

/-- A single specified center graph suffices for the integer certificate lower bound. -/
def center (M : ℕ) (h : M ≤ W) : Bounded a b W :=
  fun _ _ => ⟨M, Nat.lt_succ_of_le h⟩

private def perturb {M : ℕ} (h : M + M ≤ W) (Y Z : Bounded a b M) : Bounded a b W :=
  fun i j => ⟨M + (Y i j).val - (Z i j).val, by
    have hy := (Y i j).isLt
    omega⟩

private theorem perturb_cast {M : ℕ} (h : M + M ≤ W) (Y Z : Bounded a b M)
    (i : Fin a) (j : Fin b) :
    ((perturb h Y Z i j).val : ℝ) = M + (Y i j).val - (Z i j).val := by
  have hz := (Z i j).isLt
  simp only [perturb]
  rw [Nat.cast_sub (by omega), Nat.cast_add]

private theorem rectangle_perturb {M : ℕ} (h : M + M ≤ W) (Y Z : Bounded a b M)
    (S : Finset (Vert a b)) :
    (graphOf (perturb h Y Z)).out S =
      (graphOf (center M (show M ≤ W by omega))).out S +
        (graphOf Y).out S - (graphOf Z).out S := by
  simp only [graphOf, out_digraph, rectangle, center]
  have hpoint (i : Fin a) (j : Fin b) :
      (if Sum.inl i ∈ S ∧ Sum.inr j ∉ S then ((perturb h Y Z i j).val : ℝ) else 0) =
        (if Sum.inl i ∈ S ∧ Sum.inr j ∉ S then (M : ℝ) else 0) +
        (if Sum.inl i ∈ S ∧ Sum.inr j ∉ S then ((Y i j).val : ℝ) else 0) -
        (if Sum.inl i ∈ S ∧ Sum.inr j ∉ S then ((Z i j).val : ℝ) else 0) := by
    by_cases hmem : Sum.inl i ∈ S ∧ Sum.inr j ∉ S
    · simp [hmem, perturb_cast]
    · simp [hmem]
  simp_rw [hpoint, sum_sub_distrib, sum_add_distrib]

/-- A finite pigeonhole lower bound at the public center. It holds even for
input-chosen queries and translates to (M+1)^(a b) ≤ (a b M+1)^|Q|. -/
theorem bounded_center_certificate_count {M : ℕ} (h : M + M ≤ W)
    (Q : Finset (Finset (Vert a b)))
    (hcert : IsBoundedAllPairsCertificate (center M (show M ≤ W by omega)) Q) :
    (M + 1) ^ (a * b) ≤ (a * b * M + 1) ^ Q.card := by
  let transcript : Bounded a b M → (Q → Fin (a * b * M + 1)) :=
    fun Y S => code Y S.val
  have hinj : Function.Injective transcript := by
    intro Y Z heq
    have hj : Consistent (graphOf (center M (show M ≤ W by omega)))
        (graphOf (perturb h Y Z)) Q := by
      intro S hS
      rw [rectangle_perturb, out_graphOf_eq_code Y, out_graphOf_eq_code Z]
      have hv : code Y S = code Z S := congrFun heq ⟨S, hS⟩
      rw [hv]
      ring
    have hvalues := hcert (perturb h Y Z) hj
    funext i j
    have hv := hvalues (Sum.inl i) (Sum.inr j)
    rw [terminalValue_graphOf, terminalValue_graphOf, perturb_cast] at hv
    simp only [center] at hv
    apply Fin.ext
    exact_mod_cast (show ((Y i j).val : ℝ) = (Z i j).val by linarith)
  have hc := Fintype.card_le_of_injective transcript hinj
  rw [card_bounded] at hc
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using hc


/-- Answer transcripts padded to the indexed budget. No stop flag is needed:
for any fixed tree the prefix determines whether the execution stops. -/
private def paddedTrace {I A O : Type} [Inhabited A] (read : I → A) :
    {q : ℕ} → DTree I A O q → Fin q → A
  | 0, _ => Fin.elim0
  | _ + 1, Sum.inl _ => fun _ => default
  | _ + 1, Sum.inr (i, next) => Fin.cons (read i) (paddedTrace read (next (read i)))

private theorem paddedTrace_determines_eval {I A O : Type} [Inhabited A]
    {q : ℕ} (T : DTree I A O q) (r r' : I → A)
    (h : paddedTrace r T = paddedTrace r' T) : T.eval r = T.eval r' := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rcases T with o | ⟨i, next⟩
    · rfl
    · have hh : r i = r' i := by
        simpa [paddedTrace] using congrFun h (0 : Fin (q + 1))
      change (next (r i)).eval r = (next (r' i)).eval r'
      rw [← hh]
      apply ih
      funext k
      have hx := congrFun h k.succ
      simp only [paddedTrace, Fin.cons_succ] at hx
      rwa [← hh] at hx

/-- All ordered pair min-cut values, in the exact mathematical model. -/
abbrev AllPairs (a b : ℕ) := Vert a b → Vert a b → ℝ

def Good (X : Bounded a b W) (O : AllPairs a b) : Prop :=
  ∀ s t, O s t = terminalValue (graphOf X) s t

private theorem good_injective {X Y : Bounded a b W} {O : AllPairs a b}
    (hx : Good X O) (hy : Good Y O) : X = Y := by
  funext i j
  apply Fin.ext
  have h := (hx (Sum.inl i) (Sum.inr j)).symm.trans (hy (Sum.inl i) (Sum.inr j))
  simp only [terminalValue_graphOf, Nat.cast_inj] at h
  exact h

noncomputable def goodSet {q : ℕ}
    (T : DTree (Finset (Vert a b)) ℝ (AllPairs a b) q) : Finset (Bounded a b W) := by
  classical
  exact Finset.univ.filter fun X => Good X (T.eval (graphOf X).out)

/-- A q-query tree can succeed on at most the answer alphabet size to the qth
power many matrices, with exact real-oracle answers and outputs. -/
theorem deterministic_good_count {q : ℕ}
    (T : DTree (Finset (Vert a b)) ℝ (AllPairs a b) q) :
    (goodSet (W := W) T).card ≤ (a * b * W + 1) ^ q := by
  classical
  let decode : Fin (a * b * W + 1) → ℝ := fun r => (r.val : ℝ)
  let T' := T.mapAnswers decode
  let τ : goodSet (W := W) T → Fin q → Fin (a * b * W + 1) :=
    fun X => paddedTrace (code X.val) T'
  have heval (X : Bounded a b W) : T'.eval (code X) = T.eval (graphOf X).out := by
    have h : decode ∘ code X = (graphOf X).out :=
      funext fun S => (out_graphOf_eq_code X S).symm
    unfold DTree.eval
    rw [DTree.run_mapAnswers, h]
  have hτ : Function.Injective τ := by
    intro X Y h
    have he := paddedTrace_determines_eval T' (code X.val) (code Y.val) h
    rw [heval, heval] at he
    apply Subtype.ext
    have hx := (Finset.mem_filter.mp (show X.val ∈ goodSet T from X.property)).2
    have hy := (Finset.mem_filter.mp (show Y.val ∈ goodSet T from Y.property)).2
    exact good_injective hx (he ▸ hy)
  have h := Fintype.card_le_of_injective τ hτ
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using h

/-- Deterministic lower bound with the exact finite alphabet, including W=0,1. -/
theorem deterministic_allPairs_count {q : ℕ}
    (T : DTree (Finset (Vert a b)) ℝ (AllPairs a b) q)
    (hT : T.Solves (fun X : Bounded a b W => (graphOf X).out) Good) :
    (W + 1) ^ (a * b) ≤ (a * b * W + 1) ^ q := by
  classical
  have h : goodSet (W := W) T = Finset.univ := by
    ext X
    simp [goodSet, hT X]
  rw [← card_bounded, ← Finset.card_univ, ← h]
  exact deterministic_good_count T

/-- The same counting bound for the repository's native randomized trees, with
per-input success at least 1−ε. No finite random-seed restriction. -/
theorem randomized_allPairs_count {q : ℕ}
    (T : RTree (Finset (Vert a b)) ℝ (AllPairs a b) q) (ε : ℝ)
    (hT : T.SolvesWithError (fun X : Bounded a b W => (graphOf X).out) Good ε) :
    (1 - ε) * ((W + 1 : ℕ) : ℝ) ^ (a * b) ≤ ((a * b * W + 1 : ℕ) : ℝ) ^ q := by
  classical
  obtain ⟨D, hD, -⟩ := RTree.exists_dtree_ge T
    (fun X : Bounded a b W => (graphOf X).out) Good Finset.univ (fun _ => 1) (fun _ => zero_le_one)
  simp only [one_mul] at hD
  have hgood : ∑ X : Bounded a b W,
      (RTree.ofDeterministic D).successProb (graphOf X).out (Good X) =
      ((goodSet (W := W) D).card : ℝ) := by
    simp_rw [RTree.successProb_ofDeterministic, RTree.goodInd]
    rw [← Finset.sum_filter]
    simp [goodSet]
  have htotal : (1 - ε) * (Fintype.card (Bounded a b W) : ℝ) ≤
      ∑ X : Bounded a b W, T.successProb (graphOf X).out (Good X) := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset (Bounded a b W)))
        (fun X _ => hT X))
  rw [card_bounded, Nat.cast_pow] at htotal
  rw [hgood] at hD
  exact htotal.trans (hD.trans (by exact_mod_cast deterministic_good_count (W := W) D))


private theorem log_ratio_of_pow_le {A B m q : ℕ} (hA : 0 < A) (hB : 1 < B)
    (h : A ^ m ≤ B ^ q) :
    (m : ℝ) * Real.log A / Real.log B ≤ (q : ℝ) := by
  have hp : (0 : ℝ) < (A : ℝ) ^ m := pow_pos (by exact_mod_cast hA) _
  have hrl : (A : ℝ) ^ m ≤ (B : ℝ) ^ q := by exact_mod_cast h
  have hl := Real.log_le_log hp hrl
  rw [Real.log_pow, Real.log_pow] at hl
  exact (div_le_iff₀ (Real.log_pos (by exact_mod_cast hB))).2 hl

/-- Usual logarithmic form of the deterministic precision bound. -/
theorem deterministic_allPairs_log {q : ℕ}
    (T : DTree (Finset (Vert a b)) ℝ (AllPairs a b) q)
    (hT : T.Solves (fun X : Bounded a b W => (graphOf X).out) Good)
    (h : 0 < a * b * W) :
    ((a * b : ℕ) : ℝ) * Real.log ((W + 1 : ℕ) : ℝ) /
      Real.log ((a * b * W + 1 : ℕ) : ℝ) ≤ (q : ℝ) :=
  log_ratio_of_pow_le (by omega) (by omega) (deterministic_allPairs_count T hT)

/-- Usual logarithmic form of the native bounded-error precision bound. -/
theorem randomized_allPairs_log {q : ℕ}
    (T : RTree (Finset (Vert a b)) ℝ (AllPairs a b) q) (ε : ℝ)
    (hT : T.SolvesWithError (fun X : Bounded a b W => (graphOf X).out) Good ε)
    (hε : ε < 1) (h : 0 < a * b * W) :
    (Real.log (1 - ε) + ((a * b : ℕ) : ℝ) * Real.log ((W + 1 : ℕ) : ℝ)) /
      Real.log ((a * b * W + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by
  have hp : (0 : ℝ) < ((W + 1 : ℕ) : ℝ) ^ (a * b) := by positivity
  have hl := Real.log_le_log (mul_pos (sub_pos.mpr hε) hp) (randomized_allPairs_count T ε hT)
  rw [Real.log_mul (sub_ne_zero.mpr hε.ne') hp.ne', Real.log_pow, Real.log_pow] at hl
  apply (div_le_iff₀ (Real.log_pos ?_)).2 hl
  exact_mod_cast (show 1 < a * b * W + 1 by omega)

/-- Logarithmic certificate bound at a centered integer input, e.g. M=W/2. -/
theorem bounded_center_certificate_log {M : ℕ} (h : M + M ≤ W)
    (Q : Finset (Finset (Vert a b)))
    (hcert : IsBoundedAllPairsCertificate (center M (show M ≤ W by omega)) Q)
    (hm : 0 < a * b * M) :
    ((a * b : ℕ) : ℝ) * Real.log ((M + 1 : ℕ) : ℝ) /
      Real.log ((a * b * M + 1 : ℕ) : ℝ) ≤ (Q.card : ℝ) :=
  log_ratio_of_pow_le (by omega) (by omega) (bounded_center_certificate_count h Q hcert)

abbrev RealEntries (a b : ℕ) := Fin a → Fin b → ℝ

theorem rectangle_add (X Y : RealEntries a b) (S : Finset (Vert a b)) :
    rectangle (X + Y) S = rectangle X S + rectangle Y S := by
  unfold rectangle
  have hpoint (i : Fin a) (j : Fin b) :
      (if Sum.inl i ∈ S ∧ Sum.inr j ∉ S then (X + Y) i j else 0) =
        (if Sum.inl i ∈ S ∧ Sum.inr j ∉ S then X i j else 0) +
        (if Sum.inl i ∈ S ∧ Sum.inr j ∉ S then Y i j else 0) := by
    by_cases h : Sum.inl i ∈ S ∧ Sum.inr j ∉ S <;> simp [h]
  simp_rw [hpoint, sum_add_distrib]

theorem rectangle_smul (c : ℝ) (X : RealEntries a b) (S : Finset (Vert a b)) :
    rectangle (c • X) S = c * rectangle X S := by
  unfold rectangle
  have hpoint (i : Fin a) (j : Fin b) :
      (if Sum.inl i ∈ S ∧ Sum.inr j ∉ S then (c • X) i j else 0) =
        c * (if Sum.inl i ∈ S ∧ Sum.inr j ∉ S then X i j else 0) := by
    by_cases h : Sum.inl i ∈ S ∧ Sum.inr j ∉ S <;> simp [h]
  simp_rw [hpoint, ← mul_sum]

def linearTrace (Q : Finset (Finset (Vert a b))) : RealEntries a b →ₗ[ℝ] (Q → ℝ) where
  toFun X S := rectangle X S.val
  map_add' X Y := funext fun S => rectangle_add X Y S.val
  map_smul' c X := funext fun S => rectangle_smul c X S.val

private noncomputable def openCenter : RealEntries a b := fun _ _ => 3 / 2

/-- Known complete bipartite support, and all nonzero capacities strictly between
one and two. -/
def IsOpenBoxCertificate (Q : Finset (Finset (Vert a b))) : Prop :=
  ∀ (X : RealEntries a b) (hX : ∀ i j, 1 < X i j ∧ X i j < 2),
    Consistent (digraph openCenter (fun _ _ => by norm_num [openCenter]))
      (digraph X (fun i j => zero_le_one.trans (hX i j).1.le)) Q →
    ∀ s t : Vert a b, terminalValue (digraph X (fun i j => zero_le_one.trans (hX i j).1.le)) s t =
      terminalValue (digraph openCenter (fun _ _ => by norm_num [openCenter])) s t

/-- Exact quadratic-dimensional lower bound even within a public support and a
strict weight-ratio-two box. The argument works for input-chosen certificates. -/
theorem openBox_center_certificate_count (Q : Finset (Finset (Vert a b)))
    (hcert : IsOpenBoxCertificate Q) : a * b ≤ Q.card := by
  have hinj : Function.Injective (linearTrace Q) := by
    intro X Y hXY
    let D : RealEntries a b := X - Y
    let L : ℝ := ∑ i : Fin a, ∑ j : Fin b, |D i j|
    have hL : 0 ≤ L := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
    have hLbound (i : Fin a) (j : Fin b) : |D i j| ≤ L := calc
      _ ≤ ∑ l : Fin b, |D i l| := single_le_sum (fun k (_ : k ∈ Finset.univ) => abs_nonneg _) (mem_univ j)
      _ ≤ L := single_le_sum (f := fun k => ∑ l : Fin b, |D k l|)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)
    let δ : ℝ := 1 / (2 * (L + 1))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hδL : δ * L < 1 / 2 := by
      dsimp [δ]
      rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity : 0 < 2 * (L + 1))]
      linarith
    let Z : RealEntries a b := openCenter + δ • D
    have hZ (i : Fin a) (j : Fin b) : 1 < Z i j ∧ Z i j < 2 := by
      have hh := (abs_le.mp (hLbound i j))
      change 1 < 3 / 2 + δ * D i j ∧ 3 / 2 + δ * D i j < 2
      have hlo := mul_le_mul_of_nonneg_left hh.1 hδ.le
      have hhi := mul_le_mul_of_nonneg_left hh.2 hδ.le
      rw [mul_neg] at hlo
      constructor <;> linarith
    have hD : linearTrace Q D = 0 := by
      simp [D, map_sub, hXY]
    have hZtrace : linearTrace Q Z = linearTrace Q openCenter := by
      simp [Z, hD]
    have hcons : Consistent (digraph openCenter (fun _ _ => by norm_num [openCenter]))
        (digraph Z (fun i j => zero_le_one.trans (hZ i j).1.le)) Q := by
      intro S hS
      simp only [out_digraph]
      exact congrFun hZtrace ⟨S, hS⟩
    have hvals := hcert Z hZ hcons
    funext i j
    have hv := hvals (Sum.inl i) (Sum.inr j)
    simp only [terminalValue_digraph_cell] at hv
    change (3 / 2 : ℝ) + δ * (X i j - Y i j) = 3 / 2 at hv
    have hz : δ * (X i j - Y i j) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hδ.ne')
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  change Module.finrank ℝ (Fin a → Fin b → ℝ) ≤ Module.finrank ℝ (Q → ℝ) at hdim
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hdim
  simpa [Module.finrank_pi_fintype, Module.finrank_fintype_fun_eq_card, Nat.mul_comm] using hdim

#print axioms deterministic_allPairs_log
#print axioms randomized_allPairs_log
#print axioms openBox_center_certificate_count

#print axioms deterministic_allPairs_count
#print axioms randomized_allPairs_count

#print axioms terminalValue_digraph_cell
#print axioms bounded_center_certificate_count

end CutQueryComplexity.Cut48.Precision
