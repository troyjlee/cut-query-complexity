import CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower.HardFamily
import CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower.Oracle
import CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower.PairLaw
import CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower.HardModel

set_option autoImplicit false

/-! # The three-layer graphs as a phase model

`simpleModel N` is the `PhaseModel` of the hard family on the torus with one coordinate per
**oriented** pair, at the modulus `q = N² + 1` of the native answer alphabet. A query with address
`S` and Fourier index `ℓ` has the exponent matrix `D_ij = 2 ℓ Σ_a x_ai (x_aj - x_{a+1,j})`. It
translates the oriented coordinate `(i, j)`, `i ≠ j`, by `D_ij`, and multiplies mark `i` by
`χ(-D_ii)`.

`inPhase_simple`: on the legal input of `H`, with mark `c`, the phase of every label is the phase
of the true cut table of the hard graph.
-/

open scoped Matrix
open QuantumQueryComplexity
open CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower

namespace CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower

noncomputable section
open scoped Classical

section Orient

variable {n : ℕ}

/-- The ordered pair of an unordered pair and an orientation. -/
def orient (x : UPair n × Bool) : Fin n × Fin n :=
  if x.2 = true then (x.1.1.2, x.1.1.1) else (x.1.1.1, x.1.1.2)

theorem orient_ne (x : UPair n × Bool) : (orient x).1 ≠ (orient x).2 := by
  obtain ⟨⟨⟨i, j⟩, h⟩, b⟩ := x
  have hne : i ≠ j := ne_of_lt h
  cases b
  · simpa [orient] using hne
  · simpa [orient] using hne.symm

/-- Oriented pairs are the ordered pairs of distinct indices. -/
def orientEquiv : UPair n × Bool ≃ Pairs n where
  toFun x := ⟨orient x, orient_ne x⟩
  invFun p :=
    if h : p.1.1 < p.1.2 then (⟨p.1, h⟩, false)
    else (⟨(p.1.2, p.1.1), lt_of_le_of_ne (not_lt.mp h) (Ne.symm p.2)⟩, true)
  left_inv := by
    rintro ⟨⟨⟨i, j⟩, h⟩, b⟩
    cases b
    · simp [orient, h]
    · have h' : ¬ j < i := not_lt_of_gt h
      simp [orient, h']
  right_inv := by
    rintro ⟨⟨i, j⟩, h⟩
    by_cases hij : i < j
    · simp [orient, hij]
    · simp [orient, hij]

/-- A sum over oriented pairs is the off-diagonal double sum. -/
theorem sum_orient {R : Type} [AddCommMonoid R] (G : Fin n → Fin n → R) :
    ∑ x : UPair n × Bool, G (orient x).1 (orient x).2 =
      ∑ i, ∑ j, if i ≠ j then G i j else 0 := by
  have h₁ : ∑ x : UPair n × Bool, G (orient x).1 (orient x).2 =
      ∑ p : Pairs n, G p.1.1 p.1.2 :=
    Equiv.sum_comp orientEquiv (fun p : Pairs n => G p.1.1 p.1.2)
  rw [h₁, ← Fintype.sum_prod_type' (f := fun i j => if i ≠ j then G i j else 0),
    ← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter fun x : Fin n × Fin n => x.1 ≠ x.2)
    (p := fun x => x.1 ≠ x.2) (by simp) (fun x => G x.1 x.2)).symm

end Orient

variable (N : ℕ)

/-- The modulus: the size of the native answer alphabet of a simple graph. -/
abbrev qS (N : ℕ) : ℕ := 1 * N * N + 1

/-- The torus, with one coordinate for each oriented pair. -/
abbrev STorus (N : ℕ) := UPair (N / 6) × Bool → ZMod (qS N)

/-- A label: an address (or idle) and a Fourier index. -/
abbrev SLab (N : ℕ) := Option (Finset (Fin N)) × ZMod (qS N)

variable {N}

/-- The first factor `2 ℓ x_ai` of the exponent of a label. -/
def uFac (l : SLab N) (a : Fin 3) (i : Fin (N / 6)) : ZMod (qS N) :=
  match l.1 with
  | none => 0
  | some S => 2 * l.2 * ((xbit S (.inl (a, i)) : ℤ) : ZMod (qS N))

/-- The second factor `x_aj - x_{a+1,j}` of the exponent of a label. -/
def vFac (l : SLab N) (a : Fin 3) (j : Fin (N / 6)) : ZMod (qS N) :=
  match l.1 with
  | none => 0
  | some S => ((xbit S (.inl (a, j)) - xbit S (.inl (a + 1, j)) : ℤ) : ZMod (qS N))

/-- The exponent matrix `D_ij` of a label. -/
def dCoef (l : SLab N) (i j : Fin (N / 6)) : ZMod (qS N) := ∑ a : Fin 3, uFac l a i * vFac l a j

theorem dCoef_some (S : Finset (Fin N)) (ℓ : ZMod (qS N)) (i j : Fin (N / 6)) :
    dCoef ((some S, ℓ) : SLab N) i j = 2 * ℓ * ((Xcoef S i j : ℤ) : ZMod (qS N)) := by
  simp only [dCoef, uFac, vFac, Xcoef]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem dCoef_none (ℓ : ZMod (qS N)) (i j : Fin (N / 6)) :
    dCoef ((none, ℓ) : SLab N) i j = 0 := by
  simp [dCoef, uFac]

/-- The exponent of the phase common to all inputs. -/
def baseVal (l : SLab N) : ZMod (qS N) :=
  (match l.1 with
    | none => 0
    | some S => l.2 * ((baseCut S : ℤ) : ZMod (qS N))) + ∑ i, dCoef l i i

variable (N)

/-- **The hard family as a phase model.** -/
def simpleModel : PhaseModel (STorus N) (SLab N) (Fin (N / 6)) where
  shift l := fun x => dCoef l (orient x).1 (orient x).2
  base l := ZMod.stdAddChar (baseVal l)
  mark l i := ZMod.stdAddChar (-dCoef l i i)
  norm_base _ := norm_stdAddChar _
  norm_mark _ _ := norm_stdAddChar _

variable {N}

/-- The legal point of the torus of an input. -/
def castH (H : UPair (N / 6) → Fin 3) : STorus N := fun x => symVec (H x.1) x.2

/-- The coordinate of a legal input is the entry of `B` at the oriented pair. -/
theorem castH_eq_offB (H : UPair (N / 6) → Fin 3) (x : UPair (N / 6) × Bool) :
    castH H x = ((offB H (orient x).1 (orient x).2 : ℤ) : ZMod (qS N)) := by
  obtain ⟨⟨⟨i, j⟩, h⟩, b⟩ := x
  cases b
  · simp only [castH, orient, Bool.false_eq_true, ite_false, offB, h, dite_true, symVec]
    by_cases hs : H ⟨(i, j), h⟩ = 1
    · simp [hs]
    · simp [hs]
  · have h' : ¬ j < i := not_lt_of_gt h
    simp only [castH, orient, ite_true, offB, h, h', dite_true, dite_false, symVec]
    by_cases hs : H ⟨(i, j), h⟩ = 2
    · simp [hs]
    · simp [hs]

/-- **The signed cut identity in `ℤ/q`.** On a legal input the phase of a label is the character of
the Fourier index times the true cut. -/
theorem inPhase_simple (H : UPair (N / 6) → Fin 3) (c : Option (Fin (N / 6)))
    (l : SLab N) :
    inPhase (simpleModel N) (castH H) c l =
      phaseOf (simpleRead (hardSimple N H c)) l := by
  obtain ⟨_ | S, ℓ⟩ := l
  · -- the idle label
    have hzero : pair (fun x => dCoef ((none, ℓ) : SLab N) (orient x).1 (orient x).2)
        (castH H) = 0 := by
      simp [pair, dCoef_none]
    have hbase : baseVal ((none, ℓ) : SLab N) = 0 := by
      simp [baseVal, dCoef_none]
    cases c with
    | none =>
        simp only [inPhase, PhaseModel.phase, simpleModel, hzero, hbase, phaseOf]
        simp
    | some b =>
        simp [inPhase, PhaseModel.phase, simpleModel, hbase, phaseOf, dCoef_none, pair]
  · -- an address
    set D := dCoef ((some S, ℓ) : SLab N) with hD
    have hval : WeightedGlobalMinCut.Lower.toZ (simpleRead (hardSimple N H c) S) =
        ((((CutQueryComplexity.SimpleGraph.toCapacity (hardSimple N H c)).cut S : ℕ) : ℤ) :
          ZMod (qS N)) := by
      push_cast
      rfl
    have hcut := hardGraph_cut H c S
    have hpair : pair (fun x => D (orient x).1 (orient x).2) (castH H) =
        ∑ i, ∑ j, if i ≠ j then ((offB H i j : ℤ) : ZMod (qS N)) * D i j else 0 := by
      rw [← sum_orient (fun i j => ((offB H i j : ℤ) : ZMod (qS N)) * D i j)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [castH_eq_offB]
      ring
    have hsplit : ∑ i, ∑ j, ((Bmat H c i j : ℤ) : ZMod (qS N)) * D i j =
        (∑ i, ∑ j, if i ≠ j then ((offB H i j : ℤ) : ZMod (qS N)) * D i j else 0) +
          ∑ i, D i i - ∑ i, if c = some i then D i i else 0 := by
      have hpt : ∀ i, ∑ j, ((Bmat H c i j : ℤ) : ZMod (qS N)) * D i j =
          (∑ j, if i ≠ j then ((offB H i j : ℤ) : ZMod (qS N)) * D i j else 0) +
            D i i - (if c = some i then D i i else 0) := by
        intro i
        have hj : ∀ j, ((Bmat H c i j : ℤ) : ZMod (qS N)) * D i j =
            (if i ≠ j then ((offB H i j : ℤ) : ZMod (qS N)) * D i j else 0) +
              (if j = i then D i i - (if c = some i then D i i else 0) else 0) := by
          intro j
          by_cases hij : i = j
          · subst hij
            by_cases hc : c = some i <;> simp [Bmat, hc]
          · have hji : ¬ j = i := fun h => hij h.symm
            simp [Bmat, hij, hji]
        simp only [hj, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      simp only [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hexp : (ℓ * ((baseCut S : ℤ) : ZMod (qS N))) + ∑ i, D i i
        - (∑ i, if c = some i then D i i else 0) +
        pair (fun x => D (orient x).1 (orient x).2) (castH H) =
        ℓ * WeightedGlobalMinCut.Lower.toZ (simpleRead (hardSimple N H c) S) := by
      rw [hval, hcut, hpair]
      have hdouble : ℓ * (((baseCut S + 2 * ∑ i, ∑ j, Bmat H c i j * Xcoef S i j : ℤ)) :
          ZMod (qS N)) = ℓ * ((baseCut S : ℤ) : ZMod (qS N)) +
            ∑ i, ∑ j, ((Bmat H c i j : ℤ) : ZMod (qS N)) * D i j := by
        push_cast
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hD, dCoef_some]
        ring
      rw [hdouble, hsplit]
      ring
    have hbase : baseVal ((some S, ℓ) : SLab N) =
        ℓ * ((baseCut S : ℤ) : ZMod (qS N)) + ∑ i, D i i := rfl
    simp only [phaseOf]
    rw [← hexp]
    cases c with
    | none =>
        simp only [inPhase, PhaseModel.phase, simpleModel]
        rw [← AddChar.map_add_eq_mul, hbase]
        congr 1
        simp only [reduceCtorEq, ite_false, Finset.sum_const_zero, sub_zero]
        rfl
    | some b =>
        simp only [inPhase, PhaseModel.phase, simpleModel]
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, hbase]
        congr 1
        have hmk : (∑ i, if some b = some i then D i i else 0) = D b b := by
          simp
        rw [hmk]
        change ℓ * ((baseCut S : ℤ) : ZMod (qS N)) + ∑ i, D i i + -D b b +
          pair (fun x => D (orient x).1 (orient x).2) (castH H) = _
        ring

end

end CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower
