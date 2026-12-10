import CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower.TriangularLaw
import CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower.PhaseOracle

set_option autoImplicit false

/-! # The hard graphs as a phase model

`hardModel n M` is the `PhaseModel` of the hard family on the torus of nuisance variables, at the
modulus `q = 13 M n² + 1` of the native answer alphabet. A query with address `S` and Fourier index
`ℓ` translates the coordinate `(i, j)` by `2 ℓ u_i(S) v_j(S)` and multiplies mark `a` by
`χ(-2 ℓ u_a(S) v_a(S))`. `inPhase_some` is the signed cut identity read in `ℤ/q`.

`hard_diameter`: for points of total energy at most `B`, with `B ≥ 1`, the diagonal phases of two
compatible histories of length `k` are at squared distance `O(B k log q)`.
-/

open scoped Matrix
open QuantumQueryComplexity

namespace CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower

noncomputable section

namespace PhaseModel

/-- A reachable phase vector is the phase of an explicit history. -/
theorem reach_spec {𝕋 Lab ι : Type} [AddCommGroup 𝕋] [Fintype ι] (D : PhaseModel 𝕋 Lab ι)
    (G : Set 𝕋) (k : ℕ) (η : 𝕋) (z : ι → ℂ) (hz : z ∈ D.reach G k η) :
    ∃ h : Fin k → Lab, (η - ∑ r, D.shift (h r)) ∈ G ∧ z = fun i => ∏ r, D.mark (h r) i := by
  induction k generalizing η z with
  | zero =>
      obtain ⟨hη, rfl⟩ := hz
      refine ⟨Fin.elim0, by simpa using hη, ?_⟩
      funext i
      simp
  | succ k ih =>
      obtain ⟨l, z₀, hz₀, rfl⟩ := Set.mem_iUnion.mp hz
      obtain ⟨h, hG, rfl⟩ := ih _ _ hz₀
      refine ⟨Fin.snoc (α := fun _ => Lab) h l, ?_, ?_⟩
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have e : η - (∑ r, D.shift (h r) + D.shift l) = η - D.shift l - ∑ r, D.shift (h r) := by
          abel
        rwa [e]
      · funext i
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        ring

end PhaseModel

variable (n M : ℕ)

/-- The modulus: the size of the native answer alphabet at capacity `13 M`. -/
abbrev Qm (n M : ℕ) : ℕ := 13 * M * n * n + 1

/-- The torus of nuisance variables. -/
abbrev HTorus (n M : ℕ) := Pairs (n / 4) → ZMod (Qm n M)

/-- A label: an address (or idle) and a Fourier index. -/
abbrev HLab (n M : ℕ) := Option (Finset (Fin n)) × ZMod (Qm n M)

variable {n M}

/-- The left factor `2 ℓ u_i(S)` of a label. -/
def uCoef (l : HLab n M) (i : Fin (n / 4)) : ZMod (Qm n M) :=
  match l.1 with
  | none => 0
  | some S => 2 * l.2 * ((uS i S : ℤ) : ZMod (Qm n M))

/-- The right factor `v_j(S)` of a label. -/
def vCoef (l : HLab n M) (j : Fin (n / 4)) : ZMod (Qm n M) :=
  match l.1 with
  | none => 0
  | some S => ((vS j S : ℤ) : ZMod (Qm n M))

/-- The exponent of the phase common to all inputs. -/
def baseVal (l : HLab n M) : ZMod (Qm n M) :=
  match l.1 with
  | none => 0
  | some S => l.2 * (((10 * M + 1) * (S.card * Sᶜ.card) : ℕ) : ZMod (Qm n M))

variable (n M)

/-- **The hard family as a phase model.** -/
def hardModel : PhaseModel (HTorus n M) (HLab n M) (Fin (n / 4)) where
  shift l := fun p => uCoef l p.1.1 * vCoef l p.1.2
  base l := ZMod.stdAddChar (baseVal l)
  mark l i := ZMod.stdAddChar (-(uCoef l i * vCoef l i))
  norm_base _ := norm_stdAddChar _
  norm_mark _ _ := norm_stdAddChar _

variable {n M}

/-- A legal nuisance table as a point of the torus. -/
def castT (u : Pairs (n / 4) → Fin (M + 1)) : HTorus n M :=
  fun p => ((u p).val : ZMod (Qm n M))

/-- **The signed cut identity in `ℤ/q`.** On a legal input, the phase of a label is the character
of the Fourier index times the true cut value. -/
theorem inPhase_some (hM : 1 ≤ M) (u : Pairs (n / 4) → Fin (M + 1)) (c : Option (Fin (n / 4)))
    (S : Finset (Fin n)) (ℓ : ZMod (Qm n M)) :
    inPhase (hardModel n M) (castT u) c ((some S, ℓ) : HLab n M) =
      ZMod.stdAddChar (ℓ * toZ (capacityRead (hardGraph hM u c) S)) := by
  have hval : toZ (capacityRead (hardGraph hM u c) S) =
      (((hardGraph hM u c).cut S : ℕ) : ZMod (Qm n M)) := rfl
  have hint : (((hardGraph hM u c).cut S : ℕ) : ZMod (Qm n M)) =
      (((((hardGraph hM u c).cut S : ℕ) : ℤ)) : ZMod (Qm n M)) := by
    push_cast
    rfl
  have hpair : pair (fun p : Pairs (n / 4) => uCoef ((some S, ℓ) : HLab n M) p.1.1 *
      vCoef ((some S, ℓ) : HLab n M) p.1.2) (castT u) =
      ℓ * (2 * ∑ p : Pairs (n / 4), ((u p).val : ZMod (Qm n M)) *
        (((uS p.1.1 S : ℤ) : ZMod (Qm n M)) * ((vS p.1.2 S : ℤ) : ZMod (Qm n M)))) := by
    simp only [pair, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [uCoef, vCoef, castT]
    ring
  have hbase : baseVal ((some S, ℓ) : HLab n M) =
      ℓ * (((10 * M + 1) * (S.card * Sᶜ.card) : ℕ) : ZMod (Qm n M)) := rfl
  have hu : ∀ b, uCoef ((some S, ℓ) : HLab n M) b = 2 * ℓ * ((uS b S : ℤ) : ZMod (Qm n M)) :=
    fun _ => rfl
  have hv : ∀ b, vCoef ((some S, ℓ) : HLab n M) b = ((vS b S : ℤ) : ZMod (Qm n M)) :=
    fun _ => rfl
  rw [hval, hint]
  cases c with
  | none =>
      have hcut := hardGraph_cut hM u none S
      simp only [reduceCtorEq, ite_false, Finset.sum_const_zero, mul_zero, sub_zero] at hcut
      rw [hcut]
      simp only [inPhase, PhaseModel.phase, hardModel]
      rw [← AddChar.map_add_eq_mul, hpair, hbase]
      congr 1
      push_cast
      ring
  | some b =>
      have hcut := hardGraph_cut hM u (some b) S
      simp only [Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hcut
      rw [hcut]
      simp only [inPhase, PhaseModel.phase, hardModel]
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, hpair, hbase, hu, hv]
      congr 1
      push_cast
      ring

/-- On the idle label the phase is trivial. -/
theorem inPhase_none (U : HTorus n M) (c : Option (Fin (n / 4))) (ℓ : ZMod (Qm n M)) :
    inPhase (hardModel n M) U c ((none, ℓ) : HLab n M) = 1 := by
  have hzero : pair (fun p : Pairs (n / 4) => uCoef ((none, ℓ) : HLab n M) p.1.1 *
      vCoef ((none, ℓ) : HLab n M) p.1.2) U = 0 := by
    simp [pair, uCoef]
  cases c with
  | none =>
      simp only [inPhase, PhaseModel.phase, hardModel, hzero, AddChar.map_zero_eq_one, mul_one]
      simp [baseVal]
  | some b =>
      simp only [inPhase, PhaseModel.phase, hardModel, hzero, AddChar.map_zero_eq_one, mul_one]
      simp [baseVal, uCoef]

/-- `|1 - χ(a - b)|² ≤ 2 |1 - χ(a)|² + 2 |1 - χ(b)|²`. -/
theorem sq_norm_one_sub_chi_sub {q : ℕ} [NeZero q] (a b : ZMod q) :
    ‖1 - (ZMod.stdAddChar (a - b) : ℂ)‖ ^ 2 ≤
      2 * ‖1 - (ZMod.stdAddChar a : ℂ)‖ ^ 2 + 2 * ‖1 - (ZMod.stdAddChar b : ℂ)‖ ^ 2 := by
  have hb : ‖(ZMod.stdAddChar b : ℂ)‖ = 1 := norm_stdAddChar b
  have hsplit : (ZMod.stdAddChar a : ℂ) = ZMod.stdAddChar (a - b) * ZMod.stdAddChar b := by
    rw [← AddChar.map_add_eq_mul, sub_add_cancel]
  have hle : ‖1 - (ZMod.stdAddChar (a - b) : ℂ)‖ ≤
      ‖1 - (ZMod.stdAddChar a : ℂ)‖ + ‖1 - (ZMod.stdAddChar b : ℂ)‖ := by
    have e : (1 - (ZMod.stdAddChar (a - b) : ℂ)) * ZMod.stdAddChar b =
        (1 - ZMod.stdAddChar a) - (1 - ZMod.stdAddChar b) := by
      rw [hsplit]
      ring
    calc ‖1 - (ZMod.stdAddChar (a - b) : ℂ)‖
        = ‖(1 - (ZMod.stdAddChar (a - b) : ℂ)) * ZMod.stdAddChar b‖ := by
          rw [norm_mul, hb, mul_one]
      _ = ‖(1 - (ZMod.stdAddChar a : ℂ)) - (1 - ZMod.stdAddChar b)‖ := by rw [e]
      _ ≤ _ := norm_sub_le _ _
  have h₀ := norm_nonneg (1 - (ZMod.stdAddChar (a - b) : ℂ))
  have h₁ := norm_nonneg (1 - (ZMod.stdAddChar a : ℂ))
  have h₂ := norm_nonneg (1 - (ZMod.stdAddChar b : ℂ))
  nlinarith [sq_nonneg (‖1 - (ZMod.stdAddChar a : ℂ)‖ - ‖1 - (ZMod.stdAddChar b : ℂ)‖)]

/-- A double sum over a subset, off the diagonal, is at most the sum over ordered pairs. -/
theorem sum_offDiag_le {m : ℕ} (f : Fin m → Fin m → ℝ) (hf : ∀ i j, 0 ≤ f i j)
    (S : Finset (Fin m)) :
    ∑ i ∈ S, ∑ j ∈ S, (if i ≠ j then f i j else 0) ≤ ∑ p : Pairs m, f p.1.1 p.1.2 := by
  have hnn : ∀ i j : Fin m, 0 ≤ (if i ≠ j then f i j else 0) := fun i j => by
    split_ifs
    · exact hf i j
    · exact le_rfl
  have h₁ : ∑ i ∈ S, ∑ j ∈ S, (if i ≠ j then f i j else 0) ≤
      ∑ i, ∑ j, (if i ≠ j then f i j else 0) := by
    calc ∑ i ∈ S, ∑ j ∈ S, (if i ≠ j then f i j else 0)
        ≤ ∑ i ∈ S, ∑ j, (if i ≠ j then f i j else 0) :=
          Finset.sum_le_sum fun i _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hnn i j
      _ ≤ ∑ i, ∑ j, (if i ≠ j then f i j else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun i _ _ => Finset.sum_nonneg fun j _ => hnn i j
  have h₂ : ∑ i, ∑ j, (if i ≠ j then f i j else 0) = ∑ p : Pairs m, f p.1.1 p.1.2 := by
    rw [← Fintype.sum_prod_type' (f := fun i j => if i ≠ j then f i j else 0), ← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter fun x : Fin m × Fin m => x.1 ≠ x.2)
      (p := fun x => x.1 ≠ x.2) (by simp) (fun x => f x.1 x.2))
  exact h₁.trans h₂.le

/-- **The diagonal diameter.** For a cutoff `B ≥ 1`: if two histories of length `k` are compatible
with one point, with starts of total energy at most `B`, then their diagonal phase vectors are at
squared distance at most `C (4B) (2k) log q`, where `C` is the constant of `diagonal_phase_le`.
(The cutoff is needed: at `B = 0` the bound is `0`, but distinct histories can still have different
diagonal phases.) -/
theorem hard_diameter {C : ℝ}
    (hC : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (p q : ℕ) [NeZero q], 2 ≤ q →
      ∀ (u v : ι → Fin p → ZMod q) (J : ℝ), 1 ≤ J →
      (∀ S : Finset ι, ∑ i ∈ S, ∑ j ∈ S,
        (if i ≠ j then ‖1 - (ZMod.stdAddChar (u i ⬝ᵥ v j) : ℂ)‖ ^ 2 else 0) ≤ J * S.card) →
      ∑ i, ‖1 - (ZMod.stdAddChar (u i ⬝ᵥ v i) : ℂ)‖ ^ 2 ≤ C * J * p * Real.log q)
    (hq : 2 ≤ Qm n M) {B : ℝ} (hB : 1 ≤ B) (k : ℕ) (η : HTorus n M) {z z' : Fin (n / 4) → ℂ}
    (hz : z ∈ (hardModel n M).reach {ξ | energy ξ ≤ B} k η)
    (hz' : z' ∈ (hardModel n M).reach {ξ | energy ξ ≤ B} k η) :
    qNormSq (z - z') ≤ C * (4 * B) * ((k + k : ℕ) : ℝ) * Real.log (Qm n M : ℕ) := by
  obtain ⟨h, hG, rfl⟩ := (hardModel n M).reach_spec _ k η z hz
  obtain ⟨h', hG', rfl⟩ := (hardModel n M).reach_spec _ k η z' hz'
  set E : (Fin k → HLab n M) → Fin (n / 4) → Fin (n / 4) → ZMod (Qm n M) :=
    fun h i j => ∑ r, uCoef (h r) i * vCoef (h r) j with hE
  set uV : Fin (n / 4) → Fin (k + k) → ZMod (Qm n M) := fun i =>
    Fin.append (fun r => uCoef (h' r) i) (fun r => -uCoef (h r) i) with huV
  set vV : Fin (n / 4) → Fin (k + k) → ZMod (Qm n M) := fun j =>
    Fin.append (fun r => vCoef (h' r) j) (fun r => vCoef (h r) j) with hvV
  have hdot : ∀ i j, uV i ⬝ᵥ vV j = E h' i j - E h i j := by
    intro i j
    simp only [dotProduct, huV, hvV, hE, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
      neg_mul, Finset.sum_neg_distrib]
    ring
  set ξ : HTorus n M := η - ∑ r, (hardModel n M).shift (h r) with hξ
  set ξ' : HTorus n M := η - ∑ r, (hardModel n M).shift (h' r) with hξ'
  have hcoord : ∀ p : Pairs (n / 4), ξ p - ξ' p = E h' p.1.1 p.1.2 - E h p.1.1 p.1.2 := by
    intro p
    simp only [hξ, hξ', hE, Pi.sub_apply, Finset.sum_apply, hardModel]
    ring
  have hen : ∀ S : Finset (Fin (n / 4)), ∑ i ∈ S, ∑ j ∈ S,
      (if i ≠ j then ‖1 - (ZMod.stdAddChar (uV i ⬝ᵥ vV j) : ℂ)‖ ^ 2 else 0) ≤
        (4 * B) * S.card := by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    have hle : ∑ i ∈ S, ∑ j ∈ S,
        (if i ≠ j then ‖1 - (ZMod.stdAddChar (uV i ⬝ᵥ vV j) : ℂ)‖ ^ 2 else 0) ≤
        ∑ p : Pairs (n / 4), ‖1 - (ZMod.stdAddChar (uV p.1.1 ⬝ᵥ vV p.1.2) : ℂ)‖ ^ 2 :=
      sum_offDiag_le (fun i j => ‖1 - (ZMod.stdAddChar (uV i ⬝ᵥ vV j) : ℂ)‖ ^ 2)
        (fun _ _ => by positivity) S
    have hpairs : ∑ p : Pairs (n / 4), ‖1 - (ZMod.stdAddChar (uV p.1.1 ⬝ᵥ vV p.1.2) : ℂ)‖ ^ 2 ≤
        2 * energy ξ + 2 * energy ξ' := by
      simp only [energy, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [hdot, ← hcoord]
      exact sq_norm_one_sub_chi_sub _ _
    have h₁ : energy ξ ≤ B := hG
    have h₂ : energy ξ' ≤ B := hG'
    have hcard : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr hne
    nlinarith
  have hdiag := hC (Fin (n / 4)) (k + k) (Qm n M) hq uV vV (4 * B) (by linarith) hen
  refine le_trans (le_of_eq ?_) hdiag
  simp only [qNormSq, Pi.sub_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.normSq_eq_norm_sq, hdot]
  have hprod : ∀ g : Fin k → HLab n M,
      (∏ r, (hardModel n M).mark (g r) i) = ZMod.stdAddChar (-E g i i) := by
    intro g
    simp only [hE, ← Finset.sum_neg_distrib, stdAddChar_sum]
    rfl
  rw [hprod, hprod]
  have e : (ZMod.stdAddChar (-E h i i) : ℂ) - ZMod.stdAddChar (-E h' i i) =
      -(ZMod.stdAddChar (-E h' i i) * (1 - ZMod.stdAddChar (E h' i i - E h i i))) := by
    have hadd : (ZMod.stdAddChar (-E h i i) : ℂ) =
        ZMod.stdAddChar (-E h' i i) * ZMod.stdAddChar (E h' i i - E h i i) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [hadd]
    ring
  rw [e, norm_neg, norm_mul, norm_stdAddChar, one_mul]

end

end CutQueryComplexity.Quantum.WeightedGlobalMinCut.Lower
