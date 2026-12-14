import CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower.ZeroError.Certify
import QuantumQueryComplexity.Quantum.Stopping.Measured
import QuantumQueryComplexity.Quantum.Stopping.Program

set_option autoImplicit false

/-! # Expected query counts of zero-error algorithms

A zero-error algorithm is a `PrefixLaw` of `QuantumQueryComplexity` (`Quantum/Stopping`): a law of
the returned output by the number of queries, each finite cutoff of which is realized by one
fixed-budget algorithm, that terminates almost surely and never returns an incorrect output
(`PrefixLaw.ZeroError`). Its expected number of queries is in `ℝ≥0∞`. Measured computations with
persistent quantum memory and finite adaptive programs are instances (`MeasuredAlg.toPrefixLaw`,
`Prog.toPrefixLaw`).

The expectation is taken over the algorithm and over the **regular** inputs `hardInput hN h ∅`, with
`h` uniform. There are universal `c > 0` and `N₀` with, for all `N ≥ N₀`,

* **`zeroErrorValue_expected_lower`**: expected cost at least `c √(N / log(2N))` for the exact
  minimum-cut value;
* **`zeroErrorShore_expected_lower`**: the same for a minimum shore. The shore's cut is queried
  once more and compared with `d`, and the extra query is absorbed for large `N`;
* `zeroErrorGood_expected_lower`: the same for shore and value, with no extra query;
* `zeroErrorValue_stepLaw`: the value, when the realized prefixes have a second cutoff (`StepLaw`).

`zeroErrorValue_worst_case`, `zeroErrorShore_worst_case` are the worst-case forms on connected
simple graphs, and `zeroErrorValue_allGraphs`, `zeroErrorShore_allGraphs` the forms for algorithms
that are correct on **all** simple graphs; their expectation is still over the regular inputs.
-/

open scoped ENNReal
open CutQueryComplexity QuantumQueryComplexity

namespace CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower.ZeroError

noncomputable section
open scoped Classical

variable {N : ℕ}

/-- The expected number of queries on the regular inputs, averaged over the blocks. -/
def regularCost (hN : 272 ≤ N) {O : Type} [Fintype O] [DecidableEq O]
    (L : PrefixLaw (read N) O) : ℝ≥0∞ :=
  (∑ h : Noise (N / 8), L.expected (hardInput hN h ∅)) / (Fintype.card (Noise (N / 8)) : ℝ≥0∞)

/-- The lower bound `c √(N / log(2N))`. -/
def sqrtBound (c : ℝ) (N : ℕ) : ℝ := c * Real.sqrt ((N : ℝ) / Real.log (2 * (N : ℝ)))

/-- The uniform weight of a block assignment. -/
def unifWt (k : ℕ) : Noise k → ℝ≥0∞ := fun _ => ((Fintype.card (Noise k) : ℝ≥0∞))⁻¹

theorem card_Noise_ne_zero (k : ℕ) : (Fintype.card (Noise k) : ℝ≥0∞) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

theorem sum_unifWt (k : ℕ) : ∑ h, unifWt k h = 1 := by
  simp only [unifWt]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (card_Noise_ne_zero k) (ENNReal.natCast_ne_top _)

theorem regularCost_eq (hN : 272 ≤ N) {O : Type} [Fintype O] [DecidableEq O]
    (L : PrefixLaw (read N) O) :
    regularCost hN L = ∑ h, unifWt (N / 8) h * L.expected (hardInput hN h ∅) := by
  rw [regularCost]
  simp only [unifWt]
  rw [← Finset.mul_sum, ENNReal.div_eq_inv_mul]

/-- The two minimum-cut values differ. -/
theorem hardVal_ne {S : Finset (Fin (2 * (N / 8)))} (hS : Odd S.card) :
    hardVal N S ≠ degN N := by
  have hne : S ≠ ∅ := by
    rintro rfl
    simp at hS
  have := le_dP (N / 8)
  unfold hardVal degN
  rw [ite_eq_right hne]
  omega

theorem hardVal_empty : hardVal N ∅ = degN N := ite_eq_left rfl

/-- **From the fixed-budget bound to the expected cost.** If a stopping algorithm returns only
accepted outputs on the regular inputs and only rejected outputs on the inputs with an odd set of
switches, its expected cost on the regular inputs is at least `√(N / (C log 2N)) / 4`. -/
theorem expected_core {C : ℝ} (hC : 0 < C) (hN : 272 ≤ N)
    (hlb : ∀ (T : ℕ) (W : Type) [Fintype W] [DecidableEq W] (A : CutQAlg N 1 Bool W),
      CertifiesHigh (hardInput hN) A T → squareCost C N T)
    {O : Type} [Fintype O] [DecidableEq O] (L : StepLaw (read N) O) (acc : O → Bool)
    (hnull : ∀ h B s o, acc o = false → L.halted (hardInput hN h ∅) B s o = 0)
    (hbad : ∀ h S, Odd S.card → ∀ B s o, acc o = true → L.halted (hardInput hN h S) B s o = 0) :
    ENNReal.ofReal (Real.sqrt ((N : ℝ) / (C * Real.log (2 * (N : ℝ)))) / 4) ≤
      ∑ h, unifWt (N / 8) h * L.expected (hardInput hN h ∅) := by
  have hlam : 0 < Real.log (2 * (N : ℝ)) := by
    have := one_le_log_two_mul (N := N) (by omega)
    linarith
  refine L.le_avg_expected acc (unifWt (N / 8)) (sum_unifWt _) (fun h => hardInput hN h ∅)
    (fun G => ∃ h S, Odd S.card ∧ G = hardInput hN h S) hnull ?_ ?_
  · rintro x ⟨h, S, hS, rfl⟩ B s o ho
    exact hbad h S hS B s o ho
  · intro T P hP hcomp hsound
    obtain ⟨W, _, _, A, hA⟩ := hP
    have hcert : CertifiesHigh (hardInput hN) A T := by
      refine ⟨?_, fun S hS => ?_⟩
      · rw [highAvg]
        simp only [hA]
        refine hcomp.trans (le_of_eq ?_)
        simp only [unifWt, ENNReal.toReal_inv, ENNReal.toReal_natCast]
        rw [← Finset.mul_sum, div_eq_inv_mul]
      · rw [highAvg]
        simp only [hA]
        rw [Finset.sum_eq_zero fun h _ => hsound _ ⟨h, S, hS, rfl⟩, zero_div]
    have hcost := hlb T W A hcert
    unfold squareCost at hcost
    refine Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg T, ?_⟩
    rw [div_le_iff₀ (mul_pos hC hlam)]
    linarith

/-- `expected_core` for prefix laws. -/
theorem expected_core_prefix {C : ℝ} (hC : 0 < C) (hN : 272 ≤ N)
    (hlb : ∀ (T : ℕ) (W : Type) [Fintype W] [DecidableEq W] (A : CutQAlg N 1 Bool W),
      CertifiesHigh (hardInput hN) A T → squareCost C N T)
    {O : Type} [Fintype O] [DecidableEq O] (L : PrefixLaw (read N) O) (acc : O → Bool)
    (hnull : ∀ h B o, acc o = false → L.halted (hardInput hN h ∅) B o = 0)
    (hbad : ∀ h S, Odd S.card → ∀ B o, acc o = true → L.halted (hardInput hN h S) B o = 0) :
    ENNReal.ofReal (Real.sqrt ((N : ℝ) / (C * Real.log (2 * (N : ℝ)))) / 4) ≤
      ∑ h, unifWt (N / 8) h * L.expected (hardInput hN h ∅) := by
  have h := expected_core hC hN hlb L.toStepLaw acc (fun h B _ o => hnull h B o)
    (fun h S hS B _ o => hbad h S hS B o)
  simpa only [PrefixLaw.expected_toStepLaw] using h

/-- The constant of the expected bound. -/
theorem sqrt_div_const {C : ℝ} (hC : 0 < C) (N : ℕ) :
    Real.sqrt ((N : ℝ) / (C * Real.log (2 * (N : ℝ)))) / 4 =
      sqrtBound ((4 * Real.sqrt C)⁻¹) N := by
  have e : (N : ℝ) / (C * Real.log (2 * (N : ℝ))) =
      ((N : ℝ) / Real.log (2 * (N : ℝ))) / C := by
    rw [div_div, mul_comm]
  rw [e, Real.sqrt_div' _ hC.le, sqrtBound, mul_inv]
  ring

/-- **Zero-error value, expected cost on the regular inputs.** There are universal `c > 0` and `N₀`
such that for every `N ≥ N₀`, every zero-error quantum algorithm for the exact minimum-cut value of
connected simple graphs makes at least `c √(N / log(2N))` full cut queries in expectation, over the
algorithm and the uniform blocks of the **regular** hard inputs alone. -/
theorem zeroErrorValue_expected_lower : ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ N ≥ N₀,
    ∀ (hN : 272 ≤ N) (L : PrefixLaw (read N) (CutAnswer N 1)), L.ZeroError (valueGood N) →
      ENNReal.ofReal (sqrtBound c N) ≤ regularCost hN L := by
  obtain ⟨C, N₀, hC, hlb⟩ := certifiesHigh_lower
  refine ⟨(4 * Real.sqrt C)⁻¹, N₀, by positivity, fun N hN₀ hN L hL => ?_⟩
  rw [← sqrt_div_const hC, regularCost_eq]
  refine expected_core_prefix hC hN (fun T W _ _ A hA => hlb N hN₀ hN T W A hA) L
    (fun y => decide (y.val = degN N)) (fun h B y hy => ?_) (fun h S hS B y hy => ?_)
  · refine (hL (hardInput hN h ∅)).2 B y fun hgood => ?_
    have hv : (y.val : ℝ) = (hardVal N ∅ : ℝ) :=
      (show (y.val : ℝ) = _ from hgood).trans (hardInput_mincutValue hN h ∅)
    rw [hardVal_empty] at hv
    have hv' : y.val = degN N := by exact_mod_cast hv
    simp [hv'] at hy
  · refine (hL (hardInput hN h S)).2 B y fun hgood => ?_
    have hv : (y.val : ℝ) = (hardVal N S : ℝ) :=
      (show (y.val : ℝ) = _ from hgood).trans (hardInput_mincutValue hN h S)
    have hv' : y.val = hardVal N S := by exact_mod_cast hv
    have hy' : y.val = degN N := by simpa using hy
    exact hardVal_ne hS (hv'.symm.trans hy')

/-- The test of a reported shore: its cut is `d`. -/
def shoreTest (N : ℕ) (_ : Finset (Fin N)) (ans : Option (CutAnswer N 1)) : Bool :=
  match ans with
  | some y => decide (y.val = degN N)
  | none => false

/-- **Zero-error shore, expected cost on the regular inputs.** The same bound for an algorithm that
returns a minimum-cut shore. Its cut is queried once more and compared with `d`. -/
theorem zeroErrorShore_expected_lower : ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ N ≥ N₀,
    ∀ (hN : 272 ≤ N) (L : PrefixLaw (read N) (Finset (Fin N))), L.ZeroError (shoreGood N) →
      ENNReal.ofReal (sqrtBound c N) ≤ regularCost hN L := by
  obtain ⟨C, N₀, hC, hlb⟩ := certifiesHigh_lower
  obtain ⟨N₁, hN₁⟩ := exists_log_four_lt (64 * C)
  refine ⟨(8 * Real.sqrt C)⁻¹, max N₀ N₁, by positivity, fun N hN₀ hN L hL => ?_⟩
  have hlam1 : 1 ≤ Real.log (2 * (N : ℝ)) := one_le_log_two_mul (by omega)
  set x : ℝ := Real.sqrt ((N : ℝ) / (C * Real.log (2 * (N : ℝ)))) with hx
  have hx8 : 8 ≤ x := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ (by positivity)]
    have h₁ := hN₁ N (le_trans (le_max_right _ _) hN₀)
    have h₂ : Real.log (2 * (N : ℝ)) ≤ Real.log (2 * (N : ℝ)) ^ 4 :=
      le_self_pow₀ hlam1 (by norm_num)
    have h₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : (0 : ℝ) ≤ 64 * C)
    linarith
  set L' := L.postQuery (fun S => some S) (shoreTest N) with hL'
  have hcut : ∀ (G : ConnectedInput N) (S : Finset (Fin N)),
      (read N G S).val = (CutQueryComplexity.SimpleGraph.toCapacity G.val).cut S := fun _ _ => rfl
  have hcore := expected_core_prefix hC hN
    (fun T W _ _ A hA => hlb N (le_trans (le_max_left _ _) hN₀) hN T W A hA) L' id
    (fun h B b hb => by
      cases B with
      | zero => rfl
      | succ B =>
          change ∑ S ∈ Finset.univ.filter (fun S => shoreTest N S
            ((some S).map (read N (hardInput hN h ∅))) = b), L.halted (hardInput hN h ∅) B S = 0
          refine Finset.sum_eq_zero fun S hS => ?_
          refine (hL (hardInput hN h ∅)).2 B S fun hgood => ?_
          have hval := hardInput_isMinCut_value hN h ∅ hgood
          rw [hardVal_empty] at hval
          have hdec := (Finset.mem_filter.mp hS).2
          have hb' : b = false := hb
          rw [hb'] at hdec
          have : decide ((read N (hardInput hN h ∅) S).val = degN N) = false := hdec
          rw [hcut] at this
          exact (of_decide_eq_false this) hval)
    (fun h S hS B b hb => by
      cases B with
      | zero => rfl
      | succ B =>
          change ∑ R ∈ Finset.univ.filter (fun R => shoreTest N R
            ((some R).map (read N (hardInput hN h S))) = b), L.halted (hardInput hN h S) B R = 0
          refine Finset.sum_eq_zero fun R hR => ?_
          refine (hL (hardInput hN h S)).2 B R fun hgood => ?_
          have hval := hardInput_isMinCut_value hN h S hgood
          have hdec := (Finset.mem_filter.mp hR).2
          have hb' : b = true := hb
          rw [hb'] at hdec
          have : decide ((read N (hardInput hN h S) R).val = degN N) = true := hdec
          rw [hcut] at this
          exact hardVal_ne hS (hval.symm.trans (of_decide_eq_true this)))
  have hsum : ∑ h, unifWt (N / 8) h * L'.expected (hardInput hN h ∅) = 1 + regularCost hN L := by
    simp only [hL', PrefixLaw.expected_postQuery, mul_add, mul_one]
    rw [Finset.sum_add_distrib, sum_unifWt, regularCost_eq]
  rw [hsum] at hcore
  have hbound : sqrtBound ((8 * Real.sqrt C)⁻¹) N = x / 8 := by
    have h := sqrt_div_const hC N
    rw [← hx] at h
    have e : sqrtBound ((8 * Real.sqrt C)⁻¹) N = sqrtBound ((4 * Real.sqrt C)⁻¹) N / 2 := by
      simp only [sqrtBound, mul_inv]
      ring
    rw [e, ← h]
    ring
  rw [hbound]
  by_cases htop : regularCost hN L = ⊤
  · rw [htop]
    exact le_top
  · rw [← ENNReal.ofReal_toReal htop] at hcore ⊢
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg] at hcore
    have h₁ := (ENNReal.ofReal_le_ofReal_iff
      (add_nonneg zero_le_one ENNReal.toReal_nonneg)).mp hcore
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Zero-error shore and value**: the same bound for the relation `Good` of the upper bound, at
capacity one. The value is compared with `d` directly. -/
theorem zeroErrorGood_expected_lower : ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ N ≥ N₀,
    ∀ (hN : 272 ≤ N) (L : PrefixLaw (read N) (Finset (Fin N) × CutAnswer N 1)),
      L.ZeroError (fun G out => WeightedGlobalMinCut.Good
        (CutQueryComplexity.SimpleGraph.toCapacity G.val) out) →
      ENNReal.ofReal (sqrtBound c N) ≤ regularCost hN L := by
  obtain ⟨C, N₀, hC, hlb⟩ := certifiesHigh_lower
  refine ⟨(4 * Real.sqrt C)⁻¹, N₀, by positivity, fun N hN₀ hN L hL => ?_⟩
  rw [← sqrt_div_const hC, regularCost_eq]
  refine expected_core_prefix hC hN (fun T W _ _ A hA => hlb N hN₀ hN T W A hA) L
    (fun out => decide (out.2.val = degN N)) (fun h B out hy => ?_) (fun h S hS B out hy => ?_)
  · refine (hL (hardInput hN h ∅)).2 B out fun hgood => ?_
    have hval := hardInput_isMinCut_value hN h ∅ hgood.1
    rw [hardVal_empty] at hval
    have hv : out.2.val = degN N := hgood.2.trans hval
    simp [hv] at hy
  · refine (hL (hardInput hN h S)).2 B out fun hgood => ?_
    have hval := hardInput_isMinCut_value hN h S hgood.1
    have hv : out.2.val = hardVal N S := hgood.2.trans hval
    have hy' : out.2.val = degN N := by simpa using hy
    exact hardVal_ne hS (hv.symm.trans hy')

/-- **Two cutoffs**: the bound for the value when each realized prefix also has a cutoff on a second
resource, such as computation steps between queries (`StepLaw`). The expected number of queries is
that of the limiting law. -/
theorem zeroErrorValue_stepLaw : ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ N ≥ N₀,
    ∀ (hN : 272 ≤ N) (L : StepLaw (read N) (CutAnswer N 1)), L.ZeroError (valueGood N) →
      ENNReal.ofReal (sqrtBound c N) ≤
        (∑ h : Noise (N / 8), L.expected (hardInput hN h ∅)) /
          (Fintype.card (Noise (N / 8)) : ℝ≥0∞) := by
  obtain ⟨C, N₀, hC, hlb⟩ := certifiesHigh_lower
  refine ⟨(4 * Real.sqrt C)⁻¹, N₀, by positivity, fun N hN₀ hN L hL => ?_⟩
  have havg : (∑ h : Noise (N / 8), L.expected (hardInput hN h ∅)) /
      (Fintype.card (Noise (N / 8)) : ℝ≥0∞) =
      ∑ h, unifWt (N / 8) h * L.expected (hardInput hN h ∅) := by
    simp only [unifWt]
    rw [← Finset.mul_sum, ENNReal.div_eq_inv_mul]
  rw [← sqrt_div_const hC, havg]
  refine expected_core hC hN (fun T W _ _ A hA => hlb N hN₀ hN T W A hA) L
    (fun y => decide (y.val = degN N)) (fun h B s y hy => ?_) (fun h S hS B s y hy => ?_)
  · refine (hL (hardInput hN h ∅)).2 B s y fun hgood => ?_
    have hv : (y.val : ℝ) = (hardVal N ∅ : ℝ) :=
      (show (y.val : ℝ) = _ from hgood).trans (hardInput_mincutValue hN h ∅)
    rw [hardVal_empty] at hv
    have hv' : y.val = degN N := by exact_mod_cast hv
    simp [hv'] at hy
  · refine (hL (hardInput hN h S)).2 B s y fun hgood => ?_
    have hv : (y.val : ℝ) = (hardVal N S : ℝ) :=
      (show (y.val : ℝ) = _ from hgood).trans (hardInput_mincutValue hN h S)
    have hv' : y.val = hardVal N S := by exact_mod_cast hv
    have hy' : y.val = degN N := by simpa using hy
    exact hardVal_ne hS (hv'.symm.trans hy')

/-! ### Worst-case forms -/

/-- The average over the regular inputs is at most the worst case. -/
theorem regularCost_le_iSup (hN : 272 ≤ N) {O : Type} [Fintype O] [DecidableEq O]
    (L : PrefixLaw (read N) O) : regularCost hN L ≤ ⨆ G, L.expected G := by
  rw [regularCost_eq]
  calc ∑ h, unifWt (N / 8) h * L.expected (hardInput hN h ∅)
      ≤ ∑ h, unifWt (N / 8) h * ⨆ G, L.expected G :=
        Finset.sum_le_sum fun h _ => mul_le_mul' le_rfl (le_iSup L.expected _)
    _ = ⨆ G, L.expected G := by rw [← Finset.sum_mul, sum_unifWt, one_mul]

/-- **The worst-case bound for the value** on connected simple graphs. -/
theorem zeroErrorValue_worst_case : ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ N ≥ N₀,
    ∀ L : PrefixLaw (read N) (CutAnswer N 1), L.ZeroError (valueGood N) →
      ENNReal.ofReal (sqrtBound c N) ≤ ⨆ G, L.expected G := by
  obtain ⟨c, N₀, hc, h⟩ := zeroErrorValue_expected_lower
  refine ⟨c, max N₀ 272, hc, fun N hN L hL => ?_⟩
  have hN' : 272 ≤ N := le_trans (le_max_right _ _) hN
  exact (h N (le_trans (le_max_left _ _) hN) hN' L hL).trans (regularCost_le_iSup hN' L)

/-- **The worst-case bound for a shore** on connected simple graphs. -/
theorem zeroErrorShore_worst_case : ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ N ≥ N₀,
    ∀ L : PrefixLaw (read N) (Finset (Fin N)), L.ZeroError (shoreGood N) →
      ENNReal.ofReal (sqrtBound c N) ≤ ⨆ G, L.expected G := by
  obtain ⟨c, N₀, hc, h⟩ := zeroErrorShore_expected_lower
  refine ⟨c, max N₀ 272, hc, fun N hN L hL => ?_⟩
  have hN' : 272 ≤ N := le_trans (le_max_right _ _) hN
  exact (h N (le_trans (le_max_left _ _) hN) hN' L hL).trans (regularCost_le_iSup hN' L)

/-! ### Algorithms correct on all simple graphs -/

/-- **The value on all simple graphs.** For an algorithm with zero error on every simple graph, also
disconnected ones, the expected cost on the regular inputs is at least `c √(N / log(2N))`. -/
theorem zeroErrorValue_allGraphs : ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ N ≥ N₀,
    ∀ (L : PrefixLaw (fun G : _root_.SimpleGraph (Fin N) => simpleRead G) (CutAnswer N 1)),
      L.ZeroError (fun G y =>
        (y.val : ℝ) = mincutValue (CutQueryComplexity.SimpleGraph.toWeighted G)) →
      ENNReal.ofReal (sqrtBound c N) ≤
        (∑ h : Noise (N / 8), L.expected (hardGraph N h ∅)) /
          (Fintype.card (Noise (N / 8)) : ℝ≥0∞) := by
  obtain ⟨c, N₀, hc, h⟩ := zeroErrorValue_expected_lower
  exact ⟨c, max N₀ 272, hc, fun N hN L hL =>
    h N (le_trans (le_max_left _ _) hN) (le_trans (le_max_right _ _) hN) (L.comap (fun G : ConnectedInput N => G.val)) fun G => hL G.val⟩

/-- **A shore on all simple graphs.** -/
theorem zeroErrorShore_allGraphs : ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ N ≥ N₀,
    ∀ (L : PrefixLaw (fun G : _root_.SimpleGraph (Fin N) => simpleRead G) (Finset (Fin N))),
      L.ZeroError (fun G S => IsMinCut (CutQueryComplexity.SimpleGraph.toWeighted G) S) →
      ENNReal.ofReal (sqrtBound c N) ≤
        (∑ h : Noise (N / 8), L.expected (hardGraph N h ∅)) /
          (Fintype.card (Noise (N / 8)) : ℝ≥0∞) := by
  obtain ⟨c, N₀, hc, h⟩ := zeroErrorShore_expected_lower
  exact ⟨c, max N₀ 272, hc, fun N hN L hL =>
    h N (le_trans (le_max_left _ _) hN) (le_trans (le_max_right _ _) hN) (L.comap (fun G : ConnectedInput N => G.val)) fun G => hL G.val⟩

/-! ### Operational models -/

/-- **Measured computations with persistent quantum memory**: the bound for the value, for every
measured computation that terminates almost surely on every connected simple graph and never returns
an incorrect value, with any finite memory, any finite measurement alphabet and unbounded length. -/
theorem zeroErrorValue_measured : ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ N ≥ N₀, ∀ (hN : 272 ≤ N)
    (M W : Type) [Fintype M] [DecidableEq M] [Fintype W] [DecidableEq W]
    (A : MeasuredAlg (Finset (Fin N)) (CutAnswer N 1) M (CutAnswer N 1) W),
      (A.toPrefixLaw (read N)).ZeroError (valueGood N) →
      ENNReal.ofReal (sqrtBound c N) ≤ regularCost hN (A.toPrefixLaw (read N)) := by
  obtain ⟨c, N₀, hc, h⟩ := zeroErrorValue_expected_lower
  exact ⟨c, N₀, hc, fun N hN₀ hN M W _ _ _ _ A hA => h N hN₀ hN _ hA⟩

/-- **Finite adaptive programs**: the bound for the value, for every adaptive tree of fresh
subroutine calls whose law gives no mass to an incorrect value. -/
theorem zeroErrorValue_program : ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ N ≥ N₀, ∀ (hN : 272 ≤ N)
    (p : QuantumQueryComplexity.Prog (Finset (Fin N)) (CutAnswer N 1) (CutAnswer N 1)),
      (∀ G y, ¬ valueGood N G y → p.law (read N G) y = 0) →
      ENNReal.ofReal (sqrtBound c N) ≤ regularCost hN (p.toPrefixLaw (read N)) := by
  obtain ⟨c, N₀, hc, h⟩ := zeroErrorValue_expected_lower
  exact ⟨c, N₀, hc, fun N hN₀ hN p hp => h N hN₀ hN _ (p.zeroError_toPrefixLaw (read N) _ hp)⟩

end

end CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower.ZeroError
