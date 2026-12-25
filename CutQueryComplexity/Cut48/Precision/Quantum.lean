
import CutQueryComplexity.Cut48.Precision.Bipartite
import CutQueryComplexity.Quantum.Model
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Quantum query-history dimension for finite cut values

One tagged operator per address and answer, and one idle operator, decompose the
native blank-swap oracle. Their products span all attainable algorithm states.
-/

namespace CutQueryComplexity.Cut48.Precision

open QuantumQueryComplexity Matrix Finset DirectedCertificate.Completion
open scoped Matrix

noncomputable section
variable {I A O Work : Type} [Fintype I] [Fintype A] [Fintype Work]
  [DecidableEq I] [DecidableEq A] [DecidableEq Work]

abbrev Tag (I A : Type) := Option (I × A)

variable {B : Type} [Fintype B] [DecidableEq B]

private def taggedPiece (encode : B → A) (tag : Tag I B) :
    (QBasis I A Work → ℂ) →ₗ[ℂ] (QBasis I A Work → ℂ) where
  toFun v p :=
    match tag with
    | none => if p.1 = none then v p else 0
    | some (i, j) => if p.1 = some i then
        v (some i, Equiv.swap none (some (encode j)) p.2.1, p.2.2) else 0
  map_add' u v := by
    funext p
    rcases tag with _ | ⟨i,j⟩
    · by_cases hp : p.1 = none <;> simp [hp]
    · by_cases hp : p.1 = some i <;> simp [hp]
  map_smul' c v := by
    funext p
    rcases tag with _ | ⟨i,j⟩
    · by_cases hp : p.1 = none <;> simp [hp]
    · by_cases hp : p.1 = some i <;> simp [hp]

private def live (r : I → B) : Tag I B → ℂ
  | none => 1
  | some (i,j) => if r i = j then 1 else 0

private theorem oracle_expand (encode : B → A) (r : I → B) (v : QBasis I A Work → ℂ) :
    oracleMat (encode ∘ r) *ᵥ v = ∑ h : Tag I B, live r h • taggedPiece encode h v := by
  classical
  funext p
  rw [Finset.sum_apply]
  rcases p with ⟨(_ | i), y, w⟩
  · rw [Finset.sum_eq_single (none : Tag I B)]
    · simp [taggedPiece, live]
    · intro t _ ht
      rcases t with _ | ⟨j,v⟩
      · contradiction
      · simp [taggedPiece]
    · simp
  · rw [Finset.sum_eq_single (some (i,r i))]
    · simp [taggedPiece, live]
    · intro t _ ht
      rcases t with _ | ⟨j,v⟩
      · simp [taggedPiece]
      · by_cases hij : i = j
        · subst j
          have hv : r i ≠ v := by
            intro he
            subst v
            exact ht rfl
          simp [taggedPiece, live, hv]
        · simp [taggedPiece, hij]
    · simp

/-- Public work vectors indexed by possible query histories, including idle. -/
private def historyVector (T : QAlg I A O Work) (encode : B → A) :
    (q : ℕ) → (Fin q → Tag I B) → QBasis I A Work → ℂ
  | 0, _ => T.step 0 *ᵥ T.init
  | q + 1, h => T.step (q + 1) *ᵥ (taggedPiece encode (h 0) (historyVector T encode q (Fin.tail h)))

theorem state_mem_historySpan_on (T : QAlg I A O Work) (encode : B → A) (r : I → B) (q : ℕ) :
    T.state (encode ∘ r) q ∈ Submodule.span ℂ (Set.range (historyVector T encode q)) := by
  classical
  induction q with
  | zero =>
    exact Submodule.subset_span ⟨Fin.elim0, rfl⟩
  | succ q ih =>
    let Span := Submodule.span ℂ (Set.range (historyVector T encode (q + 1)))
    change T.state (encode ∘ r) (q + 1) ∈ Span
    rw [QAlg.state_succ, oracle_expand, Matrix.mulVec_sum]
    apply Submodule.sum_mem
    intro tag _
    rw [Matrix.mulVec_smul]
    apply Submodule.smul_mem
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp ih
    rw [← hc, map_sum, Matrix.mulVec_sum]
    apply Submodule.sum_mem
    intro history _
    rw [map_smul, Matrix.mulVec_smul]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨Fin.cons tag history, by simp [historyVector]⟩

/-- A common subspace contains all final states and has dimension at most
(1 + query-address count · answer-symbol count)^q. -/
theorem exists_common_state_space_on (T : QAlg I A O Work) (encode : B → A) (q : ℕ) :
    ∃ P : Submodule ℂ (QBasis I A Work → ℂ),
      (∀ r : I → B, T.state (encode ∘ r) q ∈ P) ∧
      Module.finrank ℂ P ≤ (Fintype.card I * Fintype.card B + 1) ^ q := by
  classical
  let v := historyVector T encode q
  refine ⟨Submodule.span ℂ (Set.range v), fun r => state_mem_historySpan_on T encode r q, ?_⟩
  have h := (finrank_span_le_card (R := ℂ) (Set.range v)).trans
    (by simpa only [Set.toFinset_card] using Fintype.card_range_le v)
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_option,
    Fintype.card_prod] using h


theorem exists_common_state_space (T : QAlg I A O Work) (q : ℕ) :
    ∃ P : Submodule ℂ (QBasis I A Work → ℂ),
      (∀ r : I → A, T.state r q ∈ P) ∧
      Module.finrank ℂ P ≤ (Fintype.card I * Fintype.card A + 1) ^ q :=
  exists_common_state_space_on T id q

section Readout
variable {H X R : Type} [Fintype H] [Fintype X] [DecidableEq R]

/-- Bounded-success discrimination by a fixed readout costs dimension. -/
theorem sum_correct_readout_le_finrank (P : Submodule ℂ (H → ℂ))
    (ψ : X → H → ℂ) (hm : ∀ x, ψ x ∈ P) (hn : ∀ x, IsQState (ψ x))
    (rd : H → R) (f : X → R) (hf : Function.Injective f) :
    ∑ x, qProb rd (ψ x) (f x) ≤ Module.finrank ℂ P := by
  classical
  let L : (H → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ H := (WithLp.linearEquiv 2 ℂ _).symm
  let V : Submodule ℂ (EuclideanSpace ℂ H) := P.map L.toLinearMap
  let b := stdOrthonormalBasis ℂ V
  let d := Module.finrank ℂ V
  let e (i : Fin d) (p : H) : ℂ := (b i).val p
  have hdim : d = Module.finrank ℂ P := L.finrank_map_eq P
  have he (i : Fin d) : (∑ p, Complex.normSq (e i p)) = 1 := by
    have hb : ‖(b i : V)‖ = 1 := b.orthonormal.norm_eq_one i
    have hnorm : ‖(b i).val‖ = 1 := hb
    have hsq : ‖(b i).val‖ ^ 2 = (1 : ℝ) := by rw [hnorm, one_pow]
    simpa only [PiLp.norm_sq_eq_of_L2, e, Complex.normSq_eq_norm_sq] using hsq
  have hpoint (x : X) (p : H) : Complex.normSq (ψ x p) ≤ ∑ i, Complex.normSq (e i p) := by
    let u : V := ⟨L (ψ x), ⟨ψ x, hm x, rfl⟩⟩
    let c : EuclideanSpace ℂ (Fin d) := b.repr u
    let w : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun i => star (e i p))
    have hu : ‖u‖ ^ 2 = 1 := by
      change ‖(WithLp.toLp 2 (ψ x) : EuclideanSpace ℂ H)‖ ^ 2 = 1
      rw [PiLp.norm_sq_eq_of_L2]
      simpa only [PiLp.toLp_apply, ← Complex.normSq_eq_norm_sq, IsQState, qNormSq_def] using hn x
    have hc : ‖c‖ = 1 := by
      rw [show ‖c‖ = ‖u‖ from b.repr.norm_map _]
      nlinarith [norm_nonneg u]
    have hxy : ψ x p = @inner ℂ _ _ w c := by
      have hs := congrArg (fun v : V => v.val p) (b.sum_repr u)
      change (∑ i, c i • b i).val p = ψ x p at hs
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, w, Pi.star_apply, star_star]
      simpa only [Submodule.coe_sum, WithLp.ofLp_sum, Finset.sum_apply,
        Submodule.coe_smul, PiLp.smul_apply, smul_eq_mul, e] using hs.symm
    have hcs : ‖ψ x p‖ ≤ ‖w‖ := by
      rw [hxy]
      simpa only [hc, mul_one] using (norm_inner_le_norm (𝕜 := ℂ) w c)
    rw [Complex.normSq_eq_norm_sq]
    calc
      _ ≤ ‖w‖ ^ 2 := by nlinarith [norm_nonneg (ψ x p), norm_nonneg w]
      _ = _ := by
        simp [PiLp.norm_sq_eq_of_L2, w, ← Complex.normSq_eq_norm_sq]
  unfold qProb
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ p : H, ∑ i : Fin d, Complex.normSq (e i p) := by
      refine Finset.sum_le_sum fun p _ => ?_
      by_cases hx : ∃ x, rd p = f x
      · obtain ⟨x, hx⟩ := hx
        rw [Finset.sum_eq_single x]
        · simpa only [ite_eq_left hx] using hpoint x p
        · intro y _ hne
          have hny : rd p ≠ f y := fun h => hne (hf (h.symm.trans hx))
          simp [hny]
        · simp
      · push Not at hx
        simp only [ite_eq_right (hx _), sum_const_zero]
        exact sum_nonneg fun i _ => Complex.normSq_nonneg _
    _ = _ := by
      rw [Finset.sum_comm]
      simp [he, hdim]

end Readout

variable {a b W : ℕ}

/-- Exact all-pairs output function on the public one-way bipartite family. -/
noncomputable def exactPairs (X : Bounded a b W) : AllPairs a b :=
  terminalValue (graphOf X)

theorem exactPairs_injective : Function.Injective (exactPairs (a := a) (b := b) (W := W)) := by
  intro X Y h
  funext i j
  apply Fin.ext
  have he := congrFun (congrFun h (Sum.inl i)) (Sum.inr j)
  simp only [exactPairs, terminalValue_graphOf, Nat.cast_inj] at he
  exact he

/-- The native quantum all-pairs lower bound: success times number of matrices
is at most the number of tagged query histories. -/
theorem quantum_allPairs_count {Work : Type} [Fintype Work] [DecidableEq Work]
    [DecidableEq (AllPairs a b)]
    (T : QAlg (Finset (Vert a b)) (Fin (a * b * W + 1)) (AllPairs a b) Work)
    (q : ℕ) (ε : ℝ)
    (hT : ComputesWithErrorOn T q code exactPairs ε) :
    (1 - ε) * ((W + 1 : ℕ) : ℝ) ^ (a * b) ≤
      ((2 ^ (a + b) * (a * b * W + 1) + 1 : ℕ) : ℝ) ^ q := by
  classical
  obtain ⟨P, hP, hdim⟩ := exists_common_state_space T q
  have hup := sum_correct_readout_le_finrank P
    (fun X : Bounded a b W => T.state (code X) q)
    (fun X => hP (code X)) (fun X => T.state_isQState (code X) q)
    T.readout exactPairs exactPairs_injective
  have hlo : (1 - ε) * (Fintype.card (Bounded a b W) : ℝ) ≤
      ∑ X : Bounded a b W, qProb T.readout (T.state (code X) q) (exactPairs X) := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, QAlg.prob] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset (Bounded a b W)))
        (fun X _ => hT X))
  have hdim' : Module.finrank ℂ P ≤ (2 ^ (a + b) * (a * b * W + 1) + 1) ^ q := by
    simpa only [Fintype.card_finset, Fintype.card_sum, Fintype.card_fin] using hdim
  rw [card_bounded, Nat.cast_pow] at hlo
  exact hlo.trans (hup.trans (by exact_mod_cast hdim'))

#print axioms sum_correct_readout_le_finrank
#print axioms quantum_allPairs_count

#print axioms exists_common_state_space

end
end CutQueryComplexity.Cut48.Precision
