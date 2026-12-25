import CutQueryComplexity.Quantum.GraphLearning.Peeling
import QuantumQueryComplexity.Quantum.Mixture

/-! # Random fixed banks and bounded-error reconstruction

For each fixed graph, the bad-bank count is bounded by a union over its
graph-dependent but mask-independent tests. A finite mixture of the actual
native quantum routines realizes the random bank without extra queries.
-/
set_option autoImplicit false
namespace CutQueryComplexity.Quantum.GraphLearning
noncomputable section
open Finset QuantumQueryComplexity
open scoped Classical

variable {n : ℕ}

def randomBankLength (B : ℕ) : ℕ := 3 * Nat.clog 2 (3 * B + 1)

def failedBanks (F : Finset (Fin n × Finset (Fin n))) (k : ℕ) :
    Finset (Fin k → Finset (Fin n)) := univ.filter fun masks => ¬ Covers masks F

theorem one_test_failure_card (v : Fin n) (S : Finset (Fin n)) (hS : S.Nonempty)
    (hv : v ∉ S) (r : ℕ) :
    ((univ.filter fun masks : Fin (3*r) → Finset (Fin n) =>
      ∀ i, ¬ hits v S (masks i)).card : ℝ) ≤
      (Fintype.card (Fin (3*r) → Finset (Fin n)) : ℝ) / 2 ^ r := by
  classical
  let M := Fintype.card (Finset (Fin n))
  let bad : Finset (Finset (Fin n)) := univ.filter fun T => ¬ hits v S T
  have hbad : (bad.card : ℝ) = (3/4 : ℝ) * M := by
    have h := hits_card v S hS hv
    have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Finset (Fin n)))) (hits v S)
    have hsum' : (univ.filter fun T => hits v S T).card + bad.card = M := by
      simpa [bad, M] using hsum
    change 4 * (univ.filter fun T => hits v S T).card = M at h
    have hb : 4 * bad.card = 3 * M := by omega
    have hbR : (4 : ℝ) * bad.card = 3 * M := by exact_mod_cast hb
    linarith
  have hpi : (univ.filter fun masks : Fin (3*r) → Finset (Fin n) =>
      ∀ i, ¬ hits v S (masks i)) = Fintype.piFinset (fun _ : Fin (3*r) => bad) := by
    ext masks
    simp [bad, Fintype.mem_piFinset]
  rw [hpi, Fintype.card_piFinset_const, Fintype.card_fun, Fintype.card_fin]
  change ((bad.card ^ (3*r) : ℕ) : ℝ) ≤ ((M ^ (3*r) : ℕ) : ℝ) / 2^r
  push_cast
  rw [hbad, mul_pow, pow_mul (3/4 : ℝ)]
  have hpow : ((3/4 : ℝ) ^ 3) ^ r ≤ (1/2 : ℝ) ^ r :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  calc
    _ ≤ (1/2 : ℝ) ^ r * (M : ℝ) ^ (3*r) := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = _ := by rw [div_pow, one_pow]; ring

/-- At least two thirds of all banks hit all tests for a fixed graph, once the
public bound B on the number of tests is known. -/
theorem fail_card_le (F : Finset (Fin n × Finset (Fin n))) (B : ℕ)
    (hF : ∀ q ∈ F, q.2.Nonempty ∧ q.1 ∉ q.2) (hB : F.card ≤ B) :
    ((failedBanks F (randomBankLength B)).card : ℝ) ≤
      (Fintype.card (Fin (randomBankLength B) → Finset (Fin n)) : ℝ) / 3 := by
  classical
  let r := Nat.clog 2 (3*B+1)
  let K := 3*r
  have hsub : failedBanks F K ⊆ F.biUnion (fun q => univ.filter
      fun masks : Fin K → Finset (Fin n) => ∀ i, ¬ hits q.1 q.2 (masks i)) := by
    intro masks hm
    have hn := (mem_filter.mp hm).2
    unfold Covers at hn
    push Not at hn
    obtain ⟨q, hq, hq'⟩ := hn
    exact mem_biUnion.mpr ⟨q, hq, mem_filter.mpr ⟨mem_univ _,hq'⟩⟩
  have hU := card_le_card hsub
  have hU' := hU.trans card_biUnion_le
  have hU'' : ((failedBanks F K).card : ℝ) ≤
      ∑ q ∈ F, ((univ.filter fun masks : Fin K → Finset (Fin n) =>
        ∀ i, ¬ hits q.1 q.2 (masks i)).card : ℝ) := by exact_mod_cast hU'
  change ((failedBanks F K).card : ℝ) ≤
    (Fintype.card (Fin K → Finset (Fin n)) : ℝ) / 3
  have hn : (3 * B : ℝ) ≤ 2 ^ r := by
    exact_mod_cast (Nat.le_succ (3*B)).trans (Nat.le_pow_clog (by decide) _)
  let M : ℝ := Fintype.card (Fin K → Finset (Fin n))
  have hF' : (F.card : ℝ) ≤ B := by exact_mod_cast hB
  have hpos : (0 : ℝ) < 2 ^ r := by positivity
  calc
    _ ≤ _ := hU''
    _ ≤ ∑ _q ∈ F, M / 2 ^ r := by
      apply sum_le_sum
      intro q hq
      exact one_test_failure_card q.1 q.2 (hF q hq).1 (hF q hq).2 r
    _ = F.card * (M / 2 ^ r) := by simp
    _ ≤ M / 3 := by
      have hp : (0 : ℝ) ≤ M := by dsimp [M]; positivity
      rw [← mul_div_assoc, div_le_div_iff₀ hpos (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_right (show 3 * (F.card : ℝ) ≤ 2^r by linarith) hp]

def sparseDecode {k : ℕ} (ds : List ℕ) (masks : Fin k → Finset (Fin n))
    (data : BankAnswer n k) : CapacityGraph (Fin n) 1 :=
  if h : ∃ G : CapacityGraph (Fin n) 1,
      Covers masks (sparseTests G ds) ∧ bankRead G masks = data
  then Classical.choose h
  else ⟨fun _ _ => 0, by simp, by simp⟩

theorem sparseDecode_correct {k : ℕ} (ds : List ℕ) (masks : Fin k → Finset (Fin n))
    (G : CapacityGraph (Fin n) 1) (hG : Covers masks (sparseTests G ds))
    (hf : finalSet G (active G) ds = ∅) :
    sparseDecode ds masks (bankRead G masks) = G := by
  unfold sparseDecode
  rw [dite_eq_left ⟨G,hG,rfl⟩]
  have h := Classical.choose_spec (show ∃ H : CapacityGraph (Fin n) 1,
      Covers masks (sparseTests H ds) ∧ bankRead H masks = bankRead G masks from ⟨G,hG,rfl⟩)
  exact (sparse_bank_unique masks G _ ds hG h.1 h.2.symm hf).symm

/-- Physical bounded-error learner, once the public schedule and its test cap
have been proved. The finite mixture is part of the existing QAlg semantics. -/
theorem sparse_learning_of_schedule (n B : ℕ) (ds : List ℕ)
    (P : CapacityGraph (Fin n) 1 → Prop)
    (hf : ∀ G, P G → finalSet G (active G) ds = ∅)
    (hc : ∀ G, P G → (sparseTests G ds).card ≤ B) :
    ∃ (Work : Type) (_ : Fintype Work) (_ : DecidableEq Work)
      (A : CutQAlg n 1 (CapacityGraph (Fin n) 1) Work),
      ∀ G, P G → (2/3 : ℝ) ≤ A.prob (capacityRead G) (6 * randomBankLength B) G := by
  classical
  let k := randomBankLength B
  let Ω := Fin k → Finset (Fin n)
  let p : Ω → ℝ := fun _ => 1 / (Fintype.card Ω : ℝ)
  have hp : ∀ w, 0 ≤ p w := fun _ => by dsimp [p]; positivity
  have hΩ : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    have : Nonempty Ω := ⟨fun _ => ∅⟩
    exact_mod_cast Fintype.card_pos
  have hsum : ∑ w, p w = 1 := by simp [p, div_eq_mul_inv, ne_of_gt hΩ]
  let A := fun (w : Ω) => recoverBankAlg w (sparseDecode ds w)
  obtain ⟨Work,hW,hWeq,A',hA'⟩ := exists_mixture p hp hsum
    (fun _ => 6*k) (6*k) (fun _ => le_rfl) A
  refine ⟨Work,hW,hWeq,A',?_⟩
  intro G hG
  change (2/3 : ℝ) ≤ A'.prob (capacityRead G) (6*k) G
  rw [hA']
  let F := sparseTests G ds
  let good : Finset Ω := univ.filter fun w => Covers w F
  have hbad := fail_card_le F B (sparseTests_valid G ds) (hc G hG)
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset Ω)) (fun w => Covers w F)
  have hs : good.card + (failedBanks F k).card = Fintype.card Ω := by
    simpa [good, failedBanks] using hsplit
  have hsR : (good.card : ℝ) + (failedBanks F k).card = Fintype.card Ω := by exact_mod_cast hs
  have hg : (2/3 : ℝ) ≤ (good.card : ℝ) / Fintype.card Ω := by
    rw [le_div_iff₀ hΩ]
    change ((failedBanks F k).card : ℝ) ≤ (Fintype.card Ω : ℝ) / 3 at hbad
    linarith
  calc
    _ ≤ (good.card : ℝ) / Fintype.card Ω := hg
    _ = ∑ w ∈ good, p w := by simp [p, div_eq_mul_inv]
    _ ≤ ∑ w ∈ good, p w * (A w).prob (capacityRead G) (6*k) G := by
      apply sum_le_sum
      intro w hw
      have hw' := (mem_filter.mp hw).2
      have hsuccess : (A w).prob (capacityRead G) (6*k) G = 1 := by
        dsimp [A]
        rw [recoverBankAlg_born, sparseDecode_correct ds w G hw' (hf G hG)]
        simp
      rw [hsuccess, mul_one]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ =>
      mul_nonneg (hp w) ((A w).prob_nonneg _ _ _)

#print axioms sparse_learning_of_schedule

end
end CutQueryComplexity.Quantum.GraphLearning
