import CutQueryComplexity.Cut48.OneBatch.RandomizedIndex

set_option autoImplicit false

/-! # Augmented INDEX for public-coin nonadaptive transcripts -/

namespace CutQueryComplexity.Cut48.OneBatch

open CommunicationComplexity

/-- The threshold constructed from the bits above position j only. -/
def thresholdFromPrefix (p j : ℕ) : ℕ := (2 * p + 1) * 2^j

/-- Comparing a symbol with the prefix threshold decodes its next bit. -/
theorem prefix_threshold_decodes (z j : ℕ) :
    thresholdFromPrefix (z / 2^(j+1)) j ≤ z ↔ z / 2^j % 2 = 1 := by
  unfold thresholdFromPrefix
  rw [← Nat.le_div_iff_mul_le (by positivity : 0 < 2^j)]
  have he : z / 2^(j+1) = (z / 2^j) / 2 := by
    rw [Nat.div_div_eq_div_mul, pow_succ]
  rw [he]
  omega

/-- Every threshold needed by the prefix decoder is a legal strictly
interior threshold for a symbol of the announced bit width. -/
theorem prefix_threshold_range {z j ell : ℕ} (hz : z < 2^ell) (hj : j < ell) :
    0 < thresholdFromPrefix (z / 2^(j+1)) j ∧
      thresholdFromPrefix (z / 2^(j+1)) j < 2^ell := by
  unfold thresholdFromPrefix
  refine ⟨by positivity, ?_⟩
  let w := 2^(ell-(j+1))
  have hw : w * 2^(j+1) = 2^ell := by
    dsimp [w]
    rw [← pow_add]
    congr 1
    omega
  have hp : z / 2^(j+1) < w := by
    by_contra h
    have h' := (Nat.le_div_iff_mul_le (by positivity : 0 < 2^(j+1))).mp (le_of_not_gt h)
    omega
  have hlt : (2 * (z / 2^(j+1)) + 1) < 2*w := by omega
  calc (2 * (z / 2^(j+1)) + 1) * 2^j < (2*w) * 2^j :=
      Nat.mul_lt_mul_of_pos_right hlt (by positivity)
    _ = w * 2^(j+1) := by rw [pow_succ]; ring
    _ = 2^ell := hw

/-- Prefixes are zero-padded to keep the conditioning alphabet finite and fixed. -/
def bitPrefix {n : ℕ} (j : ℕ) (x : Fin n → Bool) : Fin n → Bool :=
  fun i => if i.val < j then x i else false

private theorem prefix_step {n : ℕ} {j : ℕ} (hj : j < n) (x : Fin n → Bool) :
    bitPrefix (j+1) x = Function.update (bitPrefix j x) ⟨j,hj⟩ (x ⟨j,hj⟩) := by
  funext i
  by_cases he : i = ⟨j,hj⟩
  · subst i
    simp [bitPrefix]
  · have hv : i.val ≠ j := fun h => he (Fin.ext h)
    have hlt : i.val < j+1 ↔ i.val < j := by omega
    simp [bitPrefix, Function.update_of_ne he, hlt]

private theorem prefix_back {n : ℕ} (j : ℕ) (x : Fin n → Bool) :
    bitPrefix j (bitPrefix (j+1) x) = bitPrefix j x := by
  funext i
  by_cases hi : i.val < j
  · simp [bitPrefix, hi, show i.val < j+1 by omega]
  · simp [bitPrefix, hi]

private theorem prefix_bit {n : ℕ} {j : ℕ} (hj : j < n) (x : Fin n → Bool) :
    bitPrefix (j+1) x ⟨j,hj⟩ = x ⟨j,hj⟩ := by simp [bitPrefix]

variable {Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq A]

/-- In the chain rule, the next bit is conditioned on its prefix AND the
transcript; the prefix is not counted as free communication. -/
theorem entropy_prefix_chain (μ : FinDist Ω) {n : ℕ}
    (X : Ω → Fin n → Bool) (M : Ω → A) :
    FinDist.condEntropy μ X M =
      ∑ i : Fin n, FinDist.condEntropy μ (fun x => X x i)
        (fun x => (bitPrefix i.val (X x), M x)) := by
  classical
  let H (j : ℕ) := (μ.law (fun x => (bitPrefix j (X x), M x))).entropy
  let h (j : ℕ) := if hj : j < n then
      FinDist.condEntropy μ (fun x => X x ⟨j,hj⟩)
        (fun x => (bitPrefix j (X x), M x)) else 0
  have hstep : ∀ j, j < n → H (j+1) = H j + h j := by
    intro j hj
    let Y (x : Ω) := (bitPrefix j (X x), M x)
    let Z (x : Ω) := X x ⟨j,hj⟩
    have he := FinDist.entropy_law_eq_of_comp μ
      (V₁ := fun x => (bitPrefix (j+1) (X x), M x))
      (V₂ := fun x => (Z x, Y x))
      (fun p => (Function.update p.2.1 ⟨j,hj⟩ p.1, p.2.2))
      (fun p => (p.1 ⟨j,hj⟩, bitPrefix j p.1, p.2))
      (fun x => by simp only [Y, Z, prefix_step hj])
      (fun x => by simp only [Y, Z, prefix_back, prefix_bit hj])
    have hc := FinDist.chain_rule μ Z Y
    simpa only [H, h, dite_eq_left hj, Y, Z] using he.trans hc
  have htel : ∀ j, j ≤ n → H j = H 0 + ∑ i ∈ Finset.range j, h i := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      rw [hstep j (by omega), ih (by omega), Finset.sum_range_succ, add_assoc]
  have h0 : H 0 = (μ.law M).entropy := by
    exact FinDist.entropy_law_eq_of_comp μ (fun a => (fun _ => false, a)) Prod.snd
      (fun x => by congr 1) (fun _ => rfl)
  have hn : H n = (μ.law fun x => (X x, M x)).entropy := by
    have he : ∀ x, bitPrefix n (X x) = X x := fun x => by
      funext i
      simp [bitPrefix, i.isLt]
    simp only [H, he]
  rw [FinDist.condEntropy_eq_sub, ← hn, ← h0, htel n (by omega), add_sub_cancel_left]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp only [h, dite_eq_left i.isLt]

/-- Public-coin augmented INDEX: decoding a bit given all more significant
bits still requires linearly many bits of address-independent communication. -/
theorem augmented_index_transcript_bound {n q m : ℕ} {Answer : Type*} [Fintype Answer]
    (coins : FinDist (Fin m))
    (M : Fin m → (Fin n → Bool) → (Fin q → Answer))
    (decode : Fin m → Fin n → (Fin n → Bool) → (Fin q → Answer) → Bool)
    (herr : ∀ x i, (∑ r, coins.prob r * (if
      decode r i (bitPrefix i.val x) (M r x) = x i then 0 else 1)) ≤ 1/3) :
    (n : ℝ) / 15 ≤ (q : ℝ) * (Nat.clog 2 (Fintype.card Answer) : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; positivity
  let ν := FinDist.unif (Fin n → Bool)
  let e (r : Fin m) (i : Fin n) :=
    ν.eventMass {x | decode r i (bitPrefix i.val x) (M r x) ≠ x i}
  have he (r : Fin m) (i : Fin n) :
      e r i = ∑ x, ν.prob x * (if decode r i (bitPrefix i.val x) (M r x) = x i then 0 else 1) := by
    rw [show e r i = ν.eventMass _ from rfl, FinDist.eventMass_eq_sum_ite]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : decode r i (bitPrefix i.val x) (M r x) = x i <;> simp [hx]
  have havg : ∑ r, coins.prob r * ∑ i, e r i ≤ (n : ℝ) * (1/3) := by
    calc ∑ r, coins.prob r * ∑ i, e r i
        = ∑ i : Fin n, ∑ x, ν.prob x *
          (∑ r, coins.prob r * (if decode r i (bitPrefix i.val x) (M r x) = x i then 0 else 1)) := by
          simp only [he, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun r _ => by ring
      _ ≤ ∑ i : Fin n, ∑ x, ν.prob x * (1/3) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (herr x i) (ν.nonneg x)
      _ = (n : ℝ) * (1/3) := by
          simp only [← Finset.sum_mul, ν.sum_eq_one, one_mul, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hseed : ∃ r, coins.prob r ≠ 0 ∧ ∑ i, e r i ≤ (n : ℝ) * (1/3) := by
    by_contra hne
    push Not at hne
    have hlt : ∑ r, coins.prob r * ((n : ℝ) * (1/3)) < ∑ r, coins.prob r * ∑ i, e r i := by
      obtain ⟨r₀, -, hr₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (coins.sum_eq_one.symm ▸ one_ne_zero : ∑ r, coins.prob r ≠ 0)
      refine Finset.sum_lt_sum (fun r _ => ?_) ⟨r₀, Finset.mem_univ _, ?_⟩
      · by_cases hr : coins.prob r = 0
        · simp [hr]
        · exact mul_le_mul_of_nonneg_left (hne r hr).le (coins.nonneg r)
      · exact mul_lt_mul_of_pos_left (hne r₀ hr₀)
          (lt_of_le_of_ne (coins.nonneg r₀) (Ne.symm hr₀))
    rw [← Finset.sum_mul, coins.sum_eq_one, one_mul] at hlt
    linarith
  obtain ⟨r, -, hr⟩ := hseed
  have hsum := index_sum_binEntropyBits_le hn (by norm_num : (0 : ℝ) ≤ 1/3)
    (by norm_num) (e r) (fun i => FinDist.eventMass_nonneg _ _)
    (fun i => FinDist.eventMass_le_one _ _) hr
  have hX : (ν.law fun x => x).entropy = n := by
    rw [FinDist.entropy_law_unif_of_injective (Y := fun x : Fin n → Bool => x)
      (fun _ _ hx => hx), Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have hXM : (ν.law fun x => x).entropy ≤ (ν.law fun x => (x, M r x)).entropy :=
    FinDist.entropy_law_comp_le ν (fun x => (x, M r x)) Prod.fst
  have hchain := FinDist.chain_rule ν (fun x => x) (M r)
  have hconditional : FinDist.condEntropy ν (fun x => x) (M r) ≤
      ∑ i, binEntropyBits (e r i) := by
    rw [entropy_prefix_chain]
    exact Finset.sum_le_sum fun i _ => FinDist.condEntropy_le_binEntropyBits ν
      (fun x => x i) (fun x => (bitPrefix i.val x, M r x)) (fun y => decode r i y.1 y.2)
  let c := q * Nat.clog 2 (Fintype.card Answer)
  have hs : Fintype.card (Fin q → Answer) ≤ 2^c := by
    rw [Fintype.card_fun, Fintype.card_fin]
    change Fintype.card Answer ^ q ≤ 2 ^ (q * Nat.clog 2 (Fintype.card Answer))
    rw [Nat.mul_comm q, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
  have hM : (ν.law (M r)).entropy ≤ c := by
    have hp : (0 : ℝ) < Fintype.card (Fin q → Answer) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨M r (fun _ => false)⟩
    have hh := (ν.law (M r)).entropy_le_logb_card (s := Finset.univ) fun a _ =>
      Finset.mem_univ a
    rw [Finset.card_univ] at hh
    have hle : (Fintype.card (Fin q → Answer) : ℝ) ≤ (2 : ℝ) ^ c := by exact_mod_cast hs
    refine hh.trans ((Real.logb_le_logb_of_le one_lt_two hp hle).trans_eq ?_)
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have hgap := index_oneThird_gap_gt
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hres : (n : ℝ)/15 ≤ c := by nlinarith
  simpa only [c, Nat.cast_mul] using hres

end CutQueryComplexity.Cut48.OneBatch

#print axioms CutQueryComplexity.Cut48.OneBatch.prefix_threshold_decodes
#print axioms CutQueryComplexity.Cut48.OneBatch.entropy_prefix_chain

#print axioms CutQueryComplexity.Cut48.OneBatch.augmented_index_transcript_bound
