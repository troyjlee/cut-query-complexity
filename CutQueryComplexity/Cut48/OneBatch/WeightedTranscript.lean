
import CutQueryComplexity.Cut48.OneBatch.AugmentedIndex
import CutQueryComplexity.Cut48.OneBatch.WeightedShape
import Batteries.Data.BitVec.Lemmas

set_option autoImplicit false

namespace CutQueryComplexity.Cut48.OneBatch.Weighted

open CommunicationComplexity
open scoped Classical
noncomputable section
variable {k ell q m : ℕ}

private abbrev Slot (k ell : ℕ) := Fin ((k*k)*ell)

private def slot (a : Address k) (j : Fin ell) : Slot k ell :=
  finProdFinEquiv (finProdFinEquiv a,j)

private def slots : Address k × Fin ell ≃ Slot k ell :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv

private theorem earlier (a : Address k) (i j : Fin ell) :
    (slot a i).val < (slot a j).val ↔ i.val < j.val := by
  simp only [slot, finProdFinEquiv_apply_val]
  omega

private def asWords (bits : Slot k ell → Bool) : Words k (2^ell) :=
  fun a => (BitVec.ofFnBE fun j : Fin ell => bits (slot a j)).toFin

private theorem word_bit (x : Slot k ell → Bool) (a : Address k) (i : ℕ) :
    ((asWords x a).val).testBit i =
      if hi : i < ell then x (slot a (Fin.rev ⟨i,hi⟩)) else false :=
  BitVec.getLsbD_ofFnBE _ _

private theorem same_high_prefix (x : Slot k ell → Bool) (a : Address k) (j : Fin ell) :
    (asWords (bitPrefix (slot a j).val x) a).val / 2^(j.rev.val+1) =
      (asWords x a).val / 2^(j.rev.val+1) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, word_bit, word_bit]
  split
  next hi =>
    have h : ((⟨i + (j.rev.val + 1), hi⟩ : Fin ell).rev).val < j.val := by
      change ell - (i + (j.rev.val + 1) + 1) < j.val
      have hjr : j.rev.val = ell - (j.val + 1) := Fin.val_rev j
      have hj := j.isLt
      omega
    exact ite_eq_left ((earlier a _ _).mpr h)
  next _ => rfl

private def cmpWord (a : Address k) (j : Fin ell) (pre : Slot k ell → Bool) : Fin (2^ell) :=
  ⟨thresholdFromPrefix ((asWords pre a).val / 2^(j.rev.val+1)) j.rev.val,
    (prefix_threshold_range (asWords pre a).isLt j.rev.isLt).2⟩

private theorem cmpWord_correct (x : Slot k ell → Bool) (a : Address k) (j : Fin ell) :
    decide ((cmpWord a j (bitPrefix (slot a j).val x)).val ≤ (asWords x a).val) =
      x (slot a j) := by
  have h := prefix_threshold_decodes (asWords x a).val j.rev.val
  have hbit := word_bit x a j.rev.val
  simp only [dite_eq_left j.rev.isLt, Fin.eta, Fin.rev_rev] at hbit
  change decide (thresholdFromPrefix
    ((asWords (bitPrefix (slot a j).val x) a).val / 2^(j.rev.val+1)) j.rev.val ≤
      (asWords x a).val) = _
  rw [same_high_prefix]
  simp only [h, ← Nat.testBit_eq_decide_div_mod_eq, hbit]

/-- Lift any validated graph output that decodes the comparison into the
public-coin weighted query bound. Only the compact data contribution is sent. -/
theorem weighted_one_batch_transfer {Out : Type*}
    (good : Words k (2^ell) → Address k → Fin (2^ell) → Out → Prop)
    (read : Address k → Fin (2^ell) → Out → Bool)
    (correct : ∀ x a u ans, good x a u ans → read a u ans = decide (u.val ≤ (x a).val))
    (μ : FinDist (Fin m)) (query : Fin m → Fin q → Finset (Vertex k))
    (output : Fin m → (Fin q → ℝ) → Out)
    (herr : ∀ x a u, (∑ r, μ.prob r * (if
      good x a u (output r (fun i => (instanceGraph x a u).cut (query r i)))
      then 0 else 1)) ≤ 1/3) :
    (((k*k)*ell : ℕ) : ℝ) / 15 ≤
      (q : ℝ) * (Nat.clog 2 (2 * 2^ell * (16*k+12)^2 + 1) : ℝ) := by
  let message (r : Fin m) (x : Slot k ell → Bool) (i : Fin q) :=
    dataAnswer (asWords x) (query r i)
  let decode (r : Fin m) (i : Slot k ell) (pre : Slot k ell → Bool)
      (ans : Fin q → Fin (2 * 2^ell * (16*k+12)^2 + 1)) : Bool :=
    let (a,j) := (slots (k:=k) (ell:=ell)).symm i
    let u := cmpWord a j pre
    read a u (output r (fun t => (ans t).val + (publicGraph a u).cut (query r t)))
  apply (augmented_index_transcript_bound μ message decode ?_).trans_eq
  · simp
  · intro x i
    obtain ⟨⟨a,j⟩,rfl⟩ := (slots (k:=k) (ell:=ell)).surjective i
    let u := cmpWord a j (bitPrefix (slot a j).val x)
    apply le_trans _ (herr (asWords x) a u)
    apply Finset.sum_le_sum
    intro r _
    apply mul_le_mul_of_nonneg_left _ (μ.nonneg r)
    have hslot : slots (a,j) = slot a j := rfl
    have hdec : decode r (slots (a,j)) (bitPrefix (slots (a,j)).val x) (message r x) =
        read a u (output r (fun i => (instanceGraph (asWords x) a u).cut (query r i))) := by
      simp only [decode, Equiv.symm_apply_apply]
      simp only [hslot, u, message, cast_dataAnswer, instanceGraph_cut]
    rw [hdec, hslot]
    let ans := output r (fun i => (instanceGraph (asWords x) a u).cut (query r i))
    change (if read a u ans = x (slot a j) then (0 : ℝ) else 1) ≤
      (if good (asWords x) a u ans then 0 else 1)
    by_cases he : good (asWords x) a u ans
    · rw [ite_eq_left he, correct _ _ _ _ he]
      simp only [u, cmpWord_correct, ite_true, le_refl]
    · rw [ite_eq_right he]
      split <;> norm_num

/-- With logarithmic word width, the transfer bound is quadratic in the graph size. -/
theorem quadratic_of_log_width
    (h : (((k*k)*Nat.clog 2 (16*k+12) : ℕ) : ℝ) / 15 ≤
      (q : ℝ) * (Nat.clog 2 (2 * 2^(Nat.clog 2 (16*k+12)) * (16*k+12)^2 + 1) : ℝ)) :
    (k : ℝ)^2 ≤ 75*q := by
  let w := Nat.clog 2 (16*k+12)
  have hw : 1 ≤ w := by
    by_contra he
    have hz : w = 0 := by omega
    have hp := Nat.le_pow_clog (by decide : 1 < 2) (16*k+12)
    change 16*k+12 ≤ 2^w at hp
    simp only [hz, pow_zero] at hp
    omega
  have hsize : 16*k+12 ≤ 2^w := Nat.le_pow_clog (by decide) _
  have hcap : 2 * 2^w * (16*k+12)^2 + 1 ≤ 2^(5*w) := by
    calc
      _ ≤ 2 * 2^w * (2^w)^2 + 1 := by gcongr
      _ = 2^(3*w+1) + 1 := by
        rw [show 3*w+1 = 1+w+w+w by omega]
        simp only [pow_add, pow_one]
        ring
      _ ≤ 2^(3*w+1+1) := by
        have hpos : 1 ≤ (2 : ℕ)^(3*w+1) := Nat.one_le_pow _ _ (by decide)
        rw [pow_succ]
        omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hlog : Nat.clog 2 (2 * 2^w * (16*k+12)^2 + 1) ≤ 5*w :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr hcap
  change (((k*k)*w : ℕ) : ℝ) / 15 ≤ _ at h
  have hlogR : (Nat.clog 2 (2 * 2^w * (16*k+12)^2 + 1) : ℝ) ≤ 5 * (w : ℝ) := by
    exact_mod_cast hlog
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have ht := h.trans (mul_le_mul_of_nonneg_left hlogR (Nat.cast_nonneg q))
  push_cast at ht
  apply le_of_mul_le_mul_right _ hwR
  nlinarith only [ht]


end
end CutQueryComplexity.Cut48.OneBatch.Weighted
