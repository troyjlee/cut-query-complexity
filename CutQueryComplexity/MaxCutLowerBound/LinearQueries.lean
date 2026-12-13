import CutQueryComplexity.MaxCutLowerBound.Quadratic

/-! # Arbitrary adaptive real linear queries for Max-Cut

The input is any nonnegative vector of real weights on the unordered
pairs. The lower bound holds on the all-ones transcript itself. -/

set_option autoImplicit false
noncomputable section
namespace CutQueryComplexity.MaxCutLowerBound
open Finset Matrix Rigidity

abbrev LinearTree (n q : ℕ) := DTree (Edge n → ℝ) ℝ (Cube n) q

def readLinear {n : ℕ} (w a : Edge n → ℝ) := a ⬝ᵥ w

def LinearCorrect {n q : ℕ} (T : LinearTree n q) (c : ℝ) : Prop :=
  ∀ w : Edge n → ℝ, 0 ≤ w → ∀ z,
    c * ((cuts n).row z ⬝ᵥ w) ≤ (cuts n).row (T.eval (readLinear w)) ⬝ᵥ w

theorem transcript_finset {A O : Type} {q : ℕ} (T : DTree A ℝ O q) (read : A → ℝ) :
    ∃ Q : Finset A, Q.card ≤ T.cost read ∧
      ∀ r : A → ℝ, (∀ a ∈ Q, r a = read a) → T.eval r = T.eval read := by
  classical
  induction q with
  | zero => exact ⟨∅,by simp,fun _ _ => rfl⟩
  | succ q ih =>
    rcases T with o | ⟨a,next⟩
    · exact ⟨∅,by simp,fun _ _ => rfl⟩
    · obtain ⟨Q,hQ,h⟩ := ih (next (read a))
      refine ⟨insert a Q, (card_insert_le _ _).trans (Nat.succ_le_succ hQ), ?_⟩
      intro r hr
      change (next (r a)).eval r = (next (read a)).eval read
      rw [hr _ (mem_insert_self _ _)]
      exact h r fun b hb => hr b (mem_insert_of_mem hb)

theorem unit_cut (n : ℕ) (z : Cube n) :
    (cuts n).row z ⬝ᵥ (fun _ => 1) = (unitComplete n).cut (signShore z) := by
  rw [unitComplete_cut_eq_dot, dotProduct, dotProduct, Rat.cast_sum]
  apply sum_congr rfl
  intro i _
  change (1 - products n z i)/2 * 1 = _
  rw [sign_row]
  push_cast
  ring

/-- The queries made at the unit input, plus the returned cut, certify
the approximation threshold. -/
theorem linear_transcript_certificate {n q : ℕ} (T : LinearTree n q) {c B : ℝ}
    (hc : 0 < c) (hT : LinearCorrect T c) (hB : (n:ℝ)^2 / 4 ≤ c*B) :
    ∃ Q : Finset (Edge n → ℝ), Q.card ≤ T.cost (readLinear (fun _ => 1)) + 1 ∧
      Certifies (Matrix.of (fun a : Q => (a : Edge n → ℝ))) B := by
  classical
  let w₀ : Edge n → ℝ := fun _ => 1
  let z₀ := T.eval (readLinear w₀)
  obtain ⟨Q,hQ,hreplay⟩ := transcript_finset T (readLinear w₀)
  let Q' := insert ((cuts n).row z₀) Q
  refine ⟨Q', (card_insert_le _ _).trans (Nat.succ_le_succ hQ), ?_⟩
  intro w hw he z
  have hkeep (a) (ha : a ∈ Q') : readLinear w a = readLinear w₀ a := congrFun he ⟨a,ha⟩
  have hz : T.eval (readLinear w) = z₀ :=
    hreplay _ fun a ha => hkeep a (mem_insert_of_mem ha)
  have ho : (cuts n).row z₀ ⬝ᵥ w = (cuts n).row z₀ ⬝ᵥ w₀ :=
    hkeep _ (mem_insert_self _ _)
  have h := hT w hw z
  rw [hz, ho] at h
  exact le_of_mul_le_mul_left (h.trans
    ((unit_cut n z₀).le.trans ((unitComplete_cut_le _).trans hB))) hc

/-- Every deterministic c-approximation with c > 1/2 makes quadratically
many linear queries already at the unit complete graph. -/
theorem linear_maxCut_quadratic (c : ℝ) (hc : 1/2 < c) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ q : ℕ, ∀ T : LinearTree n q, LinearCorrect T c →
        κ * (n:ℝ)^2 ≤ (T.cost (readLinear (fun _ => 1)) : ℝ) := by
  obtain ⟨θ,κ,_,ht,hκ,n₀,h⟩ := quadratic_parameters c (1/2) hc (by norm_num) (by norm_num)
  refine ⟨κ,hκ,n₀,fun n hn q T hT => ?_⟩
  obtain ⟨hnum,hgap⟩ := h n hn
  let m : ℝ := Fintype.card (Edge n)
  have hm : 0 < m := by
    have hm0 : 0 ≤ m := Nat.cast_nonneg _
    by_contra! hz
    have he : m = 0 := le_antisymm hz hm0
    change (n:ℝ)^2/4 < c * (θ*m) at hgap
    rw [he, mul_zero, mul_zero] at hgap
    nlinarith
  obtain ⟨Q,hQ,hcert⟩ := linear_transcript_certificate T (by linarith : 0 < c) hT hgap.le
  have hb : θ*m < m := mul_lt_of_lt_one_left hm ht
  have hr := linear_certificate_rank _ hb hcert
  rw [mul_div_cancel_right₀ _ hm.ne'] at hr
  have hle := hr.trans (Nat.cast_le.mpr (rank_le_card_height _))
  rw [Fintype.card_coe] at hle
  have hq : (Q.card : ℝ) ≤ T.cost (readLinear (fun _ => 1)) + (1:ℝ) := by exact_mod_cast hQ
  change κ * (n:ℝ)^2 + n + 1 < m * (1-θ)^3/600 at hnum
  change m * (1-θ)^3/75 ≤ (Q.card:ℝ) at hle
  linarith [Nat.cast_nonneg (α := ℝ) n, show 0 ≤ m*(1-θ)^3 by
    have := sub_pos.mpr ht; positivity]

end CutQueryComplexity.MaxCutLowerBound
