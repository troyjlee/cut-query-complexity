import CutQueryComplexity.MaxCutLowerBound.LinearQueries

/-! # The regular, nearly bipartite promise for arbitrary real linear queries

The adversary keeps the singleton cuts fixed, so all weighted degrees
remain n - 1. The measured cost is on a promised input even when the
unit input itself lies outside the promise. -/

set_option autoImplicit false
noncomputable section
namespace CutQueryComplexity.MaxCutLowerBound
open Finset Matrix Rigidity

variable {n q : ℕ}

def incident (i : Fin n) (e : Edge n) : ℝ := cross {i} e

def LinearHard (ρ : ℝ) (w : Edge n → ℝ) : Prop :=
  (∀ e, 0 < w e ∧ w e < 2) ∧ (∀ i, incident i ⬝ᵥ w = (n:ℝ)-1) ∧
    ∃ z, ρ * (∑ e, w e) ≤ (cuts n).row z ⬝ᵥ w

def LinearPromiseCorrect (T : LinearTree n q) (c ρ : ℝ) : Prop :=
  ∀ w : Edge n → ℝ, LinearHard ρ w → ∀ z,
    c * ((cuts n).row z ⬝ᵥ w) ≤ (cuts n).row (T.eval (readLinear w)) ⬝ᵥ w

private theorem incident_total (h : Edge n → ℝ) (hh : ∀ i, incident i ⬝ᵥ h = 0) :
    ∑ e, h e = 0 := by
  have hs (e : Edge n) : ∑ i, incident i e = 2 := by
    unfold incident
    exact_mod_cast sum_singleton_cross e
  have ha : ∑ i, incident i ⬝ᵥ h = 0 := sum_eq_zero fun i _ => hh i
  simp only [dotProduct] at ha
  rw [sum_comm] at ha
  simp_rw [← sum_mul, hs, ← mul_sum] at ha
  linarith

private theorem incident_unit (i : Fin n) : incident i ⬝ᵥ (fun _ => 1) = (n:ℝ)-1 := by
  have h := unitComplete_cut ({i} : Finset (Fin n))
  rw [unitComplete_cut_eq_dot, card_singleton] at h
  simpa [incident, dotProduct] using h

private theorem real_cut_weight (z : Cube n) (h : Edge n → ℝ) (hs : ∀ e, |h e| < 1)
    (hz : ∑ e, h e = 0) :
    (products n).row z ⬝ᵥ h ≤ (cuts n).row z ⬝ᵥ ((fun _ => 1) - h) := by
  rw [← add_zero ((cuts n).row z ⬝ᵥ ((fun _ => 1) - h)), ← hz, dotProduct, dotProduct,
    ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  change products n z e * h e ≤ (1 - products n z e)/2 * (1-h e) + h e
  rw [sign_row]
  rcases cross_zero_or_one (signShore z) e with he|he
  · simp [he]
  · simp [he]
    linarith [(abs_lt.mp (hs e)).1]

theorem linear_adversary (Q : Finset (Edge n → ℝ)) (s : Cube n)
    {θ : ℝ} (ht : 0 < θ) (ht1 : θ < 1)
    (hq : (Q.card : ℝ) + n + 1 < Fintype.card (Edge n) * (1-θ)^3/600) :
    ∃ (w : Edge n → ℝ) (z : Cube n), LinearHard θ w ∧
      (∀ a ∈ Q, readLinear w a = readLinear (fun _ => 1) a) ∧
      (cuts n).row s ⬝ᵥ w = (cuts n).row s ⬝ᵥ (fun _ => 1) ∧
      ∑ e, w e = (Fintype.card (Edge n) : ℝ) ∧
      θ * Fintype.card (Edge n) ≤ (cuts n).row z ⬝ᵥ w := by
  classical
  let L : Matrix (Q ⊕ Fin n ⊕ Unit) (Edge n) ℝ :=
    Matrix.of (Sum.elim (fun a : Q => a.val) (Sum.elim incident (fun _ => (cuts n).row s)))
  have hr : (L.rank : ℝ) < Fintype.card (Edge n) * (1-θ)^3/600 := by
    apply lt_of_le_of_lt _ hq
    have hc := rank_le_card_height L
    simp only [Fintype.card_sum,Fintype.card_coe,Fintype.card_unit,Fintype.card_fin] at hc
    exact_mod_cast hc.trans_eq (Nat.add_assoc _ _ _).symm
  obtain ⟨z,h,hk,hs,hcorr⟩ := exists_kernel_witness L ht ht1 hr
  let w : Edge n → ℝ := (fun _ => 1) - h
  have keep (a : Q ⊕ Fin n ⊕ Unit) : L.row a ⬝ᵥ w = L.row a ⬝ᵥ (fun _ => 1) := by
    have ha : L.row a ⬝ᵥ h = 0 := congrFun hk a
    unfold w
    rw [dotProduct_sub, ha, sub_zero]
  have hz := incident_total h fun i => congrFun hk (.inr (.inl i))
  have hm : ∑ e, w e = (Fintype.card (Edge n) : ℝ) := by
    simp [w, sum_sub_distrib, hz]
  have hc : θ * Fintype.card (Edge n) ≤ (cuts n).row z ⬝ᵥ w :=
    hcorr.ge.trans (real_cut_weight z h hs hz)
  refine ⟨w,z,⟨?_,?_,z,by rw [hm]; exact hc⟩,fun a ha => keep (.inl ⟨a,ha⟩),
    keep (.inr (.inr ())),hm,hc⟩
  · intro e
    change 0 < 1-h e ∧ 1-h e < 2
    constructor <;> linarith [abs_lt.mp (hs e)]
  · intro i
    exact (keep (.inr (.inl i))).trans (incident_unit i)


private theorem fails_linear_promise {c ρ θ : ℝ} (hρ : 0 < ρ) (hc : 0 < c)
    (hθ : ρ < θ) (ht : θ < 1) (hq : (q:ℝ)+n+1 < Fintype.card (Edge n)*(1-θ)^3/600)
    (hg : (n:ℝ)^2 / 4 < c * (θ * Fintype.card (Edge n))) (T : LinearTree n q) :
    ¬ LinearPromiseCorrect T c ρ := by
  intro hT
  let u := readLinear (n := n) (fun _ => 1)
  obtain ⟨Q,hQ,he⟩ := transcript_finset T u
  have hq' : (Q.card : ℝ) ≤ q := by exact_mod_cast hQ.trans (T.cost_le u)
  obtain ⟨w,z,hw,ha,ho,hm,hz⟩ :=
    linear_adversary Q (T.eval u) (hρ.trans hθ) ht (by linarith)
  have hp : LinearHard ρ w := by
    refine ⟨hw.1,hw.2.1,z,?_⟩
    rw [hm]
    exact (mul_le_mul_of_nonneg_right hθ.le (Nat.cast_nonneg _)).trans hz
  have h := hT w hp z
  rw [he _ ha, ho, unit_cut] at h
  exact (not_lt_of_ge h) ((unitComplete_cut_le _).trans_lt
    (hg.trans_le (mul_le_mul_of_nonneg_left hz hc.le)))

/-- The quadratic lower bound for real linear queries on promised inputs, with explicit
constants: for `max ρ (1/(2c)) < θ < 1` and `n > max (2/κ) (2cθ/(2cθ - 1))`, where
`κ = (1 - θ)³ / 4800`, every tree that is correct on promised inputs makes at least
`κ n²` queries on some promised input. -/
theorem linear_maxCut_promised_explicit {c ρ θ : ℝ} (hc : 1/2 < c) (hρ : 0 < ρ)
    (hρθ : ρ < θ) (hcθ : 1/(2*c) < θ) (hθ1 : θ < 1) {n : ℕ} (hn : quadraticThreshold c θ < (n:ℝ))
    {q : ℕ} (T : LinearTree n q) (hT : LinearPromiseCorrect T c ρ) :
    ∃ w : Edge n → ℝ, LinearHard ρ w ∧ quadraticKappa θ*(n:ℝ)^2 ≤ (T.cost (readLinear w) : ℝ) := by
  obtain ⟨hnum,hgap⟩ := quadratic_parameters_explicit hc hcθ hθ1 hn
  have hκ := quadraticKappa_pos hθ1
  let b := ⌊quadraticKappa θ * (n:ℝ)^2⌋₊
  have hb : (b:ℝ) ≤ quadraticKappa θ * (n:ℝ)^2 := Nat.floor_le (by positivity)
  let T' : LinearTree n b := DTree.map (fun o : Option (Cube n) => o.getD (fun _ => false))
    (Prog.toDTree (GHReduction.liftDTree T) b)
  by_contra! hv
  apply fails_linear_promise hρ (by linarith : 0 < c) hρθ hθ1 (by linarith) hgap T'
  intro w hw
  have hcost : T.cost (readLinear w) ≤ b := Nat.le_floor (hv w hw).le
  have hp : Prog.cost (readLinear w) (GHReduction.liftDTree T) ≤ b := by simpa using hcost
  have heval : T'.eval (readLinear w) = T.eval (readLinear w) := by
    simp [T', Prog.toDTree_eval (readLinear w) _ b hp]
  rw [heval]
  exact hT w hw

/-- Even when correctness is required only on promised real inputs, some
promised input costs quadratically many real linear queries. -/
theorem linear_maxCut_promised_quadratic (c ρ : ℝ) (hc : 1/2 < c)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ q : ℕ, ∀ T : LinearTree n q, LinearPromiseCorrect T c ρ →
        ∃ w : Edge n → ℝ, LinearHard ρ w ∧ κ*(n:ℝ)^2 ≤ (T.cost (readLinear w) : ℝ) := by
  obtain ⟨θ,hρθ,hcθ,ht⟩ := exists_theta hc hρ1
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (quadraticThreshold c θ)
  exact ⟨quadraticKappa θ, quadraticKappa_pos ht, n₀, fun n hn q T hT =>
    linear_maxCut_promised_explicit hc hρ hρθ hcθ ht
      (hn₀.trans_le (show (n₀:ℝ) ≤ n by exact_mod_cast hn)) T hT⟩

end CutQueryComplexity.MaxCutLowerBound
