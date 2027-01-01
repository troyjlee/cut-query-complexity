import CutQueryComplexity.MaxCutLowerBound.QuadraticAdversary
import CutQueryComplexity.Model.Complexity

/-! # Quadratic deterministic lower bounds for approximating weighted Max-Cut

The constants below work both for a tree of arbitrary real linear queries
on all nonnegative real edge weights and for a cut-query tree on the
smaller promised family of rational weighted regular graphs. -/

set_option autoImplicit false
noncomputable section
namespace CutQueryComplexity.MaxCutLowerBound

/-- The constant of the quadratic lower bounds for a given `θ`: `κ = (1 - θ)³ / 4800`. -/
def quadraticKappa (θ : ℝ) : ℝ := (1-θ)^3/4800

theorem quadraticKappa_pos {θ : ℝ} (ht : θ < 1) : 0 < quadraticKappa θ := by
  unfold quadraticKappa; have := sub_pos.mpr ht; positivity

/-- The threshold on `n` of the quadratic lower bounds:
`max (2 / κ) (2cθ / (2cθ - 1))` with `κ = (1 - θ)³ / 4800`. -/
def quadraticThreshold (c θ : ℝ) : ℝ := max (2 / quadraticKappa θ) (2*c*θ/(2*c*θ-1))

/-- The two numerical facts behind the quadratic lower bounds, with explicit constants:
for `1/(2c) < θ < 1`, `κ = (1 - θ)³ / 4800` and every `n > max (2/κ) (2cθ/(2cθ - 1))`. -/
theorem quadratic_parameters_explicit {c θ : ℝ} (hc : 1/2 < c) (hcθ : 1/(2*c) < θ)
    (ht : θ < 1) {n : ℕ} (hn : quadraticThreshold c θ < (n:ℝ)) :
    quadraticKappa θ * (n:ℝ)^2 + n + 1 < Fintype.card (Edge n) * (1-θ)^3/600 ∧
      (n:ℝ)^2 / 4 < c * (θ * Fintype.card (Edge n)) := by
  have hc' : 0 < 2*c := by linarith
  have hh := (div_lt_iff₀ hc').mp hcθ
  have hκ : 0 < quadraticKappa θ := quadraticKappa_pos ht
  have he : 0 < 2*c*θ-1 := by linarith
  have hθ0 : 0 < θ := lt_trans (by positivity) hcθ
  have hκ1 : quadraticKappa θ < 1 := by
    unfold quadraticKappa
    have h1 : (1-θ)^3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    linarith
  unfold quadraticThreshold at hn
  rw [max_lt_iff] at hn
  have hn2 : (2:ℝ) < n := by
    have : (2:ℝ) < 2 / quadraticKappa θ := by rw [lt_div_iff₀ hκ]; linarith
    linarith [hn.1]
  have hn0 : (0:ℝ) < n := by linarith
  have hcard := two_mul_card_edge n
  constructor
  · have hk := (div_lt_iff₀ hκ).mp hn.1
    have hsmall : (n:ℝ) + 1 < quadraticKappa θ * (n:ℝ)^2 := by
      nlinarith [mul_lt_mul_of_pos_right hk hn0]
    have hm : (n:ℝ)^2/4 ≤ Fintype.card (Edge n) := by nlinarith
    have hh' := mul_le_mul_of_nonneg_right hm
      (show 0 ≤ (1-θ)^3 from pow_nonneg (sub_nonneg.mpr ht.le) _)
    unfold quadraticKappa at *
    linarith
  · have hnθ := (div_lt_iff₀ he).mp hn.2
    linarith only [mul_lt_mul_of_pos_right hnθ hn0,
      congrArg (fun x : ℝ => c*θ*x) hcard]

/-- For `c > 1/2` and `ρ < 1` there is `θ` with `max ρ (1/(2c)) < θ < 1`. -/
theorem exists_theta {c ρ : ℝ} (hc : 1/2 < c) (hρ1 : ρ < 1) :
    ∃ θ : ℝ, ρ < θ ∧ 1/(2*c) < θ ∧ θ < 1 := by
  have hc' : 0 < 2*c := by linarith
  have hlt : max ρ (1/(2*c)) < 1 := max_lt hρ1 ((div_lt_one hc').mpr (by linarith))
  obtain ⟨θ,hθ,ht⟩ := exists_between hlt
  exact ⟨θ, (le_max_left _ _).trans_lt hθ, (le_max_right _ _).trans_lt hθ, ht⟩

theorem quadratic_parameters (c ρ : ℝ) (hc : 1/2 < c) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ θ κ : ℝ, ρ < θ ∧ θ < 1 ∧ 0 < κ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      κ * (n:ℝ)^2 + n + 1 < Fintype.card (Edge n) * (1-θ)^3/600 ∧
      (n:ℝ)^2 / 4 < c * (θ * Fintype.card (Edge n)) := by
  have _ := hρ
  obtain ⟨θ,hρθ,hcθ,ht⟩ := exists_theta hc hρ1
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (quadraticThreshold c θ)
  exact ⟨θ, quadraticKappa θ, hρθ, ht, quadraticKappa_pos ht, n₀, fun n hn =>
    quadratic_parameters_explicit hc hcθ ht
      (hn₀.trans_le (show (n₀:ℝ) ≤ n by exact_mod_cast hn))⟩

/-- The graph promise in the original specification, with no logarithmic loss. -/
def QuadraticTarget : Prop :=
  ∀ c ρ : ℝ, 1 / 2 < c → c ≤ 1 → 0 < ρ → ρ < 1 →
    ∃ κ : ℝ, 0 < κ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ (q : ℕ) (T : Tree n q), Correct T c ρ →
        ∃ G : WeightedGraph (Fin n), Hard ρ G ∧ κ * (n:ℝ)^2 ≤ (T.cost G.cut : ℝ)

/-- The quadratic lower bound for cut queries on promised rational inputs, with explicit
constants: for `max ρ (1/(2c)) < θ < 1` and `n > max (2/κ) (2cθ/(2cθ - 1))`, where
`κ = (1 - θ)³ / 4800`, every correct tree makes at least `κ n²` queries on some promised
input. -/
theorem deterministic_maxCut_quadratic_explicit {c ρ θ : ℝ} (hc : 1/2 < c) (hρ : 0 < ρ)
    (hρθ : ρ < θ) (hcθ : 1/(2*c) < θ) (hθ1 : θ < 1) {n : ℕ} (hn : quadraticThreshold c θ < (n:ℝ))
    {q : ℕ} (T : Tree n q) (hT : Correct T c ρ) :
    ∃ G : WeightedGraph (Fin n), Hard ρ G ∧ quadraticKappa θ * (n:ℝ)^2 ≤ (T.cost G.cut : ℝ) := by
  obtain ⟨hbudget,hgap⟩ := quadratic_parameters_explicit hc hcθ hθ1 hn
  have hκ := quadraticKappa_pos hθ1
  have hx : 0 ≤ quadraticKappa θ * (n:ℝ)^2 := by positivity
  suffices ∀ b : ℕ, (b:ℝ) ≤ quadraticKappa θ*(n:ℝ)^2 → ∀ T' : Tree n b, ¬Correct T' c ρ by
    obtain ⟨G,hG,hcost⟩ := exists_run_above_threshold T hx hT this
    exact ⟨G,hG,hcost.le⟩
  intro b hb T'
  apply fails_of_family (unitComplete n)
  intro Q S hQ
  have hQ' : (Q.card : ℝ) ≤ b := by exact_mod_cast hQ
  obtain ⟨G,U,hG,hcons,hout,hmass,hcut⟩ :=
    quadratic_adversary Q S (hρ.trans hρθ) hθ1 (by linarith)
  have hm : 0 ≤ G.edgeMass := hmass.symm ▸ Nat.cast_nonneg _
  have hρG : Hard ρ G :=
    ⟨hG.1,hG.2.1, U, (mul_le_mul_of_nonneg_right hρθ.le hm).trans hcut.le⟩
  refine ⟨G,U,hρG,hcons,?_⟩
  rw [hout]
  rw [hmass] at hcut
  exact (unitComplete_cut_le S).trans_lt (hgap.trans
    (mul_lt_mul_of_pos_left hcut (by linarith)))

theorem deterministic_maxCut_quadratic : QuadraticTarget := by
  intro c ρ hc _ hρ hρ1
  obtain ⟨θ,hρθ,hcθ,ht⟩ := exists_theta hc hρ1
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (quadraticThreshold c θ)
  exact ⟨quadraticKappa θ, quadraticKappa_pos ht, n₀, fun n hn q T hT =>
    deterministic_maxCut_quadratic_explicit hc hρ hρθ hcθ ht
      (hn₀.trans_le (show (n₀:ℝ) ≤ n by exact_mod_cast hn)) T hT⟩

theorem deterministicComplexity_maxCut_quadratic (c ρ : ℝ) (hc : 1 / 2 < c) (hc1 : c ≤ 1)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ((⌈κ * (n : ℝ)^2⌉₊ : ℕ) : WithTop ℕ) ≤
        deterministicComplexity
          (fun G : {G : WeightedGraph (Fin n) // Hard ρ G} => G.1.cut)
          (fun G S => Good c G.1 S) := by
  obtain ⟨κ,hκ,n₀,h⟩ := deterministic_maxCut_quadratic c ρ hc hc1 hρ hρ1
  refine ⟨κ,hκ,n₀,fun n hn => le_queryComplexity fun q hq => ?_⟩
  obtain ⟨T,hT⟩ := hq
  obtain ⟨G,_,hcost⟩ := h n hn q T fun G hG => hT ⟨G,hG⟩
  have hu : (T.cost G.cut : ℝ) ≤ q := by exact_mod_cast T.cost_le G.cut
  exact_mod_cast Nat.ceil_le.mpr (hcost.trans hu)

theorem maxCut_51_99_quadratic :
    ∃ κ : ℝ, 0 < κ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ (q : ℕ) (T : Tree n q), Correct T (51/100) (99/100) →
        ∃ G : WeightedGraph (Fin n), Hard (99/100) G ∧ κ * (n:ℝ)^2 ≤ (T.cost G.cut : ℝ) :=
  deterministic_maxCut_quadratic _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end CutQueryComplexity.MaxCutLowerBound
