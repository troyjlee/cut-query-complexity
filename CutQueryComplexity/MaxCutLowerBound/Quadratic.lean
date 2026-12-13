import CutQueryComplexity.MaxCutLowerBound.QuadraticAdversary
import CutQueryComplexity.Model.Complexity

/-! # Quadratic deterministic lower bounds for approximating weighted Max-Cut

The constants below work both for a tree of arbitrary real linear queries
on all nonnegative real edge weights and for a cut-query tree on the
smaller promised family of rational weighted regular graphs. -/

set_option autoImplicit false
noncomputable section
namespace CutQueryComplexity.MaxCutLowerBound

theorem quadratic_parameters (c ρ : ℝ) (hc : 1/2 < c) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ θ κ : ℝ, ρ < θ ∧ θ < 1 ∧ 0 < κ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      κ * (n:ℝ)^2 + n + 1 < Fintype.card (Edge n) * (1-θ)^3/600 ∧
      (n:ℝ)^2 / 4 < c * (θ * Fintype.card (Edge n)) := by
  have hc' : 0 < 2*c := by linarith
  have hlt : max ρ (1/(2*c)) < 1 := max_lt hρ1 ((div_lt_one hc').mpr (by linarith))
  obtain ⟨θ,hθ,ht⟩ := exists_between hlt
  have hρθ := (le_max_left _ _).trans_lt hθ
  have hh := (div_lt_iff₀ hc').mp ((le_max_right _ _).trans_lt hθ)
  let κ := (1-θ)^3/4800
  have hκ : 0 < κ := by unfold κ; have := sub_pos.mpr ht; positivity
  have he : 0 < 2*c*θ-1 := by linarith
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (max 2 (max (2/κ) (2*c*θ/(2*c*θ-1))))
  refine ⟨θ,κ,hρθ,ht,hκ,n₀,fun n hn => ?_⟩
  have hn' := hn₀.trans_le (show (n₀:ℝ) ≤ n by exact_mod_cast hn)
  rw [max_lt_iff, max_lt_iff] at hn'
  have hn2 := hn'.1
  have hn0 : (0:ℝ) < n := by linarith
  have hcard := two_mul_card_edge n
  constructor
  · have hk := (div_lt_iff₀ hκ).mp hn'.2.1
    have hsmall : (n:ℝ) + 1 < κ * (n:ℝ)^2 := by
      nlinarith [mul_lt_mul_of_pos_right hk hn0]
    have hm : (n:ℝ)^2/4 ≤ Fintype.card (Edge n) := by nlinarith
    have hh' := mul_le_mul_of_nonneg_right hm
      (show 0 ≤ (1-θ)^3 from pow_nonneg (sub_nonneg.mpr ht.le) _)
    unfold κ at *
    linarith
  · have hnθ := (div_lt_iff₀ he).mp hn'.2.2
    linarith only [mul_lt_mul_of_pos_right hnθ hn0,
      congrArg (fun x : ℝ => c*θ*x) hcard]

/-- The graph promise in the original specification, with no logarithmic loss. -/
def QuadraticTarget : Prop :=
  ∀ c ρ : ℝ, 1 / 2 < c → c ≤ 1 → 0 < ρ → ρ < 1 →
    ∃ κ : ℝ, 0 < κ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ (q : ℕ) (T : Tree n q), Correct T c ρ →
        ∃ G : WeightedGraph (Fin n), Hard ρ G ∧ κ * (n:ℝ)^2 ≤ (T.cost G.cut : ℝ)

theorem deterministic_maxCut_quadratic : QuadraticTarget := by
  intro c ρ hc _ hρ hρ1
  obtain ⟨θ,κ,hθ,hθ1,hκ,n₀,h⟩ := quadratic_parameters c ρ hc hρ hρ1
  refine ⟨κ,hκ,n₀,fun n hn q T hT => ?_⟩
  obtain ⟨hbudget,hgap⟩ := h n hn
  have hx : 0 ≤ κ * (n:ℝ)^2 := by positivity
  suffices ∀ b : ℕ, (b:ℝ) ≤ κ*(n:ℝ)^2 → ∀ T' : Tree n b, ¬Correct T' c ρ by
    obtain ⟨G,hG,hcost⟩ := exists_run_above_threshold T hx hT this
    exact ⟨G,hG,hcost.le⟩
  intro b hb T'
  apply fails_of_family (unitComplete n)
  intro Q S hQ
  have hQ' : (Q.card : ℝ) ≤ b := by exact_mod_cast hQ
  obtain ⟨G,U,hG,hcons,hout,hmass,hcut⟩ :=
    quadratic_adversary Q S (hρ.trans hθ) hθ1 (by linarith)
  have hm : 0 ≤ G.edgeMass := hmass.symm ▸ Nat.cast_nonneg _
  have hρG : Hard ρ G :=
    ⟨hG.1,hG.2.1, U, (mul_le_mul_of_nonneg_right hθ.le hm).trans hcut.le⟩
  refine ⟨G,U,hρG,hcons,?_⟩
  rw [hout]
  rw [hmass] at hcut
  exact (unitComplete_cut_le S).trans_lt (hgap.trans
    (mul_lt_mul_of_pos_left hcut (by linarith)))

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
