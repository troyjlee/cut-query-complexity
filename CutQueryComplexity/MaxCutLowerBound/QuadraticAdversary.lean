import CutQueryComplexity.MaxCutLowerBound.RationalKernel
import CutQueryComplexity.MaxCutLowerBound.Adversary
import CutQueryComplexity.MaxCutLowerBound.Model

/-! # An indistinguishable promised graph from a bounded kernel vector -/

set_option autoImplicit false
noncomputable section
namespace CutQueryComplexity.MaxCutLowerBound
open Finset Matrix
variable {n : ℕ}

theorem sign_row (z : Rigidity.Cube n) (e : Edge n) :
    Rigidity.products n z e = 1 - 2 * (cross (signShore z) e : ℝ) := by
  have h := congrArg (fun a : ℚ => (a : ℝ)) (sgnQ_mul_of_cross z e)
  simp only [Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_ofNat, cast_sgnQ] at h
  exact h

theorem sum_singleton_cross (e : Edge n) : ∑ i, cross {i} e = 2 := by
  have h (i : Fin n) : cross {i} e =
      (if i = e.1.1 then 1 else 0) + (if i = e.1.2 then 1 else 0) := by
    have hn := e.property.ne
    by_cases hi : i = e.1.1
    · subst i; simp [cross, hn, hn.symm]
    by_cases hj : i = e.1.2
    · subst i; simp [cross, hn, hn.symm]
    · simp [cross, hi, hj, Ne.symm hi, Ne.symm hj]
  simp [h, sum_add_distrib]
  norm_num

theorem zero_total {y : Edge n → ℚ} (hs : ∀ i, cross {i} ⬝ᵥ y = 0) :
    ∑ e, y e = 0 := by
  have h : ∑ i, cross {i} ⬝ᵥ y = 0 := sum_eq_zero fun i _ => hs i
  simp only [dotProduct] at h
  rw [sum_comm] at h
  simp_rw [← sum_mul, sum_singleton_cross, ← mul_sum] at h
  linarith

theorem cut_ge_correlation (z : Rigidity.Cube n) (y : Edge n → ℚ)
    (hy : ∀ e, |y e| < 1) (hz : ∑ e, y e = 0) :
    (Rigidity.products n).row z ⬝ᵥ (fun e => (y e : ℝ)) ≤
      ((cross (signShore z) ⬝ᵥ ((fun _ => (1:ℚ)) - y) : ℚ) : ℝ) := by
  have h0 : ∑ e, (y e : ℝ) = 0 := by exact_mod_cast hz
  rw [← add_zero (((cross (signShore z) ⬝ᵥ ((fun _ => (1:ℚ)) - y) : ℚ) : ℝ)), ← h0,
    dotProduct, dotProduct, Rat.cast_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  have he : -1 < (y e : ℝ) := by exact_mod_cast (abs_lt.mp (hy e)).1
  change Rigidity.products n z e * (y e : ℝ) ≤ _
  rw [sign_row]
  rcases cross_zero_or_one (signShore z) e with h|h
  · simp [h]
  · simp [h]
    linarith

/-- Any sufficiently small family of cuts and a proposed output can all
be preserved while another cut captures more than θ of the total mass. -/
theorem quadratic_adversary (Q : Finset (Finset (Fin n))) (S : Finset (Fin n))
    {θ : ℝ} (ht : 0 < θ) (ht1 : θ < 1)
    (hq : (Q.card : ℝ) + n + 1 < Fintype.card (Edge n) * (1-θ)^3/600) :
    ∃ (G : WeightedGraph (Fin n)) (U : Finset (Fin n)),
      Hard θ G ∧ Certificate.Consistent (unitComplete n) G Q ∧
      G.cut S = (unitComplete n).cut S ∧
      G.edgeMass = (Fintype.card (Edge n) : ℝ) ∧ θ * G.edgeMass < G.cut U := by
  classical
  obtain ⟨I,_,_,B,hc,_,hi,_,_,hker⟩ := exists_row_basis (keptShores Q S)
  let L := B.map (fun v => (v : ℝ))
  have hL : (L.rank : ℝ) < Fintype.card (Edge n) * (1-θ)^3/600 := by
    apply lt_of_le_of_lt _ hq
    exact_mod_cast (rank_le_card_height L).trans (hc.trans (card_keptShores_le Q S))
  have hm : 0 < (Fintype.card (Edge n) : ℝ) := by
    by_contra! h
    have hl : (Fintype.card (Edge n) : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [hl, zero_mul, zero_div] at hL
    exact (Nat.cast_nonneg _).not_gt hL
  -- Choose a strictly larger correlation still compatible with the finite rank bound.
  have he : ∃ b : ℝ, θ < b ∧ b < 1 ∧
      (L.rank : ℝ) < Fintype.card (Edge n) * (1-b)^3/600 := by
    have hcont : Continuous (fun b : ℝ => (Fintype.card (Edge n) : ℝ) * (1-b)^3/600) :=
      by fun_prop
    have hn := (isOpen_lt continuous_const hcont).mem_nhds hL
    obtain ⟨a,ha,hb⟩ := Metric.mem_nhds_iff.mp hn
    obtain ⟨b,hb',hbu⟩ := exists_between (lt_min ht1 (show θ < θ+a by linarith))
    refine ⟨b,hb',hbu.trans_le (min_le_left _ _),hb ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hb')]
    linarith [hbu.trans_le (min_le_right _ _)]
  obtain ⟨b,hb,hb1,hbr⟩ := he
  obtain ⟨z,h,hk,hsmall,hs⟩ := Rigidity.exists_kernel_witness L (ht.trans hb) hb1 hbr
  have hgap : θ * Fintype.card (Edge n) < (Rigidity.products n).row z ⬝ᵥ h := by
    rw [hs]
    exact mul_lt_mul_of_pos_right hb hm
  obtain ⟨y,hby,hy,hD⟩ := rational_kernel B hi _ _ hk hsmall hgap
  let w : Edge n → ℚ := (fun _ => 1) - y
  have hw (e : Edge n) : 0 < w e ∧ w e < 2 := by
    have hh := abs_lt.mp (hy e)
    change 0 < 1 - y e ∧ 1 - y e < 2
    constructor <;> linarith
  let G := ofWeights w (fun e => (hw e).1.le)
  have hsing (v : Fin n) : {v} ∈ keptShores Q S :=
    mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ v)))
  have hkeep (T) (hT : T ∈ keptShores Q S) :
      G.cut T = (unitComplete n).cut T := by
    unfold G w
    rw [cut_ofWeights, unitComplete_cut_eq_dot, dotProduct_sub, hker y hby T hT, sub_zero]
  have hdeg (v : Fin n) : G.degree v = (n:ℝ) - 1 := by
    rw [← WeightedGraph.cut_singleton, hkeep _ (hsing v), unitComplete_cut, card_singleton]
    ring
  have hmass : G.edgeMass = (Fintype.card (Edge n) : ℝ) := by
    have hsum : ∀ v, ∑ u, G.w v u = (n:ℝ) - 1 := hdeg
    unfold WeightedGraph.edgeMass
    simp only [hsum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith [two_mul_card_edge n]
  have hcut : θ * G.edgeMass < G.cut (signShore z) := by
    rw [hmass]
    unfold G
    rw [cut_ofWeights]
    exact hD.trans_le (cut_ge_correlation z y hy
      (zero_total fun i => hker y hby _ (hsing i)))
  refine ⟨G, signShore z, ⟨?_,hdeg,⟨_,hcut.le⟩⟩, ?_, hkeep S (mem_insert_self _ _), hmass, hcut⟩
  · intro u v huv
    refine ⟨wt w u v, ?_, ?_, rfl⟩
    · unfold wt
      split_ifs with h₁ h₂
      · exact (hw _).1
      · exact (hw _).1
      · exact absurd (le_antisymm (not_lt.mp h₂) (not_lt.mp h₁)) huv
    · unfold wt
      split_ifs with h₁ h₂
      · exact (hw _).2
      · exact (hw _).2
      · exact absurd (le_antisymm (not_lt.mp h₂) (not_lt.mp h₁)) huv
  · exact fun T ht => hkeep T (mem_insert_of_mem (mem_union_left _ ht))

end CutQueryComplexity.MaxCutLowerBound
