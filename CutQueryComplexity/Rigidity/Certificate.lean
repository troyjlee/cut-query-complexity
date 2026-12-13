import CutQueryComplexity.Rigidity.Separation

/-! # Upper certificates at the unit graph for arbitrary real linear queries

The proof uses separation of a simplex from the row span. In particular it
does not require assuming a linear programming duality theorem. -/

set_option autoImplicit false
noncomputable section
namespace CutQueryComplexity.Rigidity
open Finset Matrix

variable {I E : Type} [Fintype E] {n : ℕ}

def rowSpace (L : Matrix I E ℝ) := Submodule.span ℝ (Set.range L.row)

/-- The query answers at unit weights certify an upper bound on every cut
for every nonnegative real weighting consistent with these answers. -/
def Certifies (L : Matrix I (Pair n) ℝ) (B : ℝ) : Prop :=
  ∀ w : Pair n → ℝ, 0 ≤ w → L *ᵥ w = L *ᵥ (fun _ => 1) →
    ∀ z, (cuts n).row z ⬝ᵥ w ≤ B

private theorem majorant (L : Matrix I E ℝ) (c : E → ℝ) {B : ℝ}
    (h : ∀ w : E → ℝ, 0 ≤ w → L *ᵥ w = L *ᵥ (fun _ => 1) → c ⬝ᵥ w ≤ B) :
    ∃ x ∈ rowSpace L, c ≤ x ∧ ∑ i, x i ≤ B := by
  classical
  let U := rowSpace L
  let K : Set (E → ℝ) := {v | c ≤ v ∧ ∑ i, v i ≤ B}
  have hc : ∑ i, c i ≤ B := by simpa [dotProduct] using h (fun _ => 1) (fun _ => zero_le_one) rfl
  have hk : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    change c ≤ x ∧ ∑ i, x i ≤ B at hx
    change c ≤ y ∧ ∑ i, y i ≤ B at hy
    constructor
    · intro i
      change c i ≤ a*x i + b*y i
      linarith [congrArg (fun t : ℝ => t * c i) hab, mul_le_mul_of_nonneg_left (hx.1 i) ha, mul_le_mul_of_nonneg_left (hy.1 i) hb]
    · change ∑ i, (a*x i + b*y i) ≤ B
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      linarith [congrArg (fun t : ℝ => t * B) hab, mul_le_mul_of_nonneg_left hx.2 ha, mul_le_mul_of_nonneg_left hy.2 hb]
  let p := B - ∑ i, c i
  have hp : 0 ≤ p := sub_nonneg.mpr hc
  let v (i : E) := c + Pi.single i p
  have hv : Set.range v ⊆ K := by
    rintro _ ⟨i,rfl⟩
    constructor
    · intro j
      simp [v, Pi.single_apply]; split <;> linarith
    · simp [v, sum_add_distrib, Pi.single_apply, p]
  by_contra! hn
  have dis : ∀ u ∈ U, u ∉ K := fun u hu hh => (hn u hu hh.1).not_ge hh.2
  obtain ⟨g,hg,hpos⟩ := separate U hk dis ((Set.finite_range v).insert c)
    (Set.insert_subset ⟨le_rfl,hc⟩ hv)
  have hD := hpos _ (Set.mem_insert c _)
  have hrow (i : I) : L.row i ⬝ᵥ g = 0 := hg _ (Submodule.subset_span (Set.mem_range_self i))
  have ht (t : ℝ) (hw : ∀ i, 0 ≤ 1 + t*g i) : t * (c ⬝ᵥ g) ≤ p := by
    let w : E → ℝ := (fun _ => 1) + t • g
    have hL : L *ᵥ w = L *ᵥ (fun _ => 1) := by
      funext i
      change L.row i ⬝ᵥ ((fun _ => 1) + t • g) = _
      rw [dotProduct_add, dotProduct_smul, hrow, smul_zero, add_zero]
      rfl
    have hu := h w hw hL
    unfold w at hu
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hu
    simpa [p, dotProduct] using (le_sub_iff_add_le'.mpr hu)
  by_cases hnn : ∀ i, 0 ≤ g i
  · have ha := ht ((p+1)/(c ⬝ᵥ g)) (fun i =>
      add_nonneg zero_le_one (mul_nonneg (div_nonneg (by linarith) hD.le) (hnn i)))
    rw [div_mul_cancel₀ _ hD.ne'] at ha
    linarith
  push Not at hnn
  obtain ⟨i,hi⟩ := hnn
  let _ : Nonempty E := ⟨i⟩
  obtain ⟨j,hj⟩ := Finite.exists_min g
  have hneg : g j < 0 := (hj i).trans_lt hi
  have ha := ht (1/(-g j)) (by
    intro l
    rw [div_mul_eq_mul_div, one_mul]
    have hq := (le_div_iff₀ (neg_pos.mpr hneg)).mpr
      (show (-1:ℝ) * -g j ≤ g l by linarith [hj l])
    linarith)
  have hh := hpos (v j) (Set.mem_insert_of_mem _ (Set.mem_range_self j))
  unfold v at hh
  rw [add_dotProduct, single_dotProduct] at hh
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (neg_pos.mpr hneg)] at ha
  linarith

theorem certifies_iff (L : Matrix I (Pair n) ℝ) (B : ℝ) :
    Certifies L B ↔ ∃ X : Matrix (Cube n) (Pair n) ℝ,
      (∀ z, X.row z ∈ rowSpace L) ∧ (∀ z e, cuts n z e ≤ X z e) ∧
      ∀ z, ∑ e, X z e ≤ B := by
  constructor
  · intro h
    choose v hv hd hb using fun z => majorant L ((cuts n).row z) (B := B)
      (fun w hw hl => h w hw hl z)
    exact ⟨Matrix.of v, hv, hd, hb⟩
  · rintro ⟨X,hrow,hx,hb⟩ w hw he z
    have hkeep : X.row z ⬝ᵥ w = X.row z ⬝ᵥ (fun _ => 1) := by
      have hmem := hrow z
      unfold rowSpace at hmem
      generalize X.row z = v at hmem ⊢
      induction hmem using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨i,rfl⟩ := hu
        exact congrFun he i
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [add_dotProduct, add_dotProduct, h1, h2]
      | smul c _ _ hc => rw [smul_dotProduct, smul_dotProduct, hc]
    apply le_trans (b := X.row z ⬝ᵥ w)
    · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hx z i) (hw i)
    · rw [hkeep]
      simpa [dotProduct] using hb z

/-- Formulation 1 gives a lower bound on the rank of the actual queries. -/
theorem linear_certificate_rank [Fintype I] (L : Matrix I (Pair n) ℝ)
    {B : ℝ} (hb : B < Fintype.card (Pair n)) (h : Certifies L B) :
    (Fintype.card (Pair n) : ℝ) * (1-B/Fintype.card (Pair n))^3/75 ≤ (L.rank : ℝ) := by
  obtain ⟨X,hX,hc,hr⟩ := (certifies_iff L B).mp h
  apply le_trans (rank_of_budget X hc hb hr)
  apply Nat.cast_le.mpr
  rw [rank_eq_finrank_span_row L]
  exact rank_of_rows X (rowSpace L) hX

/-- A row basis is a list of queries of length exactly the rank. -/
private theorem compress_rows (X : Matrix I E ℝ) [Fintype I] :
    ∃ k : ℕ, k = X.rank ∧ ∃ L : Matrix (Fin k) E ℝ, ∀ i, X.row i ∈ rowSpace L := by
  classical
  obtain ⟨κ,a,ha,hs,hi⟩ := exists_linearIndependent' ℝ X.row
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  let B : Matrix κ E ℝ := Matrix.of fun i j => X (a i) j
  let e := (Fintype.equivFin κ).symm
  let L : Matrix (Fin (Fintype.card κ)) E ℝ := Matrix.of fun i j => B (e i) j
  refine ⟨Fintype.card κ, ?_, L, fun i => ?_⟩
  · symm
    rw [rank_eq_finrank_span_row, ← hs]
    exact (rank_eq_finrank_span_row B).symm.trans (LinearIndependent.rank_matrix (M := B) hi)
  · have h : Set.range L.row = Set.range (X.row ∘ a) := by
      change Set.range ((X.row ∘ a) ∘ e) = _
      exact e.surjective.range_comp _
    rw [rowSpace, h, hs]
    exact Submodule.subset_span (Set.mem_range_self i)

/-- Exact equality of the two minima, in a form that also works when
no certificate exists. The equivalence holds for each bound on the number
of queries, allowing repeated or dependent queries. -/
theorem certificate_size_iff (n q : ℕ) (B : ℝ) :
    (∃ k ≤ q, ∃ L : Matrix (Fin k) (Pair n) ℝ, Certifies L B) ↔
      ∃ X : Matrix (Cube n) (Pair n) ℝ, X.rank ≤ q ∧
        (∀ z e, cuts n z e ≤ X z e) ∧ ∀ z, ∑ e, X z e ≤ B := by
  constructor
  · rintro ⟨k,hk,L,hL⟩
    obtain ⟨X,hr,hc,hb⟩ := (certifies_iff L B).mp hL
    refine ⟨X,?_,hc,hb⟩
    have h : X.rank ≤ L.rank := by
      rw [rank_eq_finrank_span_row L]
      exact rank_of_rows X (rowSpace L) hr
    exact h.trans ((rank_le_card_height L).trans ((Fintype.card_fin k).le.trans hk))
  · rintro ⟨X,hr,hc,hb⟩
    obtain ⟨k,hk,L,hs⟩ := compress_rows X
    exact ⟨k,hk.le.trans hr,L,(certifies_iff L B).mpr ⟨X,hs,hc,hb⟩⟩

end CutQueryComplexity.Rigidity
