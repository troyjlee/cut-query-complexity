import CutQueryComplexity.Cut48.OneBatch.ShoreEndpoint
import CutQueryComplexity.Cut48.OneBatch.Degree

set_option autoImplicit false

namespace CutQueryComplexity.Cut48.OneBatch
open scoped Classical
noncomputable section
variable {k p q : ℕ}

abbrev Padded (k p : ℕ) := Vertex k ⊕ Fin p

private def inC {k : ℕ} : Vertex k → Prop
  | .inl (g, _) => g = 2
  | .inr _ => False

def restrict (S : Finset (Padded k p)) : Finset (Vertex k) :=
  Finset.univ.filter fun v => Sum.inl v ∈ S

@[simp] theorem mem_restrict (S : Finset (Padded k p)) (v : Vertex k) :
    v ∈ restrict S ↔ Sum.inl v ∈ S := by simp [restrict]

/-- Add public vertices, each joined to all original vertices of C. -/
def padGraph (G : WeightedGraph (Vertex k)) (p : ℕ) : WeightedGraph (Padded k p) where
  w
    | .inl u, .inl v => G.w u v
    | .inr _, .inl v => if inC v then 1 else 0
    | .inl v, .inr _ => if inC v then 1 else 0
    | .inr _, .inr _ => 0
  symm := by intro u v; cases u <;> cases v <;> first | rfl | exact G.symm _ _
  diag := by intro v; cases v <;> first | rfl | exact G.diag _
  nonneg := by
    intro u v
    cases u with
    | inl u =>
      cases v with
      | inl v => exact G.nonneg u v
      | inr _ => exact ite_nonneg (by norm_num) (by norm_num)
    | inr _ =>
      cases v with
      | inl v => exact ite_nonneg (by norm_num) (by norm_num)
      | inr _ => exact le_rfl

/-- The added edges can be evaluated without querying the original graph. -/
def padOffset (S : Finset (Padded k p)) : ℝ := (padGraph (0 : WeightedGraph (Vertex k)) p).cut S

theorem padGraph_cut (G : WeightedGraph (Vertex k)) (S : Finset (Padded k p)) :
    (padGraph G p).cut S = G.cut (restrict S) + padOffset S := by
  simp only [padOffset, WeightedGraph.cut_eq_sum_ite, Fintype.sum_sum_type (α₁ := Vertex k) (α₂ := Fin p), mem_restrict, padGraph,
    WeightedGraph.zero_w, ite_self, Finset.sum_const_zero, zero_add, Finset.sum_add_distrib]
  ring

theorem padOffset_nonneg (S : Finset (Padded k p)) : 0 ≤ padOffset S :=
  (padGraph 0 p).cut_nonneg S

private def liftShore (S : Finset (Vertex k)) : Finset (Padded k p) :=
  Finset.univ.filter (Sum.elim (fun v => v ∈ S) (fun _ => stTarget k ∈ S))

@[simp] private theorem in_lift_old (S : Finset (Vertex k)) (v : Vertex k) :
    Sum.inl v ∈ (liftShore S : Finset (Padded k p)) ↔ v ∈ S := by simp [liftShore]

@[simp] private theorem in_lift_extra (S : Finset (Vertex k)) (v : Fin p) :
    Sum.inr v ∈ (liftShore S : Finset (Padded k p)) ↔ stTarget k ∈ S := by simp [liftShore]

private theorem restrict_lift (S : Finset (Vertex k)) :
    restrict (liftShore S : Finset (Padded k p)) = S := by ext; simp

private theorem padOffset_lift (a : Address k) (U : Finset (Fin 3)) :
    padOffset (liftShore (canonical a U) : Finset (Padded k p)) = 0 := by
  simp only [padOffset, WeightedGraph.cut_eq_sum_ite, Fintype.sum_sum_type (α₁ := Vertex k) (α₂ := Fin p),
    in_lift_old, in_lift_extra, padGraph, WeightedGraph.zero_w, ite_self,
    Finset.sum_const_zero, zero_add, add_zero]
  have h (v : Vertex k) : inC v → (v ∈ canonical a U ↔ stTarget k ∈ canonical a U) := by
    rcases v with ⟨g,u⟩ | v
    · intro h
      change g = 2 at h
      subst g
      simp [primary]
    · intro hh
      exact False.elim hh
  have hleft :
      (∑ v : Vertex k, ∑ _ : Fin p,
        if v ∈ canonical a U ∧ stTarget k ∉ canonical a U then
          (if inC v then (1 : ℝ) else 0) else 0) = 0 := by
    refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun _ _ => ?_
    by_cases hv : inC v
    · simp [h v hv]
    · simp [hv]
  have hright :
      (∑ _ : Fin p, ∑ v : Vertex k,
        if stTarget k ∈ canonical a U ∧ v ∉ canonical a U then
          (if inC v then (1 : ℝ) else 0) else 0) = 0 := by
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun v _ => ?_
    by_cases hv : inC v
    · simp [h v hv]
    · simp [hv]
  exact (congrArg₂ (· + ·) hleft hright).trans (zero_add _)

private def cEmbedding (k p : ℕ) : Fin (CliqueSize k) ↪ Padded k p :=
  ⟨fun w => Sum.inl (C 2 w), by intro i j h; simpa using h⟩

private theorem pad_separation (G : WeightedGraph (Vertex k)) (S : Finset (Padded k p))
    (b : Fin p) (hb : Sum.inr b ∈ S) (hC : ∀ w : Fin (CliqueSize k), Sum.inl (C 2 w) ∉ S) :
    (2 : ℝ) * k < (padGraph G p).cut S := by
  let T := Finset.univ.map (cEmbedding k p)
  have hT : T ⊆ Sᶜ := by
    intro v hv
    obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp hv
    exact Finset.mem_compl.mpr (hC w)
  have h := cut_ge_rect (padGraph G p) (U := {Sum.inr b}) (T := T)
    (by simpa using hb) hT (by
      intro u hu v hv
      obtain rfl := Finset.mem_singleton.mp hu
      obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp hv
      change 1 ≤ if inC (C (k := k) 2 w) then (1 : ℝ) else 0
      simp [inC])
  have hh : (CliqueSize k : ℝ) ≤ (padGraph G p).cut S := by simpa [T] using h
  unfold CliqueSize at hh
  push_cast at hh
  linarith

/-- Nontrivial low cuts restrict to nontrivial cuts of the original graph. -/
theorem restrict_proper_of_low (x : Table k) (a : Address k) (S : Finset (Padded k p))
    (hS : ProperShore S) (hsmall : (padGraph (graph x a) p).cut S ≤ 2 * (k : ℝ)) :
    ProperShore (restrict S) := by
  have he : restrict S ≠ ∅ := by
    intro he
    obtain ⟨(v | b),hv⟩ := hS.1
    · have hh : v ∈ restrict S := (mem_restrict S v).mpr hv
      simp [he] at hh
    · exact not_lt_of_ge hsmall (pad_separation (graph x a) S b hv (fun w hw => by
        have hh : C 2 w ∈ restrict S := (mem_restrict S _).mpr hw
        simp [he] at hh))
  refine ⟨Finset.nonempty_iff_ne_empty.mpr he, fun ha => ?_⟩
  have hnot : ∃ v, v ∉ S := by
    by_contra hn
    push Not at hn
    exact hS.2 (Finset.eq_univ_of_forall hn)
  obtain ⟨(v|b),hv⟩ := hnot
  · exact hv ((mem_restrict S v).mp (ha ▸ Finset.mem_univ _))
  · have hg := pad_separation (graph x a) Sᶜ b (Finset.mem_compl.mpr hv) (fun w hw =>
      (Finset.mem_compl.mp hw) ((mem_restrict S _).mp (ha ▸ Finset.mem_univ _)))
    rw [WeightedGraph.cut_compl] at hg
    exact not_lt_of_ge hsmall hg

theorem padded_optimal (x : Table k) (a : Address k) :
    IsMinCut (padGraph (graph x a) p) (liftShore (optimalShore x a)) := by
  have hopt := optimalShore_global x a
  obtain ⟨hs,ht⟩ := optimalShore_terminals x a
  have hzero : padOffset (liftShore (optimalShore x a) : Finset (Padded k p)) = 0 := by
    unfold optimalShore
    split
    · rw [← canonical_compl]
      exact padOffset_lift a _
    · exact padOffset_lift a _
  refine ⟨⟨⟨Sum.inl (stSource k), (in_lift_old ..).mpr hs⟩,
    fun he => ht ((in_lift_old ..).mp (he ▸ Finset.mem_univ _))⟩, ?_⟩
  intro T hT
  rw [padGraph_cut, restrict_lift, hzero, add_zero]
  by_cases hh : (padGraph (graph x a) p).cut T ≤ 2 * (k : ℝ)
  · have h1 := hopt.2 _ (restrict_proper_of_low x a T hT hh)
    rw [padGraph_cut]
    linarith [padOffset_nonneg T]
  · exact (optimalShore_le_rival x a).trans (le_of_lt (lt_of_not_ge hh))

theorem padded_mincutValue (x : Table k) (a : Address k) :
    mincutValue (padGraph (graph x a) p) = mincutValue (graph x a) := by
  have ho := padded_optimal (p := p) x a
  obtain ⟨S,hS,hv⟩ := exists_isMinCut _ ⟨_, (mem_properShores _).mpr ho.1⟩
  have hwin := le_antisymm (hS.2 _ ho.1) (ho.2 _ hS.1)
  rw [← hv, hwin, padGraph_cut, restrict_lift, hard_mincutValue, optimalShore_value]
  unfold optimalShore
  split
  · rw [← canonical_compl, padOffset_lift, add_zero]
  · rw [padOffset_lift, add_zero]

theorem padGraph_w_unit (x : Table k) (a : Address k) (u v : Padded k p) :
    (padGraph (graph x a) p).w u v = 0 ∨ (padGraph (graph x a) p).w u v = 1 := by
  cases u with
  | inl u =>
    cases v with
    | inl v => exact graph_w_unit x a u v
    | inr _ => change (if inC u then (1 : ℝ) else 0) = 0 ∨ _; split <;> simp [padGraph, *]
  | inr u =>
    cases v with
    | inl v => change (if inC v then (1 : ℝ) else 0) = 0 ∨ _; split <;> simp [padGraph, *]
    | inr _ => exact Or.inl rfl


theorem padGraph_degree_invariant (x y : Table k) (a b : Address k) (v : Padded k p) :
    (padGraph (graph x a) p).degree v = (padGraph (graph y b) p).degree v := by
  cases v with
  | inl v =>
    simp only [WeightedGraph.degree, Fintype.sum_sum_type (α₁ := Vertex k) (α₂ := Fin p),
      padGraph]
    exact congrArg (· + (∑ _ : Fin p, if inC v then (1 : ℝ) else 0))
      (graph_degree_invariant x y a b v)
  | inr v =>
    simp only [WeightedGraph.degree, Fintype.sum_sum_type (α₁ := Vertex k) (α₂ := Fin p),
      padGraph]

@[simp] theorem pad_card : Fintype.card (Padded k p) = 16*k+12+p := by
  change Fintype.card (Vertex k ⊕ Fin p) = _
  rw [Fintype.card_sum, Fintype.card_fin, card_vertex]

theorem pad_all_sizes (n : ℕ) (hn : 28 ≤ n) :
    ∃ k p : ℕ, 0 < k ∧ p < 16 ∧ Fintype.card (Padded k p) = n := by
  refine ⟨(n-12)/16, (n-12)%16, ?_, Nat.mod_lt _ (by decide), ?_⟩
  · omega
  · rw [pad_card]
    omega

theorem padGraph_connected (x : Table k) (a : Address k) : (padGraph (graph x a) p).support.Connected := by
  have hn : 2 ≤ Fintype.card (Padded k p) := by
    change 2 ≤ Fintype.card (Vertex k ⊕ Fin p)
    rw [Fintype.card_sum, Fintype.card_fin, card_vertex]
    omega
  apply (SupportForest.support_connected_iff_pos _ hn).mpr
  rw [padded_mincutValue, hard_mincutValue]
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.succ_le_of_lt (Nat.zero_lt_of_lt a.1.isLt)
  split <;> linarith

/-- One query on the padded graph uses one original query and a known offset. -/
theorem deterministic_padded_global_value_bound
    (query : Fin q → Finset (Padded k p)) (output : (Fin q → ℝ) → ℝ)
    (correct : ∀ x a, output (fun j => (padGraph (graph x a) p).cut (query j)) =
      mincutValue (padGraph (graph x a) p)) :
    2 ^ (k ^ 2) ≤ ((16*k+12)^2+1)^q := by
  apply deterministic_global_value_bound (fun j => restrict (query j))
    (fun r => output (fun j => r j + padOffset (query j)))
  intro x a
  simpa only [padded_mincutValue, padGraph_cut] using correct x a


/-- A minimum padded shore still has to encode the addressed bit on original vertices. -/
theorem padded_global_restrict (x : Table k) (a : Address k) {S : Finset (Padded k p)}
    (h : IsMinCut (padGraph (graph x a) p) S) : IsMinCut (graph x a) (restrict S) := by
  have ho := padded_optimal (p := p) x a
  have hmin := h.2 _ ho.1
  have hlift : (padGraph (graph x a) p).cut (liftShore (optimalShore x a)) =
      (graph x a).cut (optimalShore x a) := by
    rw [padGraph_cut, restrict_lift]
    conv_lhs =>
      congr
      · rfl
      · unfold optimalShore
    split
    · rw [← canonical_compl, padOffset_lift, add_zero]
    · rw [padOffset_lift, add_zero]
  rw [hlift] at hmin
  have hproper := restrict_proper_of_low x a S h.1 (hmin.trans (optimalShore_le_rival x a))
  rw [padGraph_cut] at hmin
  refine ⟨hproper, fun T hT => ?_⟩
  exact (by linarith [padOffset_nonneg S] : (graph x a).cut (restrict S) ≤
    (graph x a).cut (optimalShore x a)).trans ((optimalShore_global x a).2 T hT)

/-- A global minimizer separates the fixed terminals in the padded graph. -/
theorem padded_st_global (x : Table k) (a : Address k) {S : Finset (Padded k p)}
    (h : IsSTMinCut (padGraph (graph x a) p) (Sum.inl (stSource k))
      (Sum.inl (stTarget k)) S) : IsMinCut (padGraph (graph x a) p) S := by
  obtain ⟨hs, ht⟩ := optimalShore_terminals x a
  have hle := h.2.2 _ ((in_lift_old ..).mpr hs) (fun ht' => ht ((in_lift_old ..).mp ht'))
  exact ⟨⟨⟨_, h.1⟩, fun he => h.2.1 (he ▸ Finset.mem_univ _)⟩,
    fun T hT => hle.trans ((padded_optimal x a).2 T hT)⟩

def PaddedSTValue (x : Table k) (a : Address k) (p : ℕ) (v : ℝ) : Prop :=
  ∃ S, IsSTMinCut (padGraph (graph x a) p) (Sum.inl (stSource k))
    (Sum.inl (stTarget k)) S ∧ (padGraph (graph x a) p).cut S = v

theorem padded_st_value_eq_global (x : Table k) (a : Address k) (v : ℝ) :
    PaddedSTValue x a p v ↔ v = mincutValue (padGraph (graph x a) p) := by
  have ho := padded_optimal (p := p) x a
  obtain ⟨T, hT, hval⟩ := exists_isMinCut (padGraph (graph x a) p)
    ⟨_, (mem_properShores _).mpr ho.1⟩
  constructor
  · rintro ⟨S,hS,rfl⟩
    have hg := padded_st_global x a hS
    exact (le_antisymm (hg.2 _ hT.1) (hT.2 _ hg.1)).trans hval
  · intro hv
    obtain ⟨hs, ht⟩ := optimalShore_terminals x a
    refine ⟨liftShore (optimalShore x a), ⟨(in_lift_old ..).mpr hs,
      fun h => ht ((in_lift_old ..).mp h), fun U hUs hUt =>
         ho.2 U ⟨⟨_,hUs⟩,fun he => hUt (he ▸ Finset.mem_univ _)⟩⟩, ?_⟩
    exact (le_antisymm (ho.2 _ hT.1) (hT.2 _ ho.1)).trans (hval.trans hv.symm)

open CommunicationComplexity
variable {m : ℕ}

theorem deterministic_padded_st_value_bound
    (query : Fin q → Finset (Padded k p)) (output : (Fin q → ℝ) → ℝ)
    (correct : ∀ x a, PaddedSTValue x a p
      (output (fun j => (padGraph (graph x a) p).cut (query j)))) :
    2 ^ (k ^ 2) ≤ ((16*k+12)^2+1)^q :=
  deterministic_padded_global_value_bound query output (fun x a =>
    (padded_st_value_eq_global x a _).mp (correct x a))

theorem randomized_padded_global_value_bound
    (μ : FinDist (Fin m)) (query : Fin m → Fin q → Finset (Padded k p))
    (output : Fin m → (Fin q → ℝ) → ℝ)
    (herr : ∀ (x : Table k) a, (∑ r, μ.prob r * (if
      output r (fun j => (padGraph (graph x a) p).cut (query r j)) =
      mincutValue (padGraph (graph x a) p) then 0 else 1)) ≤ 1/3) :
    ((k ^ 2 : ℕ) : ℝ) / 15 ≤ (q : ℝ) * (Nat.clog 2 ((16*k+12)^2+1) : ℝ) := by
  apply randomized_global_value_bound μ (fun r j => restrict (query r j))
    (fun r v => output r fun j => v j + padOffset (query r j))
  simpa only [padGraph_cut, padded_mincutValue] using herr

theorem randomized_padded_st_value_bound
    (μ : FinDist (Fin m)) (query : Fin m → Fin q → Finset (Padded k p))
    (output : Fin m → (Fin q → ℝ) → ℝ)
    (herr : ∀ (x : Table k) a, (∑ r, μ.prob r * (if
      PaddedSTValue x a p (output r (fun j => (padGraph (graph x a) p).cut (query r j)))
        then 0 else 1)) ≤ 1/3) :
    ((k ^ 2 : ℕ) : ℝ) / 15 ≤ (q : ℝ) * (Nat.clog 2 ((16*k+12)^2+1) : ℝ) := by
  apply randomized_padded_global_value_bound μ query output
  simpa only [padded_st_value_eq_global] using herr

theorem deterministic_padded_global_shore_bound
    (query : Fin q → Finset (Padded k p)) (output : (Fin q → ℝ) → Finset (Padded k p))
    (correct : ∀ x a, IsMinCut (padGraph (graph x a) p)
      (output (fun j => (padGraph (graph x a) p).cut (query j)))) :
    2 ^ (k ^ 2) ≤ ((16*k+12)^2+1)^q := by
  apply deterministic_global_shore_bound (fun j => restrict (query j))
    (fun v => restrict (output fun j => v j + padOffset (query j)))
  intro x a
  simpa only [padGraph_cut] using padded_global_restrict x a (correct x a)

theorem deterministic_padded_st_shore_bound
    (query : Fin q → Finset (Padded k p)) (output : (Fin q → ℝ) → Finset (Padded k p))
    (correct : ∀ x a, IsSTMinCut (padGraph (graph x a) p) (Sum.inl (stSource k))
      (Sum.inl (stTarget k)) (output (fun j => (padGraph (graph x a) p).cut (query j)))) :
    2 ^ (k ^ 2) ≤ ((16*k+12)^2+1)^q :=
  deterministic_padded_global_shore_bound query output
    (fun x a => padded_st_global x a (correct x a))

private theorem randomized_padded_shore_transfer
    (good : Table k → Address k → Finset (Padded k p) → Prop)
    (transfer : ∀ x a S, good x a S → IsMinCut (graph x a) (restrict S))
    (μ : FinDist (Fin m)) (query : Fin m → Fin q → Finset (Padded k p))
    (output : Fin m → (Fin q → ℝ) → Finset (Padded k p))
    (herr : ∀ (x : Table k) a, (∑ r, μ.prob r * (if
      good x a (output r (fun j => (padGraph (graph x a) p).cut (query r j)))
      then 0 else 1)) ≤ 1/3) :
    ((k ^ 2 : ℕ) : ℝ) / 15 ≤ (q : ℝ) * (Nat.clog 2 ((16*k+12)^2+1) : ℝ) := by
  apply randomized_global_shore_bound μ (fun r j => restrict (query r j))
    (fun r v => restrict (output r fun j => v j + padOffset (query r j)))
  intro x a
  simp only [← padGraph_cut]
  apply le_trans _ (herr x a)
  apply Finset.sum_le_sum
  intro r _
  apply mul_le_mul_of_nonneg_left _ (μ.nonneg r)
  by_cases h : good x a (output r fun j => (padGraph (graph x a) p).cut (query r j))
  · simp only [ite_eq_left h, ite_eq_left (transfer x a _ h), le_refl]
  · rw [ite_eq_right h]
    split <;> norm_num

theorem randomized_padded_global_shore_bound
    (μ : FinDist (Fin m)) (query : Fin m → Fin q → Finset (Padded k p))
    (output : Fin m → (Fin q → ℝ) → Finset (Padded k p))
    (herr : ∀ (x : Table k) a, (∑ r, μ.prob r * (if
      IsMinCut (padGraph (graph x a) p) (output r (fun j => (padGraph (graph x a) p).cut (query r j)))
      then 0 else 1)) ≤ 1/3) :
    ((k ^ 2 : ℕ) : ℝ) / 15 ≤ (q : ℝ) * (Nat.clog 2 ((16*k+12)^2+1) : ℝ) :=
  randomized_padded_shore_transfer _ (fun x a _ => padded_global_restrict x a) μ query output herr

theorem randomized_padded_st_shore_bound
    (μ : FinDist (Fin m)) (query : Fin m → Fin q → Finset (Padded k p))
    (output : Fin m → (Fin q → ℝ) → Finset (Padded k p))
    (herr : ∀ (x : Table k) a, (∑ r, μ.prob r * (if
      IsSTMinCut (padGraph (graph x a) p) (Sum.inl (stSource k)) (Sum.inl (stTarget k))
        (output r (fun j => (padGraph (graph x a) p).cut (query r j))) then 0 else 1)) ≤ 1/3) :
    ((k ^ 2 : ℕ) : ℝ) / 15 ≤ (q : ℝ) * (Nat.clog 2 ((16*k+12)^2+1) : ℝ) :=
  randomized_padded_shore_transfer _ (fun x a _ h =>
    padded_global_restrict x a (padded_st_global x a h)) μ query output herr


/-- The padded one-batch bounds have order n²/log n uniformly in the size.
Choose the parameters with pad_all_sizes, then apply this lemma to any of
the randomized padded endpoints. -/
theorem padded_randomized_bound_in_n {n : ℕ}
    (hk : 0 < k) (hp : p < 16) (hn : Fintype.card (Padded k p) = n)
    (h : ((k ^ 2 : ℕ) : ℝ) / 15 ≤ (q : ℝ) * (Nat.clog 2 ((16*k+12)^2+1) : ℝ)) :
    (n : ℝ)^2 ≤ 27735 * q * (Nat.clog 2 (n^2+1) : ℝ) := by
  rw [pad_card] at hn
  have hnk : (n : ℝ) ≤ 43 * (k : ℝ) := by
    exact_mod_cast (show n ≤ 43*k by omega)
  have hbase : 16*k+12 ≤ n := by omega
  have hlog : (Nat.clog 2 ((16*k+12)^2+1) : ℝ) ≤ (Nat.clog 2 (n^2+1) : ℝ) := by
    exact_mod_cast Nat.clog_mono_right 2 (Nat.add_le_add_right (Nat.pow_le_pow_left hbase 2) 1)
  push_cast at h
  have hsquare : (n : ℝ)^2 ≤ (43 * (k : ℝ))^2 := by gcongr
  have hmono := h.trans (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg q))
  calc
    (n : ℝ)^2 ≤ (43 * (k : ℝ))^2 := hsquare
    _ = 27735 * ((k : ℝ)^2 / 15) := by ring
    _ ≤ 27735 * ((q : ℝ) * (Nat.clog 2 (n^2+1) : ℝ)) := by gcongr
    _ = _ := by ring

#print axioms deterministic_padded_global_value_bound
end
end CutQueryComplexity.Cut48.OneBatch
