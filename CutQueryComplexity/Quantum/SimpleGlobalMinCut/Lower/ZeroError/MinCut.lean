import CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower.ZeroError.Graph
import CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower.ZeroError.OneHotLaw

set_option autoImplicit false

/-! # Minimum cuts of the regular hard family

For every `N ≥ 272` the hard inputs `hardInput hN h S` are connected simple graphs on `Fin N`.

* `hardGraph_regular`: without switches every degree is `d = dP (N / 8)`, and `d - 2 > N / 2`
  (`half_lt_degree`);
* `hardGraph_degree`: in general the roots of the switched groups have degree `d - 2` and all other
  vertices have degree `d`;
* `hardInput_mincutValue`: the minimum cut is `d` without switches and `d - 2` with any switch;
* `hardInput_isMinCut_singleton`: every minimum cut isolates one vertex;
* `hardGraph_cut`: the native cut answer in `ℤ/q`, for every modulus `q`, as an affine function of
  the encoding of the blocks and of the switch set.
-/

open CutQueryComplexity QuantumQueryComplexity

namespace CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower.ZeroError

noncomputable section
open scoped Classical

/-! ### Graphs transported to `Fin N` -/

section Transport

variable {V : Type} [Fintype V] {N : ℕ}

/-- The `0/1` indicator of a shore on the internal vertices. -/
def shoreInd (e : V ≃ Fin N) (S : Finset (Fin N)) (v : V) : ℤ := if e v ∈ S then 1 else 0

omit [Fintype V] in
theorem shoreInd_zero_or_one (e : V ≃ Fin N) (S : Finset (Fin N)) (v : V) :
    shoreInd e S v = 0 ∨ shoreInd e S v = 1 := by
  unfold shoreInd
  split_ifs <;> simp

/-- The capacity cut of a graph transported to `Fin N`, as a quadratic form. -/
theorem graph_cut_eq (e : V ≃ Fin N) (a : V → V → Bool) (G : _root_.SimpleGraph (Fin N))
    (hG : ∀ u v, G.Adj (e u) (e v) ↔ a u v = true) (S : Finset (Fin N)) :
    (((CutQueryComplexity.SimpleGraph.toCapacity G).cut S : ℕ) : ℤ) =
      cutQ (shoreInd e S) a := by
  have h₁ : (((CutQueryComplexity.SimpleGraph.toCapacity G).cut S : ℕ) : ℤ) =
      ∑ u : Fin N, ∑ v : Fin N, (if u ∈ S then (1 : ℤ) else 0) * (1 - if v ∈ S then 1 else 0) *
        (if G.Adj u v then 1 else 0) := by
    unfold CapacityGraph.cut
    push_cast
    have hin : ∀ u, ∑ v ∈ Sᶜ, (((CutQueryComplexity.SimpleGraph.toCapacity G).w u v : ℕ) : ℤ) =
        ∑ v : Fin N, (1 - if v ∈ S then (1 : ℤ) else 0) * (if G.Adj u v then 1 else 0) := by
      intro u
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => v ∈ S)]
      have e₁ : ∑ v ∈ Finset.univ.filter (fun v => v ∈ S),
          (1 - if v ∈ S then (1 : ℤ) else 0) * (if G.Adj u v then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun v hv => by
          have := (Finset.mem_filter.mp hv).2
          simp [this]
      have e₂ : Finset.univ.filter (fun v => v ∉ S) = Sᶜ := by
        ext v
        simp
      rw [e₁, zero_add, e₂]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv' : v ∉ S := Finset.mem_compl.mp hv
      rw [capacity_w_val]
      simp [hv']
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => u ∈ S)]
    have e₁ : ∑ u ∈ Finset.univ.filter (fun u => u ∉ S), ∑ v : Fin N,
        (if u ∈ S then (1 : ℤ) else 0) * (1 - if v ∈ S then 1 else 0) *
          (if G.Adj u v then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun u hu => by
        have := (Finset.mem_filter.mp hu).2
        simp [this]
    have e₂ : Finset.univ.filter (fun u => u ∈ S) = S := by
      ext u
      simp
    rw [e₁, add_zero, e₂]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [hin]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [hu]
  rw [h₁, cutQ, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hadj : (if G.Adj (e u) (e v) then (1 : ℤ) else 0) = b2z (a u v) := by
    unfold b2z
    by_cases h : a u v = true
    · rw [ite_eq_left h, ite_eq_left ((hG u v).mpr h)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h ((hG u v).mp h')]
  rw [hadj]
  rfl

/-- The cut of one vertex is its degree. -/
theorem graph_cut_singleton (e : V ≃ Fin N) (a : V → V → Bool) (hself : ∀ v, a v v = false)
    (G : _root_.SimpleGraph (Fin N)) (hG : ∀ u v, G.Adj (e u) (e v) ↔ a u v = true) (v : V) :
    (((CutQueryComplexity.SimpleGraph.toCapacity G).cut {e v} : ℕ) : ℤ) = ∑ w, b2z (a v w) := by
  rw [graph_cut_eq e a G hG, cutQ, Finset.sum_eq_single v]
  · refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : w = v
    · subst hw
      simp [hself]
    · simp [shoreInd, e.injective.eq_iff, hw]
  · intro u _ hu
    refine Finset.sum_eq_zero fun w _ => ?_
    simp [shoreInd, e.injective.eq_iff, hu]
  · simp

/-- A graph all of whose proper cuts are positive is connected. -/
theorem connected_of_cut_pos (hN : 0 < N) (G : _root_.SimpleGraph (Fin N))
    (h : ∀ S : Finset (Fin N), ProperShore S →
      0 < (CutQueryComplexity.SimpleGraph.toCapacity G).cut S) : G.Connected := by
  have hne : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  refine { preconnected := fun u v => ?_ }
  by_contra huv
  set S : Finset (Fin N) := Finset.univ.filter fun w => G.Reachable u w with hS
  have hprop : ProperShore S := by
    refine ⟨⟨u, by simp [hS]⟩, fun hall => huv ?_⟩
    have : v ∈ S := by rw [hall]; exact Finset.mem_univ v
    simpa [hS] using this
  have hzero : (CutQueryComplexity.SimpleGraph.toCapacity G).cut S = 0 := by
    unfold CapacityGraph.cut
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
    rw [capacity_w_val]
    refine ite_eq_right fun hab => ?_
    have ha' : G.Reachable u a := by simpa [hS] using ha
    have hb' : b ∉ S := Finset.mem_compl.mp hb
    exact hb' (by simpa [hS] using ha'.trans hab.reachable)
  have := h S hprop
  omega

/-- **Dense cuts.** If all degrees are at least `δ > N / 2`, a shore with at least two vertices on
each side has cut greater than `δ`: `j (δ - j + 1) > δ` for `2 ≤ j ≤ N / 2`. -/
theorem cut_gt_of_degree (G : _root_.SimpleGraph (Fin N)) (δ : ℕ)
    (hdeg : ∀ v, δ ≤ (CutQueryComplexity.SimpleGraph.toCapacity G).cut {v}) (hN : N < 2 * δ)
    {S : Finset (Fin N)} (h₁ : 2 ≤ S.card) (h₂ : 2 ≤ Sᶜ.card) :
    δ < (CutQueryComplexity.SimpleGraph.toCapacity G).cut S := by
  set C := CutQueryComplexity.SimpleGraph.toCapacity G with hC
  have hsmall : ∀ T : Finset (Fin N), 2 ≤ T.card → 2 * T.card ≤ N → δ < C.cut T := by
    intro T ht1 ht2
    have hwle : ∀ u v, ((C.w u v : Fin 2) : ℕ) ≤ 1 := fun u v => by
      rw [capacity_w_val]
      split_ifs <;> omega
    have hwself : ∀ u, ((C.w u u : Fin 2) : ℕ) = 0 := fun u => by
      rw [capacity_w_val]
      simp
    have hu : ∀ u ∈ T, δ + 1 ≤ (∑ v ∈ Tᶜ, ((C.w u v : Fin 2) : ℕ)) + T.card := by
      intro u hu
      have htot : (∑ v ∈ T, ((C.w u v : Fin 2) : ℕ)) + ∑ v ∈ Tᶜ, ((C.w u v : Fin 2) : ℕ) =
          ∑ v, ((C.w u v : Fin 2) : ℕ) := Finset.sum_add_sum_compl T _
      have hsing : C.cut {u} = ∑ v, ((C.w u v : Fin 2) : ℕ) := by
        have h₁ := Finset.sum_add_sum_compl ({u} : Finset (Fin N))
          (fun v => ((C.w u v : Fin 2) : ℕ))
        simp only [Finset.sum_singleton, hwself, zero_add] at h₁
        simpa [CapacityGraph.cut] using h₁
      have hinside : ∑ v ∈ T, ((C.w u v : Fin 2) : ℕ) + 1 ≤ T.card := by
        have e : ∑ v ∈ T, ((C.w u v : Fin 2) : ℕ) = ∑ v ∈ T.erase u, ((C.w u v : Fin 2) : ℕ) := by
          rw [← Finset.add_sum_erase T _ hu, hwself, zero_add]
        rw [e]
        have hle : ∑ v ∈ T.erase u, ((C.w u v : Fin 2) : ℕ) ≤ ∑ _v ∈ T.erase u, 1 :=
          Finset.sum_le_sum fun v _ => hwle u v
        have hcard : (T.erase u).card + 1 = T.card := Finset.card_erase_add_one hu
        simp only [Finset.sum_const, smul_eq_mul, mul_one] at hle
        omega
      have := hdeg u
      omega
    have hsum : T.card * (δ + 1) ≤ C.cut T + T.card * T.card := by
      unfold CapacityGraph.cut
      calc T.card * (δ + 1) = ∑ _u ∈ T, (δ + 1) := by simp
        _ ≤ ∑ u ∈ T, ((∑ v ∈ Tᶜ, ((C.w u v : Fin 2) : ℕ)) + T.card) := Finset.sum_le_sum hu
        _ = (∑ u ∈ T, ∑ v ∈ Tᶜ, ((C.w u v : Fin 2) : ℕ)) + T.card * T.card := by
            rw [Finset.sum_add_distrib]
            simp
    have htδ : T.card + 1 ≤ δ := by omega
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le ht1
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le htδ
    rw [ht] at hsum hc
    subst hc
    nlinarith [Nat.zero_le (t * c)]
  by_cases hhalf : 2 * S.card ≤ N
  · exact hsmall S h₁ hhalf
  · have hcard : S.card + Sᶜ.card = N := by
      rw [Finset.card_add_card_compl, Fintype.card_fin]
    have := hsmall Sᶜ h₂ (by omega)
    rwa [WeightedGlobalMinCut.Lower.cut_compl] at this

end Transport

/-! ### The hard inputs on `Fin N` -/

section Hard

theorem size_ZV (N : ℕ) : 2 * (N / 8) * 4 + N % 8 = N := by omega

/-- The explicit numbering of the vertices by `Fin N`: the vertex `p` of group `i` is `4 i + p`, and
the extra vertices come last. -/
def zEquiv (N : ℕ) : ZV (N / 8) (N % 8) ≃ Fin N :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr (size_ZV N)))

/-- The numbering is the one described. -/
theorem zEquiv_inl_val (N : ℕ) (i : Fin (2 * (N / 8))) (p : Fin 4) :
    (zEquiv N (.inl (i, p))).val = 4 * i.val + p.val := by
  simp [zEquiv, finProdFinEquiv, add_comm]

theorem zEquiv_inr_val (N : ℕ) (x : Fin (N % 8)) :
    (zEquiv N (.inr x)).val = 2 * (N / 8) * 4 + x.val := by
  simp [zEquiv]

variable {N : ℕ}

/-- **The hard simple graph** on `Fin N`. -/
def hardGraph (N : ℕ) (h : Noise (N / 8)) (S : Finset (Fin (2 * (N / 8)))) :
    _root_.SimpleGraph (Fin N) := _root_.SimpleGraph.comap (zEquiv N).symm (zgraph h S)

theorem hardGraph_adj (h : Noise (N / 8)) (S : Finset (Fin (2 * (N / 8))))
    (u v : ZV (N / 8) (N % 8)) :
    (hardGraph N h S).Adj (zEquiv N u) (zEquiv N v) ↔ zadj h S u v = true := by
  simp only [hardGraph, _root_.SimpleGraph.comap_adj, Equiv.symm_apply_apply]
  rfl

/-- The degree of the regular graphs of the family. -/
def degN (N : ℕ) : ℕ := dP (N / 8)

/-- `d - 2 > N / 2`. -/
theorem half_lt_degree (N : ℕ) : N < 2 * (degN N - 2) := by
  have := le_dP (N / 8)
  unfold degN
  omega

/-- **The degrees**: `d`, except `d - 2` at the roots of the switched groups. -/
theorem hardGraph_degree (hN : 272 ≤ N) (h : Noise (N / 8)) (S : Finset (Fin (2 * (N / 8))))
    (u : ZV (N / 8) (N % 8)) :
    (CutQueryComplexity.SimpleGraph.toCapacity (hardGraph N h S)).cut {zEquiv N u} =
      degN N - (match u with
        | .inl (i, p) => if i ∈ S ∧ p = 0 then 2 else 0
        | .inr _ => 0) := by
  have hk : 34 ≤ N / 8 := by omega
  have hr : N % 8 ≤ 7 := by omega
  have hd := le_dP (N / 8)
  have e := graph_cut_singleton (zEquiv N) (zadj h S) (zadj_self h S) (hardGraph N h S)
    (hardGraph_adj h S) u
  rcases u with ⟨i, p⟩ | x
  · rw [zgraph_degree_old hk hr] at e
    simp only [degN]
    split_ifs at e ⊢ <;> omega
  · rw [zgraph_degree_extra hk] at e
    simp only [degN]
    omega

/-- **Without switches the graph is `d`-regular**, for every choice of the blocks. -/
theorem hardGraph_regular (hN : 272 ≤ N) (h : Noise (N / 8)) (v : Fin N) :
    (CutQueryComplexity.SimpleGraph.toCapacity (hardGraph N h ∅)).cut {v} = degN N := by
  obtain ⟨u, rfl⟩ := (zEquiv N).surjective v
  rw [hardGraph_degree hN]
  rcases u with ⟨i, p⟩ | x <;> simp

/-- The minimum-cut value of the hard graphs. -/
def hardVal (N : ℕ) (S : Finset (Fin (2 * (N / 8)))) : ℕ :=
  if S = ∅ then degN N else degN N - 2

theorem hardVal_le_degree (hN : 272 ≤ N) (h : Noise (N / 8)) (S : Finset (Fin (2 * (N / 8))))
    (v : Fin N) :
    hardVal N S ≤ (CutQueryComplexity.SimpleGraph.toCapacity (hardGraph N h S)).cut {v} := by
  obtain ⟨u, rfl⟩ := (zEquiv N).surjective v
  rw [hardGraph_degree hN]
  unfold hardVal
  by_cases hS : S = ∅
  · subst hS
    rcases u with ⟨i, p⟩ | x <;> simp
  · rw [ite_eq_right hS]
    rcases u with ⟨i, p⟩ | x
    · simp only
      split_ifs <;> omega
    · simp

theorem lt_two_hardVal (S : Finset (Fin (2 * (N / 8)))) : N < 2 * hardVal N S := by
  have := half_lt_degree N
  unfold hardVal
  split_ifs <;> omega

/-- Every proper cut is at least the minimum degree. -/
theorem hardGraph_cut_ge (hN : 272 ≤ N) (h : Noise (N / 8)) (S : Finset (Fin (2 * (N / 8))))
    {T : Finset (Fin N)} (hT : ProperShore T) :
    hardVal N S ≤ (CutQueryComplexity.SimpleGraph.toCapacity (hardGraph N h S)).cut T :=
  cut_ge_of_degree _ _ (hardVal_le_degree hN h S) (lt_two_hardVal S).le hT

theorem hardVal_pos (S : Finset (Fin (2 * (N / 8)))) : 0 < hardVal N S := by
  have := le_dP (N / 8)
  unfold hardVal degN
  split_ifs <;> omega

/-- Some vertex has the minimum degree. -/
theorem hardGraph_attained (hN : 272 ≤ N) (h : Noise (N / 8)) (S : Finset (Fin (2 * (N / 8)))) :
    ∃ v, (CutQueryComplexity.SimpleGraph.toCapacity (hardGraph N h S)).cut {v} = hardVal N S := by
  by_cases hS : S = ∅
  · subst hS
    refine ⟨⟨0, by omega⟩, ?_⟩
    rw [hardGraph_regular hN, hardVal, ite_eq_left rfl]
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    refine ⟨zEquiv N (.inl (i, 0)), ?_⟩
    rw [hardGraph_degree hN, hardVal, ite_eq_right hS]
    simp [hi]

/-- **The hard inputs**: connected simple graphs on `Fin N`. -/
def hardInput (hN : 272 ≤ N) (h : Noise (N / 8)) (S : Finset (Fin (2 * (N / 8)))) :
    ConnectedInput N :=
  ⟨hardGraph N h S, connected_of_cut_pos (by omega) _ fun _ hT =>
    (hardVal_pos S).trans_le (hardGraph_cut_ge hN h S hT)⟩

/-- **The minimum-cut value**: `d` without switches, `d - 2` with any nonempty switch set. -/
theorem hardInput_mincutValue (hN : 272 ≤ N) (h : Noise (N / 8))
    (S : Finset (Fin (2 * (N / 8)))) :
    mincutValue (CutQueryComplexity.SimpleGraph.toWeighted (hardInput hN h S).val) =
      (hardVal N S : ℝ) := by
  set G := CutQueryComplexity.SimpleGraph.toWeighted (hardGraph N h S) with hG
  change mincutValue G = _
  obtain ⟨v, hv⟩ := hardGraph_attained hN h S
  have hcard : 2 ≤ Fintype.card (Fin N) := by
    rw [Fintype.card_fin]
    omega
  have hvp : ProperShore ({v} : Finset (Fin N)) := properShore_singleton v hcard
  obtain ⟨T, hT, hval⟩ := exists_isMinCut G ⟨{v}, (mem_properShores _).mpr hvp⟩
  have hcutR : ∀ T, G.cut T =
      ((CutQueryComplexity.SimpleGraph.toCapacity (hardGraph N h S)).cut T : ℝ) := fun T =>
    CapacityGraph.toWeighted_cut _ T
  rw [← hval, hcutR]
  refine le_antisymm ?_ (by exact_mod_cast hardGraph_cut_ge hN h S hT.1)
  have := hT.2 {v} hvp
  rw [hcutR, hcutR, hv] at this
  exact this

/-- **Every minimum shore has the exact value.** -/
theorem hardInput_isMinCut_value (hN : 272 ≤ N) (h : Noise (N / 8))
    (S : Finset (Fin (2 * (N / 8)))) {T : Finset (Fin N)}
    (hT : IsMinCut (CutQueryComplexity.SimpleGraph.toWeighted (hardInput hN h S).val) T) :
    (CutQueryComplexity.SimpleGraph.toCapacity (hardGraph N h S)).cut T = hardVal N S := by
  obtain ⟨v, hv⟩ := hardGraph_attained hN h S
  have hcard : 2 ≤ Fintype.card (Fin N) := by
    rw [Fintype.card_fin]
    omega
  have hvp : ProperShore ({v} : Finset (Fin N)) := properShore_singleton v hcard
  have hle := hT.2 {v} hvp
  have hcutR : ∀ T, (CutQueryComplexity.SimpleGraph.toWeighted (hardInput hN h S).val).cut T =
      ((CutQueryComplexity.SimpleGraph.toCapacity (hardGraph N h S)).cut T : ℝ) := fun T =>
    CapacityGraph.toWeighted_cut _ T
  rw [hcutR, hcutR, hv] at hle
  exact le_antisymm (by exact_mod_cast hle) (hardGraph_cut_ge hN h S hT.1)

/-- **Every minimum cut isolates one vertex.** -/
theorem hardInput_isMinCut_singleton (hN : 272 ≤ N) (h : Noise (N / 8))
    (S : Finset (Fin (2 * (N / 8)))) {T : Finset (Fin N)}
    (hT : IsMinCut (CutQueryComplexity.SimpleGraph.toWeighted (hardInput hN h S).val) T) :
    ∃ v, T = {v} ∨ T = {v}ᶜ := by
  have hval := hardInput_isMinCut_value hN h S hT
  have hp : ProperShore T := hT.1
  by_contra hno
  push Not at hno
  have h₁ : 2 ≤ T.card := by
    by_contra hlt
    have hpos : 0 < T.card := Finset.card_pos.mpr hp.1
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (by omega : T.card = 1)
    exact (hno v).1 hv
  have h₂ : 2 ≤ Tᶜ.card := by
    by_contra hlt
    have hpos : 0 < Tᶜ.card := by
      refine Finset.card_pos.mpr ?_
      by_contra he
      exact hp.2 (Finset.compl_eq_empty_iff _ |>.mp (Finset.not_nonempty_iff_eq_empty.mp he))
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (by omega : Tᶜ.card = 1)
    exact (hno v).2 (by rw [← hv, compl_compl])
  have := cut_gt_of_degree (hardGraph N h S) (hardVal N S) (hardVal_le_degree hN h S)
    (lt_two_hardVal S) h₁ h₂
  omega

/-! ### The cut as an affine function of the encoded input -/

variable {q : ℕ}

/-- The indicator of a shore on groups and extra vertices. -/
def zInd (A : Finset (Fin N)) : ZV (N / 8) (N % 8) → ℤ := shoreInd (zEquiv N) A

/-- **The native cut answer is affine** in the encoding of the blocks and in the switch set: in
`ℤ/q`, for every modulus `q` and every shore `A`,

`cut(A) = zbase + ∑_{e, B} pairCoef_e(B) · enc(h)_{e,B} + ∑_i (-2 u_i v_i) · [i ∈ S]`. -/
theorem hardGraph_cut (h : Noise (N / 8)) (S : Finset (Fin (2 * (N / 8))))
    (A : Finset (Fin N)) :
    (((CutQueryComplexity.SimpleGraph.toCapacity (hardGraph N h S)).cut A : ℕ) : ZMod q) =
      ((zbase (zInd A) : ℤ) : ZMod q) +
        ∑ x : UPairs (N / 8) × Block,
          ((pairCoef (zInd A) x.1.1.1 x.1.1.2 x.2 : ℤ) : ZMod q) * encF B₀ h x +
        ∑ i, ((-2 * uC (zInd A) i * vC (zInd A) i : ℤ) : ZMod q) * (if i ∈ S then 1 else 0) := by
  have hcut := graph_cut_eq (zEquiv N) (zadj h S) (hardGraph N h S) (hardGraph_adj h S) A
  have hX := shoreInd_zero_or_one (zEquiv N) A
  rw [zcut_eq _ hX] at hcut
  have hcast : (((CutQueryComplexity.SimpleGraph.toCapacity (hardGraph N h S)).cut A : ℕ) :
      ZMod q) = (((((CutQueryComplexity.SimpleGraph.toCapacity (hardGraph N h S)).cut A : ℕ) : ℤ)) :
        ZMod q) := by
    push_cast
    rfl
  rw [hcast, hcut]
  push_cast
  congr 1
  · congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_eq_single (h e)]
    · by_cases hB : h e = B₀
      · simp only [encF, encO, hB, ne_eq, not_true_eq_false, and_false, ite_false, mul_zero,
          pairCoef_zero]
        simp
      · simp [encF, encO, hB, zInd]
    · intro B _ hB
      have : ¬ (h e = B ∧ h e ≠ B₀) := fun h' => hB h'.1.symm
      simp [encF, encO, this]
    · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S <;> simp [hi, zInd]

end Hard

end

end CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower.ZeroError
