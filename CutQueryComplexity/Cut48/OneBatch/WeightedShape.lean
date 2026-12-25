import CutQueryComplexity.Cut48.OneBatch.WeightedData
import CutQueryComplexity.SupportForest.Support

/-! # Whole-graph public part and heavy constraint for the weighted INDEX family -/

namespace CutQueryComplexity.Cut48.OneBatch.Weighted
open scoped Classical
noncomputable section

def base {k : ℕ} (Q : ℕ) : ℝ := 4 * (k : ℝ) * Q - 2 * Q + 4 * k * (CliqueSize k : ℝ) + 1

def bridge {k : ℕ} (Q u : ℕ) : ℝ := (base (k:=k) Q - 2 * u + 1) / 2

def heavy (k Q : ℕ) : ℝ := 20 * ((k : ℝ) + 1) * ((CliqueSize k : ℝ) + Q)

theorem bridge_pos {k Q : ℕ} (a : Address k) (u : Fin Q) :
    0 < bridge (k:=k) Q u.val := by
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by have := a.1.isLt; omega)
  have hu : (u.val : ℝ) < Q := by exact_mod_cast u.isLt
  have hm : 0 ≤ (CliqueSize k : ℝ) := Nat.cast_nonneg _
  have hkm := mul_nonneg (sub_nonneg.mpr hk) hm
  have hq : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hkq := mul_nonneg (sub_nonneg.mpr hk) hq
  unfold bridge base
  nlinarith

theorem bridge_upper {k Q : ℕ} (u : Fin Q) :
    3 * bridge (k:=k) Q u.val < heavy k Q := by
  have hu : (0 : ℝ) ≤ u.val := Nat.cast_nonneg _
  have hq : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hm : (4 : ℝ) ≤ CliqueSize k := by exact_mod_cast (show 4 ≤ CliqueSize k by unfold CliqueSize; omega)
  have hkm := mul_nonneg hk (sub_nonneg.mpr hm)
  have hkq := mul_nonneg hk hq
  unfold bridge base heavy
  nlinarith

private def publicArc {k Q : ℕ} (a : Address k) (u : Fin Q) : Vertex k → Vertex k → ℝ
  | .inl (g,i), .inl (h,j) =>
    if g = h ∧ i < j then
      heavy k Q - (if g ≠ 0 ∧ i = 0 ∧ j = 1 then bridge (k:=k) Q u.val else 0)
    else if g = 0 ∧ h = 1 ∧ i = 0 ∧ j = 0 then 1
    else if g = 1 ∧ h = 2 ∧ i = j ∧ (i = 0 ∨ i = 1) then bridge (k:=k) Q u.val
    else 0
  | .inr (.inl (i,b)), .inl (g,_) =>
    (if g = 0 ∨ g = 1 then 1 else 0) + (if primary a (L i b) = g then heavy k Q else 0)
  | .inr (.inr (j,c)), .inl (g,_) =>
    (if g = 0 ∨ g = 1 then 1 else 0) + (if primary a (R j c) = g then heavy k Q else 0)
  | _, _ => 0

def publicGraph {k Q : ℕ} (a : Address k) (u : Fin Q) : WeightedGraph (Vertex k) :=
  ofOriented (publicArc a u)
    (by
      have hb := bridge_pos a u
      have hH := bridge_upper (k:=k) u
      rcases (show 0 ≤ heavy k Q by linarith : 0 ≤ heavy k Q) with hHn
      intro v w
      rcases v with ⟨_,_⟩ | (⟨_,_⟩ | ⟨_,_⟩) <;>
      rcases w with ⟨_,_⟩ | (⟨_,_⟩ | ⟨_,_⟩) <;>
      simp only [publicArc] <;> (try split_ifs) <;> linarith)
    (by
      intro v
      rcases v with ⟨g,i⟩ | (⟨_,_⟩ | ⟨_,_⟩)
      · fin_cases g <;> simp [publicArc]
      · rfl
      · rfl)

def instanceGraph {k Q : ℕ} (x : Words k Q) (a : Address k) (u : Fin Q) :
    WeightedGraph (Vertex k) := (data x).add (publicGraph a u)

@[simp] theorem instanceGraph_cut {k Q : ℕ} (x : Words k Q) (a : Address k)
    (u : Fin Q) (S : Finset (Vertex k)) :
    (instanceGraph x a u).cut S = (data x).cut S + (publicGraph a u).cut S := by
  simp [instanceGraph]

theorem cut_ge_edge {V : Type*} [Fintype V] [DecidableEq V] (G : WeightedGraph V)
    {S : Finset V} {v w : V} (hv : v ∈ S) (hw : w ∉ S) : G.w v w ≤ G.cut S := by
  have hi := Finset.single_le_sum (f := fun u => G.w v u)
    (fun u _ => G.nonneg v u) (Finset.mem_compl.mpr hw)
  exact hi.trans (Finset.single_le_sum (f := fun v => ∑ w ∈ Sᶜ, G.w v w)
    (fun v _ => Finset.sum_nonneg fun w _ => G.nonneg v w) hv)

theorem heavy_clique {k Q : ℕ} (x : Words k Q) (a : Address k) (u : Fin Q) (g : Fin 3)
    {i j : Fin (CliqueSize k)} (hne : i ≠ j) :
    heavy k Q - bridge (k:=k) Q u.val ≤ (instanceGraph x a u).w (C g i) (C g j) := by
  have hb := bridge_pos a u
  rcases lt_or_gt_of_ne hne with h | h
  · simp [instanceGraph, data, publicGraph, ofOriented, arc, publicArc, C, h,
      asymm h]
    split_ifs <;> linarith
  · rw [(instanceGraph x a u).symm]
    simp [instanceGraph, data, publicGraph, ofOriented, arc, publicArc, C, h,
      asymm h]
    split_ifs <;> linarith

theorem heavy_spoke {k Q : ℕ} (x : Words k Q) (a : Address k) (u : Fin Q)
    (v : Vertex k) (hv : IsData v) :
    heavy k Q ≤ (instanceGraph x a u).w v (C (primary a v) 0) := by
  rcases v with ⟨_,_⟩ | (⟨_,_⟩ | ⟨_,_⟩) <;>
  simp [IsData, instanceGraph, data, publicGraph, ofOriented, arc, publicArc] at * <;>
  split_ifs <;> linarith

/-- Every cut no more expensive than the threshold rival respects all three
cliques and all designated attachments, including the compensated edges. -/
theorem canonical_of_small {k Q : ℕ} (x : Words k Q) (a : Address k) (u : Fin Q)
    (S : Finset (Vertex k)) (hS : (instanceGraph x a u).cut S ≤ 2 * bridge (k:=k) Q u.val) :
    ∃ U : Finset (Fin 3), S = canonical a U := by
  let G := instanceGraph x a u
  have hb := bridge_pos a u
  have hH := bridge_upper (k:=k) u
  have hClique : ∀ g w, C g w ∈ S ↔ C g 0 ∈ S := by
    intro g w
    constructor <;> intro hi <;> by_contra ho
    · have he := cut_ge_edge G hi ho
      have hw := heavy_clique x a u g (show w ≠ 0 by intro h; exact ho (h ▸ hi))
      linarith
    · have he := cut_ge_edge G hi ho
      have hw := heavy_clique x a u g (show 0 ≠ w by intro h; exact ho (h ▸ hi))
      linarith
  have hData : ∀ v, IsData v → (v ∈ S ↔ C (primary a v) 0 ∈ S) := by
    intro v hdata
    have hw := heavy_spoke x a u v hdata
    constructor <;> intro hi <;> by_contra ho
    · have he := cut_ge_edge G hi ho
      linarith
    · have he := cut_ge_edge G hi ho
      rw [G.symm] at he
      linarith
  refine ⟨Finset.univ.filter (fun g : Fin 3 => C g 0 ∈ S), ?_⟩
  ext v
  simp only [mem_canonical, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases v with ⟨g,w⟩ | (⟨i,b⟩ | ⟨j,b⟩)
  · exact hClique g w
  · exact hData (L i b) trivial
  · exact hData (R j b) trivial


private abbrev separated (U : Finset (Fin 3)) (p q : Fin 3) : Prop :=
  (p ∈ U ∧ q ∉ U) ∨ (q ∈ U ∧ p ∉ U)

private theorem separated_symm (U : Finset (Fin 3)) (p q : Fin 3) :
    separated U p q ↔ separated U q p := by simp only [separated, or_comm]

private theorem data_location {k : ℕ} (a : Address k) (v : Vertex k) (h : IsData v) :
    primary a v = 0 ∨ primary a v = 1 := by
  rcases v with ⟨g,i⟩ | (⟨i,b⟩ | ⟨j,b⟩)
  · cases h
  · cases b <;> by_cases hi : i = a.1 <;> simp [primary,hi]
  · cases b <;> by_cases hj : j = a.2 <;> simp [primary,hj]

private theorem canonical_spoke_row (U : Finset (Fin 3)) (p : Fin 3)
    (hp : p = 0 ∨ p = 1) (H : ℝ) :
    (∑ g : Fin 3, if separated U p g then
      (if g = 0 ∨ g = 1 then (1 : ℝ) else 0) + (if p = g then H else 0)
      else 0) = if separated U 0 1 then 1 else 0 := by
  rcases hp with rfl | rfl <;> simp [Fin.sum_univ_three, separated, or_comm]

private theorem canonical_clique_pair {k Q : ℕ} (a : Address k) (u : Fin Q)
    (U : Finset (Fin 3)) (g h : Fin 3) (i j : Fin (CliqueSize k)) :
    (if separated U g h then publicArc a u (C g i) (C h j) else 0) =
    (if separated U 0 1 ∧ g = 0 ∧ h = 1 ∧ i = 0 ∧ j = 0 then 1 else 0) +
    (if separated U 1 2 ∧ g = 1 ∧ h = 2 ∧ i = j ∧ (i = 0 ∨ i = 1)
      then bridge (k:=k) Q u.val else 0) := by
  fin_cases g <;> fin_cases h <;>
    simp [publicArc, separated] <;> split_ifs <;> simp_all <;> grind

private theorem sum_special_bridge {k : ℕ} (r : ℝ) :
    (∑ i : Fin (CliqueSize k), if i = 0 ∨ i = 1 then r else 0) = 2 * r := by
  have hne : (0 : Fin (CliqueSize k)) ≠ 1 := by
    intro h
    have he := congrArg Fin.val h
    rw [Fin.val_zero, Fin.val_one] at he
    have hs : 1 < CliqueSize k := by unfold CliqueSize; omega
    omega
  calc
    _ = ∑ i : Fin (CliqueSize k), if i ∈ ({0,1} : Finset _) then r else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      simp [Finset.mem_insert]
    _ = _ := by
      rw [← Finset.sum_filter]
      have h : (Finset.univ.filter (· ∈ ({0,1} : Finset (Fin (CliqueSize k))))) = {0,1} := by
        ext i; simp
      rw [h, Finset.sum_pair hne]
      ring

theorem public_cut_canonical {k Q : ℕ} (a : Address k) (u : Fin Q) (U : Finset (Fin 3)) :
    (publicGraph a u).cut (canonical a U) =
      (if separated U 0 1 then 4 * (k : ℝ) * CliqueSize k + 1 else 0) +
      (if separated U 1 2 then 2 * bridge (k:=k) Q u.val else 0) := by
  rw [publicGraph, ofOriented_cut]
  simp only [mem_canonical]
  change (∑ v : Vertex k, ∑ w : Vertex k,
    if separated U (primary a v) (primary a w) then publicArc a u v w else 0) = _
  have hrow (v : Vertex k) (hv : IsData v) :
      (∑ g : Fin 3, ∑ i : Fin (CliqueSize k),
        if separated U (primary a v) (primary a (C g i)) then publicArc a u v (C g i) else 0) =
      if separated U 0 1 then (CliqueSize k : ℝ) else 0 := by
    rw [Finset.sum_comm]
    have hinner (i : Fin (CliqueSize k)) : (∑ g : Fin 3,
        if separated U (primary a v) (primary a (C g i)) then publicArc a u v (C g i) else 0) =
        (if separated U 0 1 then (1 : ℝ) else 0) := by
      have he := canonical_spoke_row U (primary a v) (data_location a v hv) (heavy k Q)
      rcases v with ⟨_,_⟩ | (⟨_,_⟩ | ⟨_,_⟩)
      · cases hv
      · exact he
      · exact he
    simp_rw [hinner]
    by_cases h : separated U 0 1 <;> simp [h]
  have hl (i : Fin k) (b : Bool) := hrow (L i b) trivial
  have hr (i : Fin k) (b : Bool) := hrow (R i b) trivial
  have hc (g h : Fin 3) (i j : Fin (CliqueSize k)) :
    (if separated U (primary a (C g i)) (primary a (C h j))
      then publicArc a u (C g i) (C h j) else 0) =
    (if separated U 0 1 ∧ g = 0 ∧ h = 1 ∧ i = 0 ∧ j = 0 then 1 else 0) +
    (if separated U 1 2 ∧ g = 1 ∧ h = 2 ∧ i = j ∧ (i = 0 ∨ i = 1)
      then bridge (k:=k) Q u.val else 0) := canonical_clique_pair a u U g h i j
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [show ∀ g i j b, publicArc a u (C g i) (L j b) = 0 from fun _ _ _ _ => rfl,
    show ∀ g i j b, publicArc a u (C g i) (R j b) = 0 from fun _ _ _ _ => rfl,
    show ∀ i b j c, publicArc a u (L i b) (L j c) = 0 from fun _ _ _ _ => rfl,
    show ∀ i b j c, publicArc a u (L i b) (R j c) = 0 from fun _ _ _ _ => rfl,
    show ∀ i b j c, publicArc a u (R i b) (L j c) = 0 from fun _ _ _ _ => rfl,
    show ∀ i b j c, publicArc a u (R i b) (R j c) = 0 from fun _ _ _ _ => rfl,
    ite_self, Finset.sum_const_zero, add_zero, hl, hr, hc]
  by_cases hAB : separated U 0 1 <;> by_cases hBC : separated U 1 2 <;>
    simp [hAB, hBC, Fin.sum_univ_three, ite_and, Finset.sum_ite_eq', sum_special_bridge,
      nsmul_eq_mul] <;> ring


theorem cut_A {k Q : ℕ} (x : Words k Q) (a : Address k) (u : Fin Q) :
    (instanceGraph x a u).cut (canonical a {0}) = base (k:=k) Q - 2 * (x a).val := by
  rw [instanceGraph_cut, Weighted.data_cut_A, public_cut_canonical]
  simp [separated, base]
  ring

theorem cut_B {k Q : ℕ} (x : Words k Q) (a : Address k) (u : Fin Q) :
    (instanceGraph x a u).cut (canonical a {1}) =
      base (k:=k) Q - 2 * (x a).val + 2 * bridge (k:=k) Q u.val := by
  rw [instanceGraph_cut, Weighted.data_cut_B, public_cut_canonical]
  simp [separated, base]
  ring

theorem cut_C {k Q : ℕ} (x : Words k Q) (a : Address k) (u : Fin Q) :
    (instanceGraph x a u).cut (canonical a {2}) = 2 * bridge (k:=k) Q u.val := by
  rw [instanceGraph_cut, Weighted.data_cut_C, public_cut_canonical]
  simp [separated]

private theorem terminals_A {k : ℕ} (a : Address k) :
    stSource k ∈ canonical a {0} ∧ stTarget k ∉ canonical a {0} := by
  simp [primary]

private theorem terminals_C_compl {k : ℕ} (a : Address k) :
    stSource k ∈ (canonical a {2})ᶜ ∧ stTarget k ∉ (canonical a {2})ᶜ := by
  simp [primary]

private theorem proper_of_terminals {k : ℕ} {S : Finset (Vertex k)}
    (h : stSource k ∈ S ∧ stTarget k ∉ S) : ProperShore S :=
  ⟨⟨_, h.1⟩, fun e => h.2 (e ▸ Finset.mem_univ _)⟩

private theorem canonical_proper {k : ℕ} (a : Address k) {U : Finset (Fin 3)}
    (h : ProperShore (canonical a U)) : U.Nonempty ∧ U ≠ Finset.univ := by
  obtain ⟨⟨v,hv⟩,huniv⟩ := h
  refine ⟨⟨primary a v, (mem_canonical a U v).mp hv⟩, fun h => huniv ?_⟩
  subst U
  ext w
  simp

private theorem quotient_cases :
    ∀ U : Finset (Fin 3), U.Nonempty → U ≠ Finset.univ →
      U = {0} ∨ U = {1} ∨ U = {2} ∨ Uᶜ = {0} ∨ Uᶜ = {1} ∨ Uᶜ = {2} := by decide

/-- Every sufficiently small proper shore has, up to complement, one of the
three explicit candidate shapes. The two possible winners both separate the fixed terminals. -/
theorem small_cases {k Q : ℕ} (x : Words k Q) (a : Address k) (u : Fin Q)
    {S : Finset (Vertex k)} (hp : ProperShore S)
    (hs : (instanceGraph x a u).cut S ≤ 2 * bridge (k:=k) Q u.val) :
    ∃ g : Fin 3, S = canonical a {g} ∨ Sᶜ = canonical a {g} := by
  obtain ⟨U,rfl⟩ := canonical_of_small x a u S hs
  obtain ⟨hne,hnu⟩ := canonical_proper a hp
  rcases quotient_cases U hne hnu with (h | h | h | h | h | h)
  · exact ⟨0, Or.inl (congrArg _ h)⟩
  · exact ⟨1, Or.inl (congrArg _ h)⟩
  · exact ⟨2, Or.inl (congrArg _ h)⟩
  · exact ⟨0, Or.inr (by rw [← canonical_compl, h])⟩
  · exact ⟨1, Or.inr (by rw [← canonical_compl, h])⟩
  · exact ⟨2, Or.inr (by rw [← canonical_compl, h])⟩

theorem optValue {k Q : ℕ} (x : Words k Q) (a : Address k) (u : Fin Q) :
    mincutValue (instanceGraph x a u) =
      min (base (k:=k) Q - 2 * (x a).val) (2 * bridge (k:=k) Q u.val) := by
  have hpA := proper_of_terminals (terminals_A a)
  have hpC := proper_of_terminals (terminals_C_compl a)
  obtain ⟨S,hS,he⟩ := exists_isMinCut (instanceGraph x a u)
    ⟨canonical a {0}, (mem_properShores _).mpr hpA⟩
  have hA := hS.2 _ hpA
  have hC := hS.2 _ hpC
  rw [cut_A] at hA
  rw [WeightedGraph.cut_compl,cut_C] at hC
  have hb := bridge_pos a u
  rw [← he]
  refine le_antisymm (le_min hA hC) ?_
  obtain ⟨g,hg⟩ := small_cases x a u hS.1 hC
  have hg' : (instanceGraph x a u).cut S = (instanceGraph x a u).cut (canonical a {g}) := by
    rcases hg with h | h
    · rw [h]
    · rw [← h, WeightedGraph.cut_compl]
  rw [hg']
  have hg3 : g = 0 ∨ g = 1 ∨ g = 2 := (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) g
  rcases hg3 with (rfl | rfl | rfl)
  · rw [cut_A]; exact min_le_left _ _
  · rw [cut_B]; exact (min_le_left _ _).trans (by linarith)
  · rw [cut_C]; exact min_le_right _ _

theorem mincutValue_lt_rival {k Q : ℕ} (x : Words k Q) (a : Address k) (u : Fin Q) :
    mincutValue (instanceGraph x a u) < 2 * bridge (k:=k) Q u.val ↔ u.val ≤ (x a).val := by
  rw [optValue, min_lt_iff]
  simp only [lt_self_iff_false, or_false]
  unfold bridge
  constructor
  · intro h
    have hr : (u.val : ℝ) < ((x a).val : ℝ) + 1 := by linarith
    have hn : u.val < (x a).val + 1 := by exact_mod_cast hr
    omega
  · intro h
    have hr : (u.val : ℝ) ≤ (x a).val := by exact_mod_cast h
    linarith


def chooseShore {k Q : ℕ} (x : Words k Q) (a : Address k) (u : Fin Q) : Finset (Vertex k) :=
  if u.val ≤ (x a).val then canonical a {0} else (canonical a {2})ᶜ

theorem chooseShore_terminals {k Q : ℕ} (x : Words k Q) (a : Address k) (u : Fin Q) :
    stSource k ∈ chooseShore x a u ∧ stTarget k ∉ chooseShore x a u := by
  unfold chooseShore
  split
  · exact terminals_A a
  · exact terminals_C_compl a

theorem chooseShore_value {k Q : ℕ} (x : Words k Q) (a : Address k) (u : Fin Q) :
    (instanceGraph x a u).cut (chooseShore x a u) = mincutValue (instanceGraph x a u) := by
  rw [optValue]
  unfold chooseShore
  split
  · rename_i h
    rw [cut_A, min_eq_left]
    have hr : (u.val : ℝ) ≤ (x a).val := by exact_mod_cast h
    unfold bridge
    linarith
  · rename_i h
    rw [WeightedGraph.cut_compl, cut_C, min_eq_right]
    have hr : ((x a).val : ℝ) + 1 ≤ u.val := by
      exact_mod_cast (show (x a).val + 1 ≤ u.val by omega)
    unfold bridge
    linarith

/-- The optimum partition separates clique A from clique B precisely above threshold;
the test also accepts complementary representations of the same partition. -/
def shoreBit {k : ℕ} (S : Finset (Vertex k)) : Bool :=
  decide ((stSource k ∈ S) ≠ (marker k ∈ S))

@[simp] theorem shoreBit_compl {k : ℕ} (S : Finset (Vertex k)) :
    shoreBit Sᶜ = shoreBit S := by
  simp only [shoreBit, Finset.mem_compl]
  by_cases hs : stSource k ∈ S <;> by_cases hm : marker k ∈ S <;> simp [hs,hm]

theorem decode_shore {k Q : ℕ} (x : Words k Q) (a : Address k) (u : Fin Q)
    (S : Finset (Vertex k)) (hp : ProperShore S)
    (hv : (instanceGraph x a u).cut S = mincutValue (instanceGraph x a u)) :
    shoreBit S = decide (u.val ≤ (x a).val) := by
  have hlt : (instanceGraph x a u).cut S < 2 * bridge (k:=k) Q u.val ↔
      u.val ≤ (x a).val := by rw [hv, mincutValue_lt_rival]
  have hS : (instanceGraph x a u).cut S ≤ 2 * bridge (k:=k) Q u.val := by
    rw [hv,optValue]; exact min_le_right _ _
  obtain ⟨g,hg⟩ := small_cases x a u hp hS
  have hc : (instanceGraph x a u).cut S = (instanceGraph x a u).cut (canonical a {g}) := by
    rcases hg with h | h
    · rw [h]
    · rw [← h, WeightedGraph.cut_compl]
  have hb : shoreBit S = shoreBit (canonical a {g}) := by
    rcases hg with h | h
    · rw [h]
    · rw [← h, shoreBit_compl]
  rw [hc] at hlt hS hv
  rw [hb]
  have hg3 : g = 0 ∨ g = 1 ∨ g = 2 := (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) g
  rcases hg3 with (rfl | rfl | rfl)
  · rw [cut_A] at hlt
    have hn : u.val ≤ (x a).val := by
      by_contra h
      have hr : ((x a).val : ℝ) + 1 ≤ u.val := by
        exact_mod_cast (show (x a).val + 1 ≤ u.val by omega)
      rw [cut_A] at hS
      unfold bridge at hS
      linarith
    simp [shoreBit, primary, hn]
  · exfalso
    rw [cut_B, optValue] at hv
    have hm : min (base (k:=k) Q - 2 * (x a).val) (2 * bridge (k:=k) Q u.val) ≤
        base (k:=k) Q - 2 * (x a).val := min_le_left _ _
    linarith [bridge_pos a u]
  · rw [cut_C] at hlt
    have hn : ¬u.val ≤ (x a).val := fun h => (lt_irrefl _) (hlt.mpr h)
    simp [shoreBit, primary, hn]

theorem decode_global_shore {k Q : ℕ} (x : Words k Q) (a : Address k) (u : Fin Q)
    (S : Finset (Vertex k)) (h : IsMinCut (instanceGraph x a u) S) :
    shoreBit S = decide (u.val ≤ (x a).val) := by
  obtain ⟨T,hT,he⟩ := exists_isMinCut (instanceGraph x a u)
    ⟨S, (mem_properShores _).mpr h.1⟩
  exact decode_shore x a u S h.1 ((le_antisymm (h.2 T hT.1) (hT.2 S h.1)).trans he)

theorem decode_st_shore {k Q : ℕ} (x : Words k Q) (a : Address k) (u : Fin Q)
    (S : Finset (Vertex k)) (h : IsSTMinCut (instanceGraph x a u) (stSource k) (stTarget k) S) :
    shoreBit S = decide (u.val ≤ (x a).val) := by
  have hp := proper_of_terminals (show stSource k ∈ S ∧ stTarget k ∉ S from ⟨h.1, h.2.1⟩)
  obtain ⟨T,hT,he⟩ := exists_isMinCut (instanceGraph x a u)
    ⟨S, (mem_properShores _).mpr hp⟩
  have ht := chooseShore_terminals x a u
  exact decode_shore x a u S hp (le_antisymm
    ((h.2.2 _ ht.1 ht.2).trans_eq (chooseShore_value x a u))
    (he ▸ hT.2 S hp))


theorem st_opt_value {k Q : ℕ} (x : Words k Q) (a : Address k) (u : Fin Q)
    (S : Finset (Vertex k)) (h : IsSTMinCut (instanceGraph x a u) (stSource k) (stTarget k) S) :
    (instanceGraph x a u).cut S = mincutValue (instanceGraph x a u) := by
  have hp := proper_of_terminals (show stSource k ∈ S ∧ stTarget k ∉ S from ⟨h.1, h.2.1⟩)
  obtain ⟨T,hT,he⟩ := exists_isMinCut (instanceGraph x a u)
    ⟨S, (mem_properShores _).mpr hp⟩
  have ht := chooseShore_terminals x a u
  exact le_antisymm
    ((h.2.2 _ ht.1 ht.2).trans_eq (chooseShore_value x a u))
    (he ▸ hT.2 S hp)


/-- A natural-number capacity for each compensated B–C edge. -/
def bridgeNat (k Q u : ℕ) : ℕ := 2 * k * Q - Q + 2 * k * CliqueSize k + 1 - u

theorem cast_bridgeNat {k Q : ℕ} (a : Address k) (u : Fin Q) :
    (bridgeNat k Q u.val : ℝ) = bridge (k:=k) Q u.val := by
  have hk : 1 ≤ k := by have := a.1.isLt; omega
  have hkq : Q ≤ 2 * k * Q := by
    nlinarith
  have hu : u.val ≤ 2 * k * Q - Q + 2 * k * CliqueSize k + 1 := by
    have h := u.isLt
    have h2 : Q + Q ≤ 2 * k * Q := by
      simpa only [two_mul Q] using Nat.mul_le_mul_right Q (show 2 ≤ 2*k by omega)
    omega
  unfold bridgeNat bridge base
  rw [Nat.cast_sub hu]
  push_cast [Nat.cast_sub hkq]
  ring

def heavyNat (k Q : ℕ) : ℕ := 20 * (k+1) * (CliqueSize k + Q)

@[simp] theorem cast_heavyNat (k Q : ℕ) :
    (heavyNat k Q : ℝ) = heavy k Q := by simp [heavyNat, heavy]

private theorem publicArc_isIntegral {k Q : ℕ} (a : Address k) (u : Fin Q) (v w : Vertex k) :
    ∃ c : ℕ, publicArc a u v w = c := by
  have hb := cast_bridgeNat a u
  have hbc := bridge_pos a u
  have hh := bridge_upper (k:=k) u
  have hs : bridgeNat k Q u.val ≤ heavyNat k Q := by
    have h : (bridgeNat k Q u.val : ℝ) ≤ heavyNat k Q := by
      rw [hb,cast_heavyNat]; linarith
    exact_mod_cast h
  have hsub : ((heavyNat k Q - bridgeNat k Q u.val : ℕ) : ℝ) =
      heavy k Q - bridge (k:=k) Q u.val := by
    rw [Nat.cast_sub hs, hb, cast_heavyNat]
  rcases v with ⟨_,_⟩ | (⟨_,_⟩ | ⟨_,_⟩) <;>
  rcases w with ⟨_,_⟩ | (⟨_,_⟩ | ⟨_,_⟩) <;>
  simp only [publicArc] <;> (try split_ifs) <;> (try simp only [add_zero, zero_add, sub_zero]) <;>
    first
    | exact ⟨0, (Nat.cast_zero (R:=ℝ)).symm⟩
    | exact ⟨1, (Nat.cast_one (R:=ℝ)).symm⟩
    | exact ⟨heavyNat k Q, (cast_heavyNat k Q).symm⟩
    | exact ⟨bridgeNat k Q u.val, hb.symm⟩
    | exact ⟨heavyNat k Q - bridgeNat k Q u.val, hsub.symm⟩
    | exact ⟨1 + heavyNat k Q,
        (show ((1 + heavyNat k Q : ℕ) : ℝ) = 1 + heavy k Q by simp).symm⟩

theorem instanceGraph_isIntegral {k Q : ℕ} (x : Words k Q) (a : Address k) (u : Fin Q) :
    (instanceGraph x a u).IsIntegral := by
  apply WeightedGraph.IsIntegral.add
  · intro v w
    exact ⟨arcNat x v w + arcNat x w v, by simp [data, ofOriented]⟩
  · intro v w
    obtain ⟨m,hm⟩ := publicArc_isIntegral a u v w
    obtain ⟨n,hn⟩ := publicArc_isIntegral a u w v
    exact ⟨m+n, by simp [publicGraph,ofOriented,hm,hn]⟩

theorem publicArc_le {k Q : ℕ} (a : Address k) (u : Fin Q) (v w : Vertex k) :
    publicArc a u v w ≤ heavy k Q + 1 := by
  have hb := bridge_pos a u
  have hh := bridge_upper (k:=k) u
  rcases v with ⟨_,_⟩ | (⟨_,_⟩ | ⟨_,_⟩) <;>
  rcases w with ⟨_,_⟩ | (⟨_,_⟩ | ⟨_,_⟩) <;>
  simp only [publicArc] <;> (try split_ifs) <;> linarith

/-- A uniform polynomial bound (when the word alphabet is polynomial in \(k\)). -/
theorem instanceGraph_edge_bound {k Q : ℕ} (x : Words k Q) (a : Address k) (u : Fin Q)
    (v w : Vertex k) : (instanceGraph x a u).w v w ≤ 4 * (Q : ℝ) + 2 * (heavy k Q + 1) := by
  have he1 := publicArc_le a u v w
  have he2 := publicArc_le a u w v
  have hd1 : arc x v w ≤ 2 * (Q : ℝ) := by
    rw [← cast_arcNat]
    exact_mod_cast arcNat_le x v w
  have hd2 : arc x w v ≤ 2 * (Q : ℝ) := by
    rw [← cast_arcNat]
    exact_mod_cast arcNat_le x w v
  change (arc x v w + arc x w v) + (publicArc a u v w + publicArc a u w v) ≤ _
  linarith

private theorem publicArc_support_public {k Q : ℕ} (a b : Address k) (u t : Fin Q)
    (v w : Vertex k) : 0 < publicArc a u v w ↔ 0 < publicArc b t v w := by
  have hu := bridge_pos a u
  have ht := bridge_pos b t
  have hH := bridge_upper (k:=k) u
  have hT := bridge_upper (k:=k) t
  rcases v with ⟨g,i⟩ | (⟨i,l⟩ | ⟨i,l⟩) <;>
  rcases w with ⟨h,j⟩ | (⟨j,r⟩ | ⟨j,r⟩)
  · simp only [publicArc]
    split_ifs <;> (first | linarith | constructor <;> intro e <;> linarith)
  · rfl
  · rfl
  · rcases data_location a (L i l) trivial with ha | ha <;>
    rcases data_location b (L i l) trivial with hb | hb <;>
    fin_cases h <;> norm_num [publicArc,ha,hb] <;> (first | linarith | constructor <;> intro e <;> linarith)
  · rfl
  · rfl
  · rcases data_location a (R i l) trivial with ha | ha <;>
    rcases data_location b (R i l) trivial with hb | hb <;>
    fin_cases h <;> norm_num [publicArc,ha,hb] <;> (first | linarith | constructor <;> intro e <;> linarith)
  · rfl
  · rfl

theorem instanceGraph_support_public {k Q : ℕ} (x y : Words k Q) (a b : Address k)
    (u t : Fin Q) (v w : Vertex k) :
    0 < (instanceGraph x a u).w v w ↔ 0 < (instanceGraph y b t).w v w := by
  have hn (p q : Vertex k) (c : Address k) (i : Fin Q) : 0 ≤ publicArc c i p q := by
    have hb := bridge_pos c i
    have hh := bridge_upper (k:=k) i
    rcases p with ⟨_,_⟩ | (⟨_,_⟩ | ⟨_,_⟩) <;>
    rcases q with ⟨_,_⟩ | (⟨_,_⟩ | ⟨_,_⟩) <;>
    simp only [publicArc] <;> (try split_ifs) <;> linarith
  have H {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) : 0 < p + q ↔ 0 < p ∨ 0 < q := by
    constructor
    · intro hs
      by_contra h
      push Not at h
      linarith [h.1, h.2]
    · rintro (h|h) <;> linarith
  simp only [instanceGraph, WeightedGraph.add_w]
  rw [H ((data x).nonneg v w) ((publicGraph a u).nonneg v w),
    H ((data y).nonneg v w) ((publicGraph b t).nonneg v w)]
  simp only [publicGraph, ofOriented, H (hn v w _ _) (hn w v _ _)]
  rw [data_support_public x y v w, publicArc_support_public a b u t v w,
    publicArc_support_public a b u t w v]


private theorem fin_zero_ne_one (k : ℕ) : (0 : Fin (CliqueSize k)) ≠ 1 := by
  intro h
  have he := congrArg Fin.val h
  rw [Fin.val_zero, Fin.val_one] at he
  omega

private def correction {k : ℕ} (g h : Fin 3) (i j : Fin (CliqueSize k)) : ℝ :=
  (if (g = 1 ∧ h = 2 ∨ g = 2 ∧ h = 1) ∧ i = j ∧ (i = 0 ∨ i = 1) then 1 else 0) -
  (if g = h ∧ g ≠ 0 ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) then 1 else 0)

private theorem correction_sum {k : ℕ} (g : Fin 3) (i : Fin (CliqueSize k)) :
    (∑ h : Fin 3, ∑ j : Fin (CliqueSize k), correction g h i j) = 0 := by
  fin_cases g <;> by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;>
    simp [Fin.sum_univ_three, correction, h0,h1, fin_zero_ne_one k,
      (fin_zero_ne_one k).symm, Finset.sum_sub_distrib, ite_and, or_assoc]

private theorem clique_pair_formula {k Q : ℕ} (a : Address k) (u : Fin Q)
    (g h : Fin 3) (i j : Fin (CliqueSize k)) :
    publicArc a u (C g i) (C h j) + publicArc a u (C h j) (C g i) =
      (if g = h ∧ i ≠ j then heavy k Q else 0) +
      (if (g = 0 ∧ h = 1 ∨ g = 1 ∧ h = 0) ∧ i = 0 ∧ j = 0 then 1 else 0) +
      bridge (k:=k) Q u.val * correction g h i j := by
  have h01 := fin_zero_ne_one k
  have hlt : (0 : Fin (CliqueSize k)) < 1 := by rw [Fin.lt_def, Fin.val_zero, Fin.val_one]; omega
  fin_cases g <;> fin_cases h <;>
    simp [publicArc, correction] <;> split_ifs <;> (try (ring; done))
  all_goals
    exfalso
    grind [lt_trichotomy]

private theorem clique_row_invariant {k Q : ℕ} (a b : Address k) (u t : Fin Q)
    (g : Fin 3) (i : Fin (CliqueSize k)) :
    (∑ h : Fin 3, ∑ j : Fin (CliqueSize k),
      (publicArc a u (C g i) (C h j) + publicArc a u (C h j) (C g i))) =
    (∑ h : Fin 3, ∑ j : Fin (CliqueSize k),
      (publicArc b t (C g i) (C h j) + publicArc b t (C h j) (C g i))) := by
  simp only [clique_pair_formula, Finset.sum_add_distrib, ← Finset.mul_sum, correction_sum, mul_zero, add_zero]

private theorem selected_count {k : ℕ} (H : ℝ) (a b : Fin k) (g : Fin 3)
    (p r : Fin k → Bool → Fin 3)
    (hp : ∀ i l, p i l = (if i = a ∧ l = false then 1 else 0))
    (hr : ∀ i l, r i l = (if i = b ∧ l = false then 1 else 0)) :
    (∑ i : Fin k, ∑ l : Bool, if p i l = g then H else 0) =
      ∑ i : Fin k, ∑ l : Bool, if r i l = g then H else 0 := by
  let e := Equiv.swap a b
  have h (i : Fin k) : e i = b ↔ i = a := by
    have he : e a = b := Equiv.swap_apply_left a b
    rw [← he, e.injective.eq_iff]
  let f : Fin k → ℝ := fun i => ∑ l : Bool, if r i l = g then H else 0
  calc
    _ = ∑ i : Fin k, f (e i) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
      have hpr : p i l = r (e i) l := by rw [hp, hr]; simp only [h]
      by_cases he : p i l = g
      · have he' : r (e i) l = g := hpr ▸ he
        simp [f, he, he']
      · have he' : r (e i) l ≠ g := hpr ▸ he
        simp [f, he, he']
    _ = _ := Equiv.sum_comp e f

private theorem sum_designated {k : ℕ} (H : ℝ) (z : Fin 3) :
    (∑ g : Fin 3, ∑ _ : Fin (CliqueSize k), if z = g then H else 0) =
      (CliqueSize k : ℝ) * H := by
  calc
    _ = ∑ g : Fin 3, if g = z then (CliqueSize k : ℝ) * H else 0 := by
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases h : g = z
      · simp [h,nsmul_eq_mul]
      · simp [h,Ne.symm h]
    _ = _ := by simp

theorem public_degree_invariant {k Q : ℕ} (a b : Address k) (u t : Fin Q) (v : Vertex k) :
    (publicGraph a u).degree v = (publicGraph b t).degree v := by
  rcases v with ⟨g,i⟩ | (⟨i,l⟩ | ⟨i,l⟩)
  · simp only [WeightedGraph.degree, publicGraph, ofOriented, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [clique_row_invariant a b u t g i,
      show ∀ j l, publicArc a u (C g i) (L j l) = 0 from fun _ _ => rfl,
      show ∀ j l, publicArc a u (C g i) (R j l) = 0 from fun _ _ => rfl,
      show ∀ j l, publicArc b t (C g i) (L j l) = 0 from fun _ _ => rfl,
      show ∀ j l, publicArc b t (C g i) (R j l) = 0 from fun _ _ => rfl,
      zero_add]
    simp only [publicArc, Finset.sum_add_distrib]
    have hL := selected_count (heavy k Q) a.1 b.1 g (fun j b' => primary a (L j b'))
      (fun j b' => primary b (L j b')) (fun _ _ => rfl) (fun _ _ => rfl)
    have hR := selected_count (heavy k Q) a.2 b.2 g (fun j b' => primary a (R j b'))
      (fun j b' => primary b (R j b')) (fun _ _ => rfl) (fun _ _ => rfl)
    rw [hL,hR]
  · simp only [WeightedGraph.degree, publicGraph, ofOriented, Fintype.sum_sum_type, Fintype.sum_prod_type,
      publicArc, zero_add, add_zero, Finset.sum_const_zero, Finset.sum_add_distrib]
    rw [sum_designated, sum_designated]
  · simp only [WeightedGraph.degree, publicGraph, ofOriented, Fintype.sum_sum_type, Fintype.sum_prod_type,
      publicArc, zero_add, add_zero, Finset.sum_const_zero, Finset.sum_add_distrib]
    rw [sum_designated, sum_designated]

theorem instanceGraph_degree_public {k Q : ℕ} (x y : Words k Q) (a b : Address k)
    (u t : Fin Q) (v : Vertex k) : (instanceGraph x a u).degree v = (instanceGraph y b t).degree v := by
  have h (z : Words k Q) (e : Address k) (s : Fin Q) :
      (instanceGraph z e s).degree v = (data z).degree v + (publicGraph e s).degree v := by
    simp only [WeightedGraph.degree, instanceGraph, WeightedGraph.add_w, Finset.sum_add_distrib]
  rw [h, h, data_degree_public x y v, public_degree_invariant a b u t v]


theorem instanceGraph_connected {k Q : ℕ} (x : Words k Q) (a : Address k) (u : Fin Q) :
    (instanceGraph x a u).support.Connected := by
  apply (SupportForest.support_connected_iff_pos _ (by rw [card_vertex]; omega)).mpr
  rw [optValue, lt_min_iff]
  refine ⟨?_, by linarith [bridge_pos a u]⟩
  rw [← cut_A x a u, instanceGraph_cut, public_cut_canonical]
  simp [separated]
  have hd := (data x).cut_nonneg (canonical a {0})
  have hz : 0 ≤ 4 * (k : ℝ) * (4 * (k : ℝ) + 4) := by positivity
  linarith

end
end CutQueryComplexity.Cut48.OneBatch.Weighted
