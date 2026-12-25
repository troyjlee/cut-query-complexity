import CutQueryComplexity.Cut48.OneBatch.Optimum
import CutQueryComplexity.Cut48.OneBatch.AugmentedIndex

/-! # The hidden integer table for weighted one-batch cut queries -/

namespace CutQueryComplexity.Cut48.OneBatch.Weighted
open scoped Classical
noncomputable section

abbrev Words (k Q : ℕ) := Address k → Fin Q

/-- Both entries in each matching have equal weight; every row and
column of the tile has the same weighted sum regardless of its word. -/
def tile {Q : ℕ} (z : Fin Q) (b c : Bool) : ℝ :=
  (Q : ℝ) + if b = c then (z.val : ℝ) else -(z.val : ℝ)

theorem tile_pos {Q : ℕ} (z : Fin Q) (b c : Bool) : 0 < tile z b c := by
  have hz : (z.val : ℝ) < Q := by exact_mod_cast z.isLt
  have hn : (0 : ℝ) ≤ z.val := Nat.cast_nonneg _
  unfold tile
  split <;> linarith

@[simp] theorem tile_sum_right {Q : ℕ} (z : Fin Q) (b : Bool) :
    (∑ c : Bool, tile z b c) = 2 * (Q : ℝ) := by
  cases b <;> simp [tile] <;> ring

@[simp] theorem tile_sum_left {Q : ℕ} (z : Fin Q) (c : Bool) :
    (∑ b : Bool, tile z b c) = 2 * (Q : ℝ) := by
  cases c <;> simp [tile] <;> ring

def arc {k Q : ℕ} (x : Words k Q) : Vertex k → Vertex k → ℝ
  | .inr (.inl (i,b)), .inr (.inr (j,c)) => tile (x (i,j)) b c
  | _, _ => 0

def data {k Q : ℕ} (x : Words k Q) : WeightedGraph (Vertex k) :=
  ofOriented (arc x)
    (by intro u v; rcases u with ⟨_,_⟩ | (⟨_,_⟩ | ⟨_,_⟩) <;>
        rcases v with ⟨_,_⟩ | (⟨_,_⟩ | ⟨_,_⟩) <;>
        first | exact (tile_pos _ _ _).le | exact le_rfl)
    (by intro v; rcases v with ⟨_,_⟩ | (⟨_,_⟩ | ⟨_,_⟩) <;> rfl)

@[simp] theorem data_degree_left {k Q : ℕ} (x : Words k Q) (i : Fin k) (b : Bool) :
    (data x).degree (L i b) = 2 * (k : ℝ) * Q := by
  simp [L, WeightedGraph.degree, data, ofOriented, Fintype.sum_sum_type,
    Fintype.sum_prod_type, arc]
  have hb (z : Fin Q) : tile z b true + tile z b false = 2 * (Q : ℝ) := by
    simpa using tile_sum_right z b
  simp_rw [hb]
  simp [nsmul_eq_mul]
  ring

@[simp] theorem data_degree_right {k Q : ℕ} (x : Words k Q) (j : Fin k) (b : Bool) :
    (data x).degree (R j b) = 2 * (k : ℝ) * Q := by
  simp [R, WeightedGraph.degree, data, ofOriented, Fintype.sum_sum_type,
    Fintype.sum_prod_type, arc]
  have hb (z : Fin Q) : tile z true b + tile z false b = 2 * (Q : ℝ) := by
    simpa using tile_sum_left z b
  simp_rw [hb]
  simp [nsmul_eq_mul]
  ring

@[simp] theorem data_degree_clique {k Q : ℕ} (x : Words k Q) (g : Fin 3)
    (u : Fin (CliqueSize k)) : (data x).degree (C g u) = 0 := by
  simp [C, WeightedGraph.degree, data, ofOriented, arc]

theorem data_degree_public {k Q : ℕ} (x y : Words k Q) (v : Vertex k) :
    (data x).degree v = (data y).degree v := by
  rcases v with ⟨g,u⟩ | (⟨i,b⟩ | ⟨j,b⟩)
  · exact (data_degree_clique x g u).trans (data_degree_clique y g u).symm
  · exact (data_degree_left x i b).trans (data_degree_left y i b).symm
  · exact (data_degree_right x j b).trans (data_degree_right y j b).symm

theorem data_support_public {k Q : ℕ} (x y : Words k Q) (u v : Vertex k) :
    0 < (data x).w u v ↔ 0 < (data y).w u v := by
  rcases u with ⟨_,_⟩ | (⟨_,_⟩ | ⟨_,_⟩) <;>
  rcases v with ⟨_,_⟩ | (⟨_,_⟩ | ⟨_,_⟩) <;>
  simp [data, ofOriented, arc, tile_pos]

theorem data_cut_congr {k Q : ℕ} (x : Words k Q) {S T : Finset (Vertex k)}
    (hL : ∀ i b, L i b ∈ S ↔ L i b ∈ T)
    (hR : ∀ j b, R j b ∈ S ↔ R j b ∈ T) :
    (data x).cut S = (data x).cut T := by
  simp only [data, ofOriented_cut]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rcases u with u | (u | u) <;> rcases v with v | (v | v) <;>
    rcases u with ⟨_,_⟩ <;> rcases v with ⟨_,_⟩ <;> simp [arc, ← hL, ← hR, L, R]

theorem data_cut_selected {k Q : ℕ} (x : Words k Q) (a : Address k) :
    (data x).cut {L a.1 false, R a.2 false} =
      4 * (k : ℝ) * Q - 2 * ((Q : ℝ) + (x a).val) := by
  have hn : L a.1 false ≠ R a.2 false := by simp [L, R]
  have h := (data x).cut_add_internal {L a.1 false, R a.2 false}
  have hv : (data x).w (L a.1 false) (R a.2 false) = (Q : ℝ) + (x a).val := by
    rcases a with ⟨i,j⟩
    simp [data, ofOriented, arc, tile]
  simp [Finset.sum_pair hn, (data x).diag, (data x).symm (R a.2 false) (L a.1 false), hv] at h
  linarith

theorem data_cut_A {k Q : ℕ} (x : Words k Q) (a : Address k) :
    (data x).cut (canonical a {0}) =
      4 * (k : ℝ) * Q - 2 * ((Q : ℝ) + (x a).val) := by
  rw [← data_cut_selected x a, ← WeightedGraph.cut_compl]
  apply data_cut_congr x
  · intro i b
    by_cases hi : i = a.1 <;> cases b <;> simp [primary, hi]
  · intro j b
    by_cases hj : j = a.2 <;> cases b <;> simp [primary, hj]

theorem data_cut_B {k Q : ℕ} (x : Words k Q) (a : Address k) :
    (data x).cut (canonical a {1}) =
      4 * (k : ℝ) * Q - 2 * ((Q : ℝ) + (x a).val) := by
  rw [← data_cut_selected x a]
  apply data_cut_congr x
  · intro i b
    by_cases hi : i = a.1 <;> cases b <;> simp [primary, hi]
  · intro j b
    by_cases hj : j = a.2 <;> cases b <;> simp [primary, hj]

theorem data_cut_C {k Q : ℕ} (x : Words k Q) (a : Address k) :
    (data x).cut (canonical a {2}) = 0 := by
  rw [← (data x).cut_empty]
  apply data_cut_congr x
  · intro i b
    by_cases hi : i = a.1 <;> cases b <;> simp [primary, hi]
  · intro j b
    by_cases hj : j = a.2 <;> cases b <;> simp [primary, hj]


/-- The data-only answer is a polynomial-size natural number, regardless of the address
and the threshold used in the public part. -/
def tileNat {Q : ℕ} (z : Fin Q) (b c : Bool) : ℕ :=
  if b = c then Q + z.val else Q - z.val

@[simp] theorem cast_tileNat {Q : ℕ} (z : Fin Q) (b c : Bool) :
    (tileNat z b c : ℝ) = tile z b c := by
  by_cases h : b = c <;> simp [tileNat, tile, h, Nat.cast_sub z.isLt.le, sub_eq_add_neg]

def arcNat {k Q : ℕ} (x : Words k Q) : Vertex k → Vertex k → ℕ
  | .inr (.inl (i,b)), .inr (.inr (j,c)) => tileNat (x (i,j)) b c
  | _, _ => 0

@[simp] theorem cast_arcNat {k Q : ℕ} (x : Words k Q) (v w : Vertex k) :
    (arcNat x v w : ℝ) = arc x v w := by
  rcases v with ⟨_,_⟩ | (⟨_,_⟩ | ⟨_,_⟩) <;>
  rcases w with ⟨_,_⟩ | (⟨_,_⟩ | ⟨_,_⟩) <;> simp [arcNat, arc]

theorem arcNat_le {k Q : ℕ} (x : Words k Q) (v w : Vertex k) :
    arcNat x v w ≤ 2 * Q := by
  rcases v with ⟨_,_⟩ | (⟨i,b⟩ | ⟨_,_⟩) <;>
    rcases w with ⟨_,_⟩ | (⟨_,_⟩ | ⟨j,c⟩) <;> simp [arcNat]
  have h := (x (i,j)).isLt
  unfold tileNat
  split <;> omega

def dataAnswer {k Q : ℕ} (x : Words k Q) (S : Finset (Vertex k)) :
    Fin (2 * Q * (16*k+12)^2 + 1) := by
  let s := ∑ v : Vertex k, ∑ w : Vertex k,
    if (v ∈ S ∧ w ∉ S) ∨ (w ∈ S ∧ v ∉ S) then arcNat x v w else 0
  have hs : s ≤ ∑ _v : Vertex k, ∑ _w : Vertex k, 2 * Q := by
    refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => ?_
    split
    · exact arcNat_le x v w
    · omega
  refine ⟨s, Nat.lt_succ_iff.mpr ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, card_vertex, nsmul_eq_mul] at hs
  change s ≤ (16*k+12)*((16*k+12)*(2*Q)) at hs
  exact hs.trans_eq (by ring)

@[simp] theorem cast_dataAnswer {k Q : ℕ} (x : Words k Q) (S : Finset (Vertex k)) :
    ((dataAnswer x S).val : ℝ) = (data x).cut S := by
  rw [data, ofOriented_cut]
  simp only [dataAnswer, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro w _
  split <;> simp

end
end CutQueryComplexity.Cut48.OneBatch.Weighted
