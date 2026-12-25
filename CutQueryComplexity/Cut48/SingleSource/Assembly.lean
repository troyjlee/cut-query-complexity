import CutQueryComplexity.Cut48.SingleSource.Tile

set_option autoImplicit false

/-! # Assemble the affine family from a fixed public digraph and disjoint tiles.
The tile vertex maps may overlap at vertices (as in the hard instance); only directed
arc supports need be disjoint to preserve simplicity. -/

namespace CutQueryComplexity.Cut48.SingleSource

open Finset

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]

/-- The matrix of one directed arc, possibly with zero capacity. -/
def arc (w : ℕ) (a b u v : V) : ℕ := if u = a ∧ v = b then w else 0

private theorem sum_arc_cut (w : ℕ) (a b : V) (S : Finset V) :
    (∑ u ∈ S, ∑ v ∈ Sᶜ, arc w a b u v) =
      if a ∈ S ∧ b ∉ S then w else 0 := by
  simp only [arc, ite_and]
  split_ifs <;> simp_all

/-- Exchange the sum of arc contributions with cut evaluation. -/
private theorem sum_cut_interchange {J : Type*} [Fintype J]
    (M : J → V → V → ℕ) (S : Finset V) :
    (∑ u ∈ S, ∑ v ∈ Sᶜ, ∑ i, M i u v) = ∑ i, ∑ u ∈ S, ∑ v ∈ Sᶜ, M i u v := by
  calc
    _ = ∑ u ∈ S, ∑ i, ∑ v ∈ Sᶜ, M i u v :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Arc matrix of a tile whose sides are distinguished by two Boolean vertex maps. -/
def tileCap (L R : Bool → V) (z : ℤ) (u v : V) : ℕ :=
  ∑ l, ∑ r, (arc (tileForward z l r) (L l) (R r) u v +
    arc (tileBackward z l r) (R r) (L l) u v)

omit [Fintype V] in
private theorem tileCap_diag (L R : Bool → V) (h : ∀ l r, L l ≠ R r)
    (z : ℤ) (v : V) : tileCap L R z v v = 0 := by
  unfold tileCap
  apply Finset.sum_eq_zero
  intro l _
  apply Finset.sum_eq_zero
  intro r _
  unfold arc
  split_ifs with h1 h2 h2
  · exact (h l r (h1.1.symm.trans h1.2)).elim
  · exact (h l r (h1.1.symm.trans h1.2)).elim
  · exact (h l r (h2.2.symm.trans h2.1)).elim
  · rfl

theorem cut_tileCap (L R : Bool → V) (S : Finset V) (z : ℤ) :
    (∑ u ∈ S, ∑ v ∈ Sᶜ, tileCap L R z u v) =
      tileOut z (fun l => decide (L l ∈ S)) (fun r => decide (R r ∈ S)) := by
  unfold tileCap
  rw [sum_cut_interchange]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [sum_cut_interchange]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Finset.sum_add_distrib, sum_arc_cut]
  by_cases hl : L l ∈ S <;> by_cases hr : R r ∈ S <;> simp [hl, hr]

/-- All signs change only the tiles, not the public graph. -/
def family (P : DiGraph V) (L R : I → Bool → V)
    (disj : ∀ i l r, L i l ≠ R i r) (z : I → ℤ) : DiGraph V where
  c u v := P.c u v + ∑ i, tileCap (L i) (R i) (z i) u v
  diag v := by
    simp only [P.diag, zero_add]
    exact Finset.sum_eq_zero fun i _ => tileCap_diag (L i) (R i) (disj i) (z i) v

theorem family_out (P : DiGraph V) (L R : I → Bool → V)
    (disj : ∀ i l r, L i l ≠ R i r) (z : I → ℤ) (S : Finset V) :
    (family P L R disj z).out S = P.out S + ∑ i, tileOut (z i)
      (fun l => decide (L i l ∈ S)) (fun r => decide (R i r ∈ S)) := by
  unfold DiGraph.out DiGraph.arcs family
  simp only [Finset.sum_add_distrib]
  rw [sum_cut_interchange]
  congr 1
  exact Finset.sum_congr rfl fun i _ => cut_tileCap (L i) (R i) S (z i)

/-- Signed coefficient of tile i in the outgoing cut. -/
def coefficient (L R : I → Bool → V) (S : Finset V) (i : I) : ℤ :=
  tileCoef (fun l => decide (L i l ∈ S)) (fun r => decide (R i r ∈ S))

theorem family_affine (P : DiGraph V) (L R : I → Bool → V)
    (disj : ∀ i l r, L i l ≠ R i r) (z : I → ℤ) (hz : Legal z) (S : Finset V) :
    ((family P L R disj z).out S : ℤ) = (family P L R disj 0).out S +
      ∑ i, coefficient L R S i * z i := by
  rw [family_out, family_out]
  push_cast
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => tileOut_affine (z i) (hz i) _ _

/-- If exactly one tile is cut nontrivially on both sides, this cut isolates its sign. -/
theorem family_isolates [DecidableEq I] (P : DiGraph V) (L R : I → Bool → V)
    (disj : ∀ i l r, L i l ≠ R i r) (i : I) (S : Finset V) (sgn : ℤ)
    (hval : coefficient L R S i = sgn)
    (hzero : ∀ j ≠ i, coefficient L R S j = 0)
    (z : I → ℤ) (hz : Legal z) :
    ((family P L R disj z).out S : ℤ) = (family P L R disj 0).out S + sgn * z i := by
  rw [family_affine P L R disj z hz, Finset.sum_eq_single i]
  · rw [hval]
  · intro j _ hj; rw [hzero j hj, zero_mul]
  · simp

end CutQueryComplexity.Cut48.SingleSource
