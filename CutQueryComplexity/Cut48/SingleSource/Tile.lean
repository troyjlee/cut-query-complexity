import CutQueryComplexity.Cut48.SingleSource.Counting

set_option autoImplicit false

/-! # The ternary 4-cycle perturbation

The center is a directed 4-cycle. The two extremes are opposite bidirected
matchings. No state changes any in- or out-degree, and the outgoing-cut
difference factors as the product of two signed membership differences. -/

namespace CutQueryComplexity.Cut48.SingleSource

open Finset

/-- A bipartite tile, oriented from left to right. -/
def tileForward (z : ℤ) (l r : Bool) : ℕ :=
  if (l = r) ↔ (0 ≤ z) then 1 else 0

/-- A bipartite tile, oriented from right to left (the arguments are still l,r). -/
def tileBackward (z : ℤ) (l r : Bool) : ℕ :=
  if (l = r) ↔ (0 < z) then 1 else 0

theorem tileForward_le_one (z : ℤ) (l r : Bool) : tileForward z l r ≤ 1 := by
  unfold tileForward; split <;> omega

theorem tileBackward_le_one (z : ℤ) (l r : Bool) : tileBackward z l r ≤ 1 := by
  unfold tileBackward; split <;> omega

@[simp] theorem sum_tileForward_left (z : ℤ) (r : Bool) : ∑ l, tileForward z l r = 1 := by
  by_cases h : 0 ≤ z <;> cases r <;> simp [tileForward, h]

@[simp] theorem sum_tileForward_right (z : ℤ) (l : Bool) : ∑ r, tileForward z l r = 1 := by
  by_cases h : 0 ≤ z <;> cases l <;> simp [tileForward, h]

@[simp] theorem sum_tileBackward_left (z : ℤ) (r : Bool) : ∑ l, tileBackward z l r = 1 := by
  by_cases h : 0 < z <;> cases r <;> simp [tileBackward, h]

@[simp] theorem sum_tileBackward_right (z : ℤ) (l : Bool) : ∑ r, tileBackward z l r = 1 := by
  by_cases h : 0 < z <;> cases l <;> simp [tileBackward, h]

theorem tile_sym_center (l r : Bool) :
    tileForward 0 l r + tileBackward 0 l r = 1 := by
  cases l <;> cases r <;> decide

/-- The tile's contribution to the outgoing cut. -/
def tileOut (z : ℤ) (p q : Bool → Bool) : ℕ :=
  ∑ l, ∑ r, ((if p l && !(q r) then tileForward z l r else 0) +
    (if q r && !(p l) then tileBackward z l r else 0))

def indicator (b : Bool) : ℤ := if b then 1 else 0

def tileCoef (p q : Bool → Bool) : ℤ :=
  (indicator (p false) - indicator (p true)) *
    (indicator (q true) - indicator (q false))

theorem tileOut_affine (z : ℤ) (hz : -1 ≤ z ∧ z ≤ 1) (p q : Bool → Bool) :
    (tileOut z p q : ℤ) = tileOut 0 p q + tileCoef p q * z := by
  have hcases : z = -1 ∨ z = 0 ∨ z = 1 := by omega
  rcases hcases with rfl | rfl | rfl
  · cases p0 : p false <;> cases p1 : p true <;>
      cases q0 : q false <;> cases q1 : q true <;>
      simp [tileOut, tileCoef, tileForward, tileBackward, indicator, p0, p1, q0, q1]
  · simp
  · cases p0 : p false <;> cases p1 : p true <;>
      cases q0 : q false <;> cases q1 : q true <;>
      simp [tileOut, tileCoef, tileForward, tileBackward, indicator, p0, p1, q0, q1]

@[simp] theorem tileCoef_const_left (a : Bool) (q : Bool → Bool) :
    tileCoef (fun _ => a) q = 0 := by simp [tileCoef]

@[simp] theorem tileCoef_const_right (a : Bool) (p : Bool → Bool) :
    tileCoef p (fun _ => a) = 0 := by simp [tileCoef]

theorem tileCoef_selector (l r : Bool) :
    tileCoef (fun x => decide (x = l)) (fun x => decide (x ≠ r)) = (if l = r then 1 else -1) := by
  cases l <;> cases r <;> decide

end CutQueryComplexity.Cut48.SingleSource
