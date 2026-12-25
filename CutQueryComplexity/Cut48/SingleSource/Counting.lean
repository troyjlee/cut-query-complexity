import CutQueryComplexity.Graph.Directed
import Mathlib.Tactic

set_option autoImplicit false

/-! # Finite counting argument for cut-query certificates

A collision of two binary seeds produces a genuinely ternary (possibly signed)
perturbation, not a new random input. This is why output entropy is not needed:
the target predicate can have just one bit. -/

namespace CutQueryComplexity.Cut48.SingleSource

open Finset

variable {V I : Type*} [Fintype V] [DecidableEq V]

/-- The difference of two binary seeds is a legal ternary perturbation. -/
def seedDiff (x y : I → Fin 2) (i : I) : ℤ := (x i).val - (y i).val

def Legal (z : I → ℤ) : Prop := ∀ i, -1 ≤ z i ∧ z i ≤ 1

theorem legal_seedDiff (x y : I → Fin 2) : Legal (seedDiff x y) := by
  intro i
  have hx := (x i).isLt
  have hy := (y i).isLt
  unfold seedDiff
  omega

theorem legal_seed (x : I → Fin 2) : Legal (fun i => (x i).val) := by
  intro i
  change -1 ≤ ((x i).val : ℤ) ∧ ((x i).val : ℤ) ≤ 1
  have hx := (x i).isLt
  omega

theorem seedDiff_ne_zero {x y : I → Fin 2} (h : x ≠ y) :
    seedDiff x y ≠ 0 := by
  intro hz
  apply h
  funext i
  apply Fin.ext
  have hi := congrFun hz i
  change seedDiff x y i = 0 at hi
  unfold seedDiff at hi
  omega

/-- Exact preservation of every listed outgoing-cut answer. -/
def Agrees (G H : DiGraph V) (Q : Finset (Finset V)) : Prop :=
  ∀ S ∈ Q, H.out S = G.out S

/-- A certificate is for every simple graph consistent with the queried answers. -/
def Certifies (P : DiGraph V → Prop) (G : DiGraph V) (Q : Finset (Finset V)) : Prop :=
  ∀ H : DiGraph V, H.Simple → Agrees G H Q → (P H ↔ P G)

/-- Every target cut must meet its declared threshold. -/
def Meets (r : V) (T : Finset V) (threshold : V → ℕ) (G : DiGraph V) : Prop :=
  ∀ t ∈ T, ∀ S : Finset V, r ∈ S → t ∉ S → threshold t ≤ G.out S

theorem out_le_sq (G : DiGraph V) (hs : G.Simple) (S : Finset V) :
    G.out S ≤ Fintype.card V ^ 2 := by
  calc
    G.out S ≤ ∑ _u ∈ S, ∑ _v ∈ Sᶜ, (1 : ℕ) := by
      unfold DiGraph.out DiGraph.arcs
      exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hs u v
    _ = S.card * Sᶜ.card := by simp
    _ ≤ Fintype.card V ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (Finset.card_le_univ _) (Finset.card_le_univ _)

variable [Fintype I]

/-- Generic one-input certificate obstruction, with a valid differing graph obtained by collision.
The predicate is arbitrary. A separate geometric lemma can supply its failure on every nonzero
legal perturbation. -/
theorem certificate_count
    (F : (I → ℤ) → DiGraph V)
    (simple : ∀ z, Legal z → (F z).Simple)
    (coef : Finset V → I → ℤ)
    (affine : ∀ z, Legal z → ∀ S : Finset V,
      ((F z).out S : ℤ) = (F 0).out S + ∑ i, coef S i * z i)
    (P : DiGraph V → Prop) (center : P (F 0))
    (off : ∀ z, Legal z → z ≠ 0 → ¬ P (F z))
    (Q : Finset (Finset V)) (cert : Certifies P (F 0) Q) :
    2 ^ Fintype.card I ≤ (Fintype.card V ^ 2 + 1) ^ Q.card := by
  classical
  let encode (x : I → Fin 2) (S : ↥Q) : Fin (Fintype.card V ^ 2 + 1) :=
    ⟨(F (fun i => (x i).val)).out S,
      Nat.lt_succ_of_le (out_le_sq _ (simple _ (legal_seed x)) S)⟩
  have hinj : Function.Injective encode := by
    intro x y hxy
    by_contra hne
    let z := seedDiff x y
    have hl : Legal z := legal_seedDiff x y
    have hAgree : Agrees (F 0) (F z) Q := by
      intro S hS
      have hCounts :
          (F (fun i => (x i).val)).out S = (F (fun i => (y i).val)).out S := by
        have hh := congrFun hxy (⟨S, hS⟩ : ↥Q)
        exact congrArg Fin.val hh
      have hx := affine _ (legal_seed x) S
      have hy := affine _ (legal_seed y) S
      have hz := affine z hl S
      have hd : (∑ i, coef S i * z i) =
          (∑ i, coef S i * (x i).val) - ∑ i, coef S i * (y i).val := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp [z, seedDiff, mul_sub]
      omega
    exact off z hl (seedDiff_ne_zero hne) ((cert _ (simple _ hl) hAgree).mpr center)
  have hc := Fintype.card_le_of_injective encode hinj
  simpa using hc

/-- Witness form for the simultaneous fixed-source threshold predicate. Both signs may
use different targets. A witness need only beat the center threshold, not minimize
the perturbed graph. -/
theorem fails_meets_of_isolating
    (F : (I → ℤ) → DiGraph V) (r : V) (T : Finset V) (threshold : V → ℕ)
    (witness : ∀ (i : I) (sgn : ℤ), (sgn = 1 ∨ sgn = -1) →
      ∃ (t : V) (S : Finset V), t ∈ T ∧ r ∈ S ∧ t ∉ S ∧
        ∀ z : I → ℤ, Legal z → ((F z).out S : ℤ) = (threshold t : ℤ) + sgn * z i)
    {z : I → ℤ} (legal : Legal z) (hne : z ≠ 0) :
    ¬ Meets r T threshold (F z) := by
  classical
  intro hall
  have hExists : ∃ i, z i ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨i, hi⟩ := hExists
  let sgn : ℤ := if 0 < z i then -1 else 1
  have hs : sgn = 1 ∨ sgn = -1 := by unfold sgn; split <;> simp
  have hneg : sgn * z i < 0 := by
    unfold sgn
    split <;> simp_all; omega
  obtain ⟨t, S, ht, hr, hnot, heq⟩ := witness i sgn hs
  have := hall t ht S hr hnot
  have := heq z legal
  omega

/-- Exact finite bound for any construction that realizes the isolating shores and center lower
bounds. The output is the one-bit predicate of meeting every threshold. -/
theorem terminal_certificate_count
    (F : (I → ℤ) → DiGraph V)
    (simple : ∀ z, Legal z → (F z).Simple) (coef : Finset V → I → ℤ)
    (affine : ∀ z, Legal z → ∀ S : Finset V,
      ((F z).out S : ℤ) = (F 0).out S + ∑ i, coef S i * z i)
    (r : V) (T : Finset V) (threshold : V → ℕ) (center : Meets r T threshold (F 0))
    (witness : ∀ (i : I) (sgn : ℤ), (sgn = 1 ∨ sgn = -1) →
      ∃ (t : V) (S : Finset V), t ∈ T ∧ r ∈ S ∧ t ∉ S ∧
        ∀ z : I → ℤ, Legal z → ((F z).out S : ℤ) = (threshold t : ℤ) + sgn * z i)
    (Q : Finset (Finset V)) (cert : Certifies (Meets r T threshold) (F 0) Q) :
    2 ^ Fintype.card I ≤ (Fintype.card V ^ 2 + 1) ^ Q.card := by
  exact certificate_count F simple coef affine _ center
    (fun _ hl hn => fails_meets_of_isolating F r T threshold witness hl hn) Q cert

end CutQueryComplexity.Cut48.SingleSource
