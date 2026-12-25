
import CutQueryComplexity.Cut48.OneBatch.WeightedTranscript

set_option autoImplicit false

namespace CutQueryComplexity.Cut48.OneBatch.Weighted
open CommunicationComplexity
open scoped Classical
noncomputable section
variable {k q m : ℕ}

abbrev logWidth (k : ℕ) := Nat.clog 2 (16*k+12)
abbrev Alphabet (k : ℕ) := 2^(logWidth k)

/-- Classical randomized one-batch lower bound for returning just one global shore. -/
theorem weighted_global_shore_quadratic
    (μ : FinDist (Fin m)) (query : Fin m → Fin q → Finset (Vertex k))
    (output : Fin m → (Fin q → ℝ) → Finset (Vertex k))
    (herr : ∀ (x : Words k (Alphabet k)) a u, (∑ r, μ.prob r * (if
      IsMinCut (instanceGraph x a u) (output r fun i => (instanceGraph x a u).cut (query r i))
      then 0 else 1)) ≤ 1/3) : (k : ℝ)^2 ≤ 75*q := by
  apply quadratic_of_log_width
  exact weighted_one_batch_transfer
    (fun x a u S => IsMinCut (instanceGraph x a u) S)
    (fun _ _ S => shoreBit S) decode_global_shore μ query output herr

/-- The same bound holds for a single fixed pair and shore-only output. -/
theorem weighted_st_shore_quadratic
    (μ : FinDist (Fin m)) (query : Fin m → Fin q → Finset (Vertex k))
    (output : Fin m → (Fin q → ℝ) → Finset (Vertex k))
    (herr : ∀ (x : Words k (Alphabet k)) a u, (∑ r, μ.prob r * (if
      IsSTMinCut (instanceGraph x a u) (stSource k) (stTarget k)
        (output r fun i => (instanceGraph x a u).cut (query r i))
      then 0 else 1)) ≤ 1/3) : (k : ℝ)^2 ≤ 75*q := by
  apply quadratic_of_log_width
  exact weighted_one_batch_transfer
    (fun x a u S => IsSTMinCut (instanceGraph x a u) (stSource k) (stTarget k) S)
    (fun _ _ S => shoreBit S) decode_st_shore μ query output herr

theorem weighted_global_value_quadratic
    (μ : FinDist (Fin m)) (query : Fin m → Fin q → Finset (Vertex k))
    (output : Fin m → (Fin q → ℝ) → ℝ)
    (herr : ∀ (x : Words k (Alphabet k)) a u, (∑ r, μ.prob r * (if
      output r (fun i => (instanceGraph x a u).cut (query r i)) = mincutValue (instanceGraph x a u)
      then 0 else 1)) ≤ 1/3) : (k : ℝ)^2 ≤ 75*q := by
  apply quadratic_of_log_width
  refine weighted_one_batch_transfer (fun x a u val => val = mincutValue (instanceGraph x a u))
    (fun _ u val => decide (val < 2 * bridge (k:=k) (Alphabet k) u.val)) ?_ μ query output herr
  rintro x a u _ rfl
  simp only [mincutValue_lt_rival]


def IsWeightedSTValue {Q : ℕ} (x : Words k Q) (a : Address k) (u : Fin Q) (val : ℝ) : Prop :=
  ∃ S, IsSTMinCut (instanceGraph x a u) (stSource k) (stTarget k) S ∧
    (instanceGraph x a u).cut S = val

theorem weighted_st_value_quadratic
    (μ : FinDist (Fin m)) (query : Fin m → Fin q → Finset (Vertex k))
    (output : Fin m → (Fin q → ℝ) → ℝ)
    (herr : ∀ (x : Words k (Alphabet k)) a u, (∑ r, μ.prob r * (if
      IsWeightedSTValue x a u (output r fun i => (instanceGraph x a u).cut (query r i))
      then 0 else 1)) ≤ 1/3) : (k : ℝ)^2 ≤ 75*q := by
  apply quadratic_of_log_width
  refine weighted_one_batch_transfer IsWeightedSTValue
    (fun _ u val => decide (val < 2 * bridge (k:=k) (Alphabet k) u.val)) ?_ μ query output herr
  rintro x a u _ ⟨S,hS,rfl⟩
  simp only [st_opt_value x a u S hS, mincutValue_lt_rival]

/-- A convenient translation of the explicit lower bound to vertex count. -/
theorem quadratic_in_vertex_count (hk : 0 < k) (h : (k : ℝ)^2 ≤ 75*q) :
    (Fintype.card (Vertex k) : ℝ)^2 ≤ 58800*q := by
  have hn : (Fintype.card (Vertex k) : ℝ) ≤ 28*(k : ℝ) := by
    rw [card_vertex]
    exact_mod_cast (show 16*k+12 ≤ 28*k by omega)
  calc
    _ ≤ (28*(k : ℝ))^2 := by gcongr
    _ = 784*(k : ℝ)^2 := by ring
    _ ≤ 784*(75*(q : ℝ)) := by gcongr
    _ = _ := by ring

theorem alphabet_le_twice_vertices (k : ℕ) : Alphabet k ≤ 2 * (16*k + 12) := by
  have hpos : 0 < logWidth k := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by simp; omega)
  have hp : 2^(logWidth k - 1) < 16*k+12 :=
    (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega : logWidth k - 1 < logWidth k)
  change 2^(logWidth k) ≤ 2 * (16*k+12)
  rw [show logWidth k = (logWidth k - 1)+1 by omega, pow_succ]
  omega

/-- The concrete lower bound family has only quadratic, hence polynomial, capacities. -/
theorem alphabet_graph_weight_bound (x : Words k (Alphabet k)) (a : Address k)
    (u : Fin (Alphabet k)) (v w : Vertex k) :
    (instanceGraph x a u).w v w ≤ 130 * (Fintype.card (Vertex k) : ℝ)^2 := by
  let n : ℝ := (16*k + 12 : ℕ)
  have hn : 1 ≤ n := by dsimp [n]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hQ : (Alphabet k : ℝ) ≤ 2*n := by
    dsimp [n]
    exact_mod_cast alphabet_le_twice_vertices k
  have hk : (k : ℝ)+1 ≤ n := by dsimp [n]; push_cast; linarith
  have hc : (CliqueSize k : ℝ) ≤ n := by dsimp [n, CliqueSize]; push_cast; linarith
  have hH : heavy k (Alphabet k) ≤ 60*n^2 := by
    have ht : (CliqueSize k : ℝ) + (Alphabet k : ℝ) ≤ 3*n := by linarith
    calc
      _ ≤ 20*n*(3*n) := by unfold heavy; gcongr
      _ = _ := by ring
  rw [card_vertex]
  change _ ≤ 130*n^2
  have hsq : n ≤ n^2 := by nlinarith only [mul_nonneg (show 0 ≤ n by positivity) (sub_nonneg.mpr hn)]
  linarith [instanceGraph_edge_bound x a u v w]

end
end CutQueryComplexity.Cut48.OneBatch.Weighted
