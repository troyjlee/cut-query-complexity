import CutQueryComplexity.MaxCutLowerBound.Incidence

/-! # Choosing the hidden signs (manuscript Lemma 3)

Fix `n ≥ 1`, `k ≥ 1`, `ε > 0`, a family `F` of at most `4^k / 8` coordinates, and for each
`e ∈ F` a real row `c e` with `∑_a (c e a)² ≤ (ε / (8k))²`. There are signs `z : Fin n → Bool`
such that

* `(∑ᵢ σ(zᵢ))² ≤ 4n`, and
* `|∑_a c e a · σ(z_{a₁}) σ(z_{a₂})| ≤ ε / 2` for every `e ∈ F`

(`exists_good_signs`). For each `e` the even-moment inequality bounds the `2k`-th moment of the
chaos by `2ⁿ ((2k-1)² (ε/(8k))²)^k ≤ 2ⁿ (ε/4)^(2k)`; counting Markov then allows at most
`2ⁿ / 4^k` bad sign vectors, at most `2ⁿ / 8` over all of `F`. The second moment `2ⁿ n` of the
sign sum allows at most `2ⁿ / 4` unbalanced vectors. Some sign vector is good for both.

In the application `k = L(n)`, so `4^k ≥ (2n)² ≥ 8 |Edge n|`, and the exponent `p = 2k` and
threshold `τ = (ε / (4p))²` are those of the manuscript.
-/

set_option autoImplicit false

namespace CutQueryComplexity.MaxCutLowerBound

open Finset

/-- Counting Markov inequality. -/
theorem card_filter_lt_mul_le {α : Type*} [Fintype α] (g : α → ℝ) (hg : ∀ x, 0 ≤ g x)
    (t : ℝ) : ((univ.filter fun x => t < g x).card : ℝ) * t ≤ ∑ x, g x := by
  calc ((univ.filter fun x => t < g x).card : ℝ) * t
      = ∑ x ∈ univ.filter (fun x => t < g x), t := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ univ.filter (fun x => t < g x), g x :=
        sum_le_sum fun x hx => (mem_filter.mp hx).2.le
    _ ≤ ∑ x, g x := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => hg x

/-- The degree-two chaos `∑_a c_a σ(z_{a₁}) σ(z_{a₂})` over unordered pairs. -/
def pairChaos {n : ℕ} (c : Edge n → ℝ) (z : Fin n → Bool) : ℝ :=
  ∑ a : Edge n, c a * (sgn (z a.1.1) * sgn (z a.1.2))

/-- The even moment of a pair chaos. -/
theorem sum_pairChaos_pow_le {n k : ℕ} (hk : 1 ≤ k) (c : Edge n → ℝ) :
    ∑ z : Fin n → Bool, pairChaos c z ^ (2 * k) ≤
      (2 : ℝ) ^ n * ((2 * k - 1) ^ 2 * ∑ a, c a ^ 2) ^ k := by
  set d : Fin n → Fin n → ℝ := fun i j => if h : i < j then c ⟨(i, j), h⟩ else 0
  have h1 : ∀ z : Fin n → Bool, pairChaos c z =
      ∑ i, ∑ j, if i < j then d i j * (sgn (z i) * sgn (z j)) else 0 := by
    intro z
    unfold pairChaos
    rw [← sum_edge (fun i j => d i j * (sgn (z i) * sgn (z j)))]
    refine sum_congr rfl fun a _ => ?_
    simp [d, a.2]
  have h2 : ∑ a, c a ^ 2 = ∑ i, ∑ j, if i < j then d i j ^ 2 else 0 := by
    rw [← sum_edge (fun i j => d i j ^ 2)]
    refine sum_congr rfl fun a _ => ?_
    simp [d, a.2]
  simp only [h1, h2]
  exact sum_chaos_pow_le hk n d

/-- **Manuscript Lemma 3.** Signs that are balanced and keep every listed low-mass chaos
below `ε / 2`. -/
theorem exists_good_signs {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (F : Finset (Edge n))
    (hF : 8 * (F.card : ℝ) ≤ 4 ^ k) (c : Edge n → Edge n → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hc : ∀ e ∈ F, ∑ a, c e a ^ 2 ≤ (ε / (8 * k)) ^ 2) :
    ∃ z : Fin n → Bool, (∑ i, sgn (z i)) ^ 2 ≤ 4 * n ∧
      ∀ e ∈ F, |pairChaos (c e) z| ≤ ε / 2 := by
  classical
  have hk0 : 2 * k ≠ 0 := by omega
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set q : ℝ := (ε / 2) ^ (2 * k)
  set A : ℝ := (ε / 4) ^ 2
  have hA : 0 < A := by positivity
  have hqA : q = A ^ k * 4 ^ k := by
    simp only [q, A]
    rw [pow_mul, ← mul_pow]
    congr 1
    ring
  set bad : Edge n → Finset (Fin n → Bool) :=
    fun e => univ.filter fun z => q < pairChaos (c e) z ^ (2 * k)
  set unbal : Finset (Fin n → Bool) :=
    univ.filter fun z => 4 * (n : ℝ) < (∑ i, sgn (z i)) ^ 2
  -- Each listed chaos has at most `2ⁿ / 4^k` bad sign vectors.
  have hbad : ∀ e ∈ F, ((bad e).card : ℝ) * 4 ^ k ≤ 2 ^ n := by
    intro e he
    have hm := card_filter_lt_mul_le (fun z => pairChaos (c e) z ^ (2 * k))
      (fun z => (even_two_mul k).pow_nonneg _) q
    have hcoef : (2 * (k : ℝ) - 1) ^ 2 * ∑ a, c e a ^ 2 ≤ A := by
      have h0 : 0 ≤ 2 * (k : ℝ) - 1 := by linarith
      have h1 : (2 * (k : ℝ) - 1) ^ 2 * ∑ a, c e a ^ 2 ≤
          (2 * (k : ℝ) - 1) ^ 2 * (ε / (8 * k)) ^ 2 :=
        mul_le_mul_of_nonneg_left (hc e he) (by positivity)
      have h2 : (2 * (k : ℝ) - 1) ^ 2 * (ε / (8 * k)) ^ 2 = ((2 * k - 1) * ε / (8 * k)) ^ 2 := by
        ring
      have h3 : (2 * (k : ℝ) - 1) * ε / (8 * k) ≤ ε / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have h4 : 0 ≤ (2 * (k : ℝ) - 1) * ε / (8 * k) := by positivity
      calc (2 * (k : ℝ) - 1) ^ 2 * ∑ a, c e a ^ 2 ≤ ((2 * k - 1) * ε / (8 * k)) ^ 2 := h1.trans h2.le
        _ ≤ A := pow_le_pow_left₀ h4 h3 2
    have hmom : ∑ z : Fin n → Bool, pairChaos (c e) z ^ (2 * k) ≤ 2 ^ n * A ^ k :=
      (sum_pairChaos_pow_le hk (c e)).trans (by gcongr)
    have h := hm.trans hmom
    rw [hqA] at h
    have hAk : 0 < A ^ k := pow_pos hA k
    nlinarith
  -- At most `2ⁿ / 4` unbalanced sign vectors.
  have hunbal : (unbal.card : ℝ) * 4 ≤ 2 ^ n := by
    have hm := card_filter_lt_mul_le (fun z : Fin n → Bool => (∑ i, sgn (z i)) ^ 2)
      (fun z => sq_nonneg _) (4 * n)
    have h := hm.trans (sum_sign_sum_sq_le n)
    nlinarith
  -- Together fewer than `2ⁿ` vectors are excluded.
  have hsum : (∑ e ∈ F, ((bad e).card : ℝ)) * 8 ≤ 2 ^ n := by
    have h1 : ∑ e ∈ F, ((bad e).card : ℝ) ≤ ∑ _e ∈ F, (2 : ℝ) ^ n / 4 ^ k :=
      sum_le_sum fun e he => by
        rw [le_div_iff₀ (by positivity)]; exact hbad e he
    rw [sum_const, nsmul_eq_mul] at h1
    have h4 : (0 : ℝ) < 4 ^ k := by positivity
    calc (∑ e ∈ F, ((bad e).card : ℝ)) * 8 ≤ (F.card : ℝ) * (2 ^ n / 4 ^ k) * 8 := by
          gcongr
      _ = (8 * F.card) * 2 ^ n / 4 ^ k := by ring
      _ ≤ 4 ^ k * 2 ^ n / 4 ^ k := by gcongr
      _ = 2 ^ n := by field_simp
  have hlt : (unbal ∪ F.biUnion bad).card < (univ : Finset (Fin n → Bool)).card := by
    have hc1 : ((unbal ∪ F.biUnion bad).card : ℝ) ≤ unbal.card + ∑ e ∈ F, ((bad e).card : ℝ) := by
      have h1 := card_union_le unbal (F.biUnion bad)
      have h2 : (F.biUnion bad).card ≤ ∑ e ∈ F, (bad e).card := card_biUnion_le
      have h3 : ((unbal ∪ F.biUnion bad).card : ℝ) ≤ unbal.card + ((F.biUnion bad).card : ℝ) := by
        exact_mod_cast h1
      have h4 : ((F.biUnion bad).card : ℝ) ≤ ∑ e ∈ F, ((bad e).card : ℝ) := by exact_mod_cast h2
      linarith
    have huniv : ((univ : Finset (Fin n → Bool)).card : ℝ) = 2 ^ n := by simp
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have : ((unbal ∪ F.biUnion bad).card : ℝ) < (univ : Finset (Fin n → Bool)).card := by
      rw [huniv]; linarith
    exact_mod_cast this
  obtain ⟨z, -, hz⟩ := exists_mem_notMem_of_card_lt_card hlt
  rw [mem_union, not_or, mem_biUnion, not_exists] at hz
  refine ⟨z, ?_, fun e he => ?_⟩
  · have := hz.1
    simp only [unbal, mem_filter, mem_univ, true_and, not_lt] at this
    exact this
  · have h := hz.2 e
    simp only [bad, mem_filter, mem_univ, true_and, not_and, not_lt] at h
    have h' := h he
    have hev : Even (2 * k) := even_two_mul k
    rw [← hev.pow_abs] at h'
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) hk0).mp h'

end CutQueryComplexity.MaxCutLowerBound
