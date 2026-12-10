import CutQueryComplexity.Model.Iterate
import CutQueryComplexity.Probability.FiniteEvents
import Mathlib.Probability.Distributions.Uniform

set_option autoImplicit false

/-! # Counting tools for the hashing phase (plan, step 5)

* `batchTree`: a deterministic tree asking a fixed list of `N` queries and returning a function
  of the answers; exactly `N` queries on every answer function.
* `mass_uniform`: the probability of an event under the uniform distribution on a finite type is
  its proportion.
* `card_eq_hash`: for `j' ≠ j`, exactly `k^{n-1}` of the `k^n` hash functions `Fin n → Fin k`
  send `j'` and `j` to the same bucket.
* `two_mul_card_collide_le`: **Markov over one hash.** For nonnegative weights on the other
  columns with total at most `D`, at most half of the hash functions give the bucket of `j` a
  colliding weight above `2D/k`.
* `card_all_bad`: **independence over `t` hashes.** The number of `t`-tuples of hashes all in a
  set `B` is `|B|^t`.
-/

namespace CutQueryComplexity.Quantum.WeightedGlobalMinCut

open CutQueryComplexity.Probability
open scoped ENNReal

noncomputable section

/-! ## Batches of queries -/

/-- Ask the `N` queries `qs` in order and return `f` of the answers. -/
def batchTree {I A O : Type} : (N : ℕ) → (Fin N → I) → ((Fin N → A) → O) → DTree I A O N
  | 0, _, f => f Fin.elim0
  | N + 1, qs, f => DTree.query (qs 0) fun a =>
      batchTree N (fun i => qs i.succ) fun ans => f (Fin.cons a ans)

theorem batchTree_eval {I A O : Type} : ∀ (N : ℕ) (qs : Fin N → I) (f : (Fin N → A) → O)
    (read : I → A), (batchTree N qs f).eval read = f fun i => read (qs i)
  | 0, qs, f, read => by
      show f Fin.elim0 = f fun i => read (qs i)
      congr 1
      funext i; exact i.elim0
  | N + 1, qs, f, read => by
      rw [batchTree, DTree.eval_query, batchTree_eval N]
      congr 1
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · rfl
      · simp

/-! ## Uniform distributions -/

theorem mass_uniform {α : Type} [Fintype α] [Nonempty α] (P : α → Prop) [DecidablePred P] :
    mass (PMF.uniformOfFintype α) P =
      ((Finset.univ.filter P).card : ℝ≥0∞) / Fintype.card α := by
  rw [mass_eq_tsum, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- A proportion bound gives a probability bound. -/
theorem mass_uniform_le {α : Type} [Fintype α] [Nonempty α] (P : α → Prop) [DecidablePred P]
    {c : ℝ≥0∞} (h : ((Finset.univ.filter P).card : ℝ≥0∞) ≤ c * Fintype.card α) :
    mass (PMF.uniformOfFintype α) P ≤ c := by
  rw [mass_uniform]
  have hpos : (Fintype.card α : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := α)).ne'
  rw [ENNReal.div_le_iff hpos (ENNReal.natCast_ne_top _)]
  exact h

/-! ## Collisions of one hash -/

/-- For `j' ≠ j`, the hash functions sending `j'` and `j` together are in bijection with the
functions on the other columns. -/
theorem card_eq_hash {n k : ℕ} {j j' : Fin n} (hj : j' ≠ j) :
    (Finset.univ.filter fun h : Fin n → Fin k => h j' = h j).card = k ^ (n - 1) := by
  classical
  have hj' : j ≠ j' := Ne.symm hj
  let e : {h : Fin n → Fin k // h j' = h j} ≃ ({w // w ≠ j'} → Fin k) :=
    { toFun := fun h w => h.1 w
      invFun := fun r => ⟨fun w => if hw : w = j' then r ⟨j, hj'⟩ else r ⟨w, hw⟩, by simp [hj']⟩
      left_inv := fun h => by
        apply Subtype.ext
        funext w
        by_cases hw : w = j'
        · subst hw; simp [h.2]
        · simp [hw]
      right_inv := fun r => by
        funext w
        simp [w.2] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

/-- The colliding weight of `j` under the hash `h`. -/
def collide {n k : ℕ} (S : Finset (Fin n)) (w : Fin n → ℤ) (j : Fin n) (h : Fin n → Fin k) :
    ℤ :=
  ∑ j' ∈ S.filter (fun j' => j' ≠ j ∧ h j' = h j), w j'

theorem sum_collide {n k : ℕ} (S : Finset (Fin n)) (w : Fin n → ℤ) (j : Fin n) :
    ∑ h : Fin n → Fin k, collide S w j h =
      (∑ j' ∈ S.filter (fun j' => j' ≠ j), w j') * k ^ (n - 1) := by
  classical
  simp only [collide, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j' _ => ?_
  by_cases hj : j' ≠ j
  · have hc : ∀ h : Fin n → Fin k,
        (if j' ≠ j ∧ h j' = h j then w j' else 0) = if h j' = h j then w j' else 0 :=
      fun h => by simp [hj]
    rw [Finset.sum_congr rfl fun h _ => hc h, ← Finset.sum_filter, Finset.sum_const,
      card_eq_hash hj, nsmul_eq_mul, ite_eq_left hj, mul_comm]
    push_cast; ring
  · simp [hj]

theorem collide_nonneg {n k : ℕ} {S : Finset (Fin n)} {w : Fin n → ℤ}
    (hw : ∀ j' ∈ S, 0 ≤ w j') (j : Fin n) (h : Fin n → Fin k) : 0 ≤ collide S w j h :=
  Finset.sum_nonneg fun j' hj' => hw j' (Finset.mem_filter.mp hj').1

theorem collide_le {n k : ℕ} {S : Finset (Fin n)} {w : Fin n → ℤ}
    (hw : ∀ j' ∈ S, 0 ≤ w j') (j : Fin n) (h : Fin n → Fin k) :
    collide S w j h ≤ ∑ j' ∈ S.filter (fun j' => j' ≠ j), w j' :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun j' hj' => by
      rw [Finset.mem_filter] at hj' ⊢
      exact ⟨hj'.1, hj'.2.1⟩)
    (fun j' hj' _ => hw j' (Finset.mem_filter.mp hj').1)

/-- **Markov over one hash**: at most half of the hash functions give `j` a colliding weight
above `2D/k`. -/
theorem two_mul_card_collide_le {n k : ℕ} (hk : 1 ≤ k) {S : Finset (Fin n)} {w : Fin n → ℤ}
    (hw : ∀ j' ∈ S, 0 ≤ w j') (j : Fin n) {D : ℤ}
    (hD : ∑ j' ∈ S.filter (fun j' => j' ≠ j), w j' ≤ D) :
    2 * (Finset.univ.filter fun h : Fin n → Fin k => 2 * D < k * collide S w j h).card ≤
      k ^ n := by
  classical
  set B := Finset.univ.filter fun h : Fin n → Fin k => 2 * D < k * collide S w j h
  by_cases hB : B = ∅
  · rw [hB]; simp
  obtain ⟨h₀, hh₀⟩ := Finset.nonempty_iff_ne_empty.mpr hB
  have hDpos : 0 < D := by
    have h1 := (Finset.mem_filter.mp hh₀).2
    have h2 := collide_le (k := k) hw j h₀
    have h3 : (k : ℤ) * collide S w j h₀ ≤ k * D :=
      mul_le_mul_of_nonneg_left (h2.trans hD) (by positivity)
    have h4 := collide_nonneg (k := k) hw j h₀
    by_contra hD0
    push Not at hD0
    have h5 : (k : ℤ) * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hD0
    linarith
  -- the bad hashes carry more than `2D/k` each; all hashes together carry `≤ D k^{n-1}`
  have hsum : (B.card : ℤ) * (2 * D) ≤ ∑ h : Fin n → Fin k, (k : ℤ) * collide S w j h := by
    calc (B.card : ℤ) * (2 * D) = ∑ _h ∈ B, 2 * D := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ h ∈ B, (k : ℤ) * collide S w j h :=
          Finset.sum_le_sum fun h hh => (Finset.mem_filter.mp hh).2.le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun h _ _ =>
          mul_nonneg (by positivity) (collide_nonneg hw j h)
  rw [← Finset.mul_sum, sum_collide] at hsum
  have hn : 1 ≤ n := Fin.pos j
  have hkn : (k : ℤ) * k ^ (n - 1) = k ^ n := by
    rw [← pow_succ']; congr 1; omega
  have h4 : (k : ℤ) * ((∑ j' ∈ S.filter (fun j' => j' ≠ j), w j') * k ^ (n - 1)) ≤
      D * k ^ n := by
    rw [← hkn]
    have : (0 : ℤ) ≤ k * k ^ (n - 1) := by positivity
    nlinarith
  have h5 : (B.card : ℤ) * (2 * D) ≤ D * k ^ n := hsum.trans h4
  have h6 : 2 * (B.card : ℤ) ≤ k ^ n := by nlinarith
  exact_mod_cast h6

/-! ## Independence over several hashes -/

/-- The `t`-tuples of hash functions that are all bad. -/
theorem card_all_bad {α : Type} [Fintype α] [DecidableEq α] (t : ℕ) (B : Finset α) :
    (Finset.univ.filter fun hs : Fin t → α => ∀ s, hs s ∈ B).card = B.card ^ t := by
  classical
  have : (Finset.univ.filter fun hs : Fin t → α => ∀ s, hs s ∈ B) =
      Fintype.piFinset fun _ => B := by
    ext hs; simp
  rw [this, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **One pair fails with probability at most `2^{-t}`** when each hash is bad for at most half
of the hash functions. -/
theorem mass_all_bad_le {α : Type} [Fintype α] [Nonempty α] [DecidableEq α] (t : ℕ)
    (B : Finset α) (hB : 2 * B.card ≤ Fintype.card α) :
    mass (PMF.uniformOfFintype (Fin t → α)) (fun hs => ∀ s, hs s ∈ B) ≤ (2 ^ t)⁻¹ := by
  classical
  apply mass_uniform_le
  rw [card_all_bad, Fintype.card_fun, Fintype.card_fin]
  push_cast
  have h : (B.card : ℝ≥0∞) ^ t * 2 ^ t ≤ (Fintype.card α : ℝ≥0∞) ^ t := by
    have : ((B.card ^ t * 2 ^ t : ℕ) : ℝ≥0∞) ≤ ((Fintype.card α ^ t : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (by rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) t)
    push_cast at this
    exact this
  calc (B.card : ℝ≥0∞) ^ t = (B.card : ℝ≥0∞) ^ t * 2 ^ t * (2 ^ t)⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by simp), mul_one]
    _ ≤ (Fintype.card α : ℝ≥0∞) ^ t * (2 ^ t)⁻¹ := by gcongr
    _ = (2 ^ t)⁻¹ * (Fintype.card α : ℝ≥0∞) ^ t := by ring

end

end CutQueryComplexity.Quantum.WeightedGlobalMinCut
