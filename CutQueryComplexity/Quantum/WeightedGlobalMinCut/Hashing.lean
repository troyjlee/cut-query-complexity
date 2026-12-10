import CutQueryComplexity.Quantum.WeightedGlobalMinCut.HashCount
import CutQueryComplexity.StarContraction2022.Quantum.CutProduct

set_option autoImplicit false

/-! # The hashing phase (plan, step 5; proof of Theorem 16 of [QGMC])

One layer is a bipartition `side : Fin n → Bool`: rows `I = {side = false}`, columns
`J = {side = true}` (`cols side`), and the biadjacency matrix `A_ij = G.w i j`. The hashing phase
learns an explicit integer matrix `H₀ ≤ A` on `I × J` whose residual `R = A − H₀` is **spread**:
`k R_ij ≤ 4 d_i` for every row, `d_i = Σ_{j ∈ J} R_ij` (`Spread`).

The program is a randomized product-query tree (`PTree`): every query is one exact product
`productRead G z`, the vector of weights `w(v, z)` for `v ∉ z`; for `z ⊆ J` it gives all the
row sums `Σ_{j ∈ z} A_ij`, `i ∈ I`, at once. A pass (`passTree`) draws `t` uniform hash
functions `Fin n → Fin k`, makes one product per bucket (`t k` products) and one product on `J`,
and updates every active row `i`: with `u_ij` the least residual bucket sum seen for `j`, it
moves `max(0, ⌈u_ij − 2 d_i / k⌉)` into `H₀`, and freezes the row when its new residual sum is
`0` or at least half the old one. `hashPhase` runs `hashPasses n W` passes.

Analysis (`hashPhase_spec`): on the good event of a pass (`GoodHash`: for every active row and
column, some hash keeps the colliding weight at most `2 d_i / k`), the new residual entries lie
in `[0, 2 d_i / k]`, frozen rows are spread, and every row left active has halved its sum
(`passUpdate_inv`). Markov over one hash, independence over the `t` hashes and a union bound
over the `≤ n²` pairs bound the bad event by `n² 2^{-t}` (`mass_not_goodHash_le`), conditionally
on the state reached; `RTree.iterate_failure_le` adds the passes. Initially every row sum is at
most `W n < 2^{hashPasses}`, so after the last pass every active row has sum zero.
-/

namespace CutQueryComplexity.Quantum.WeightedGlobalMinCut

open CutQueryComplexity.Probability CutQueryComplexity.StarContraction2022.Quantum
open scoped ENNReal

noncomputable section

/-- Randomized trees over the exact product oracle. -/
abbrev PTree (n W : ℕ) (O : Type) (q : ℕ) := RTree (Finset (Fin n)) (ProductAnswer n W) O q

/-! ## Layers, residuals and spread -/

section Layer

variable {n W : ℕ}

/-- The columns `J` of a layer. -/
def cols (side : Fin n → Bool) : Finset (Fin n) := Finset.univ.filter fun j => side j = true

theorem mem_cols {side : Fin n → Bool} {j : Fin n} : j ∈ cols side ↔ side j = true := by
  simp [cols]

/-- The residual entry `A_ij − H_ij`. -/
def resid (G : CapacityGraph (Fin n) W) (H : Fin n → Fin n → ℕ) (i j : Fin n) : ℤ :=
  ((G.w i j : ℕ) : ℤ) - H i j

/-- The residual row sum `d_i`. -/
def rowDeg (side : Fin n → Bool) (G : CapacityGraph (Fin n) W) (H : Fin n → Fin n → ℕ)
    (i : Fin n) : ℤ :=
  ∑ j ∈ cols side, resid G H i j

/-- **Spread residual**: on `I × J`, `H ≤ A` and `k R_ij ≤ 4 d_i`. -/
def Spread (side : Fin n → Bool) (k : ℕ) (G : CapacityGraph (Fin n) W)
    (H : Fin n → Fin n → ℕ) : Prop :=
  ∀ i, side i = false → ∀ j, side j = true →
    H i j ≤ (G.w i j : ℕ) ∧ (k : ℤ) * resid G H i j ≤ 4 * rowDeg side G H i

end Layer

/-! ## One pass -/

/-- The state of the hashing phase: the learned matrix and the frozen rows. -/
structure HState (n : ℕ) where
  H : Fin n → Fin n → ℕ
  frozen : Fin n → Bool

section Pass

variable {n W : ℕ} (side : Fin n → Bool) (k t : ℕ)

/-- The columns hashed to bucket `b`. -/
def bucket (h : Fin n → Fin k) (b : Fin k) : Finset (Fin n) :=
  (cols side).filter fun j => h j = b

/-- The index of the bucket product `(s, b)`. -/
def bIdx (s : Fin t) (b : Fin k) : Fin (t * k + 1) := Fin.castSucc (finProdFinEquiv (s, b))

/-- The queries of a pass: one per bucket of every hash, then all of `J`. -/
def passQuery (hs : Fin t → Fin n → Fin k) (idx : Fin (t * k + 1)) : Finset (Fin n) :=
  if h : (idx : ℕ) < t * k then
    bucket side k (hs (finProdFinEquiv.symm ⟨idx, h⟩).1) (finProdFinEquiv.symm ⟨idx, h⟩).2
  else cols side

variable {side k t}

theorem passQuery_bIdx (hs : Fin t → Fin n → Fin k) (s : Fin t) (b : Fin k) :
    passQuery side k t hs (bIdx k t s b) = bucket side k (hs s) b := by
  have hlt : ((bIdx k t s b : Fin (t * k + 1)) : ℕ) < t * k := by
    have hb := b.isLt
    have hs := s.isLt
    simp only [bIdx, Fin.val_castSucc, finProdFinEquiv_apply_val]
    nlinarith
  rw [passQuery, dite_eq_left hlt]
  have : (⟨(bIdx k t s b : ℕ), hlt⟩ : Fin (t * k)) = finProdFinEquiv (s, b) := by
    apply Fin.ext; simp [bIdx]
  rw [this, Equiv.symm_apply_apply]

theorem passQuery_last (hs : Fin t → Fin n → Fin k) :
    passQuery side k t hs (Fin.last _) = cols side := by
  rw [passQuery, dite_eq_right (by simp)]

variable (side k t)
variable (st : HState n) (hs : Fin t → Fin n → Fin k) (ans : Fin (t * k + 1) → ProductAnswer n W)

/-- The residual row sum read from the answers. -/
def dEst (i : Fin n) : ℤ :=
  ((ans (Fin.last _) i : ℕ) : ℤ) - ∑ j ∈ cols side, (st.H i j : ℤ)

/-- The residual sum of the bucket of `j` under hash `s`, read from the answers. -/
def ubEst (s : Fin t) (i j : Fin n) : ℤ :=
  ((ans (bIdx k t s (hs s j)) i : ℕ) : ℤ) - ∑ j' ∈ bucket side k (hs s) (hs s j), (st.H i j' : ℤ)

/-- The least bucket sum seen for `j`. -/
def uEst (i j : Fin n) : ℤ :=
  if ht : 0 < t then
    Finset.univ.inf' ⟨⟨0, ht⟩, Finset.mem_univ _⟩ fun s => ubEst side k t st hs ans s i j
  else 0

/-- The amount moved into `H₀`: `max(0, ⌈u_ij − 2 d_i / k⌉)` on the columns. -/
def delta (i j : Fin n) : ℕ :=
  if side j = true then
    Int.toNat ⌈((uEst side k t st hs ans i j : ℚ) - 2 * (dEst side k t st ans i : ℚ) / k)⌉
  else 0

/-- The new residual row sum, from the capped increments (the residual sum of the stored
row on honest answers, `rowDeg_passUpdate`). -/
def dNew (i : Fin n) : ℤ :=
  dEst side k t st ans i -
    ∑ j ∈ cols side, (((min W (st.H i j + delta side k t st hs ans i j) : ℕ) : ℤ) - st.H i j)

/-- A row being updated: a row of `I` not yet frozen. -/
def IsActive (i : Fin n) : Prop := side i = false ∧ st.frozen i = false

instance (i : Fin n) : Decidable (IsActive side st i) := by
  unfold IsActive; infer_instance

/-- **The update of a pass.** Updated entries are capped at the public bound `W`, so every
stored entry stays in `[0, W]` on every transcript (`passUpdate_le`); on a good pass the cap is
inactive (`passUpdate_inv`). -/
def passUpdate : HState n where
  H i j := if IsActive side st i then min W (st.H i j + delta side k t st hs ans i j)
    else st.H i j
  frozen i := if IsActive side st i then
      decide (dNew side k t st hs ans i = 0 ∨
        dEst side k t st ans i ≤ 2 * dNew side k t st hs ans i)
    else st.frozen i

/-- **One pass**: draw `t` uniform hashes, ask the `t k + 1` products, update. -/
def passTree (st : HState n) : PTree n W (HState n) (t * k + 1) :=
  if hk : 0 < k then
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    RTree.mix ((PMF.uniformOfFintype (Fin t → Fin n → Fin k)).map fun hs =>
      RTree.ofDeterministic
        (batchTree (t * k + 1) (passQuery side k t hs) (passUpdate side k t st hs)))
  else RTree.pure (PMF.pure st)

/-- The number of passes, `⌈log₂(W n + 1)⌉ + 1`. -/
def hashPasses (n W : ℕ) : ℕ := Nat.clog 2 (W * n + 1) + 1

/-- **The hashing phase**: `hashPasses n W` passes from `H₀ = 0`, with worst-case budget
`hashPasses n W · (t k + 1)` product queries (for `k ≥ 1` every run makes exactly that many;
for `k = 0` the passes make no query). -/
def hashPhase (n W : ℕ) (side : Fin n → Bool) (k t : ℕ) :
    PTree n W (Fin n → Fin n → ℕ) (hashPasses n W * (t * k + 1)) :=
  (RTree.iterate (passTree (W := W) side k t) (hashPasses n W)
    ⟨fun _ _ => 0, fun _ => false⟩).map HState.H

end Pass

/-! ## Honest answers -/

section Honest

variable {n W : ℕ} {side : Fin n → Bool} {k t : ℕ} (G : CapacityGraph (Fin n) W)

/-- The honest answers of a pass. -/
def ansG (side : Fin n → Bool) (k t : ℕ) (hs : Fin t → Fin n → Fin k) :
    Fin (t * k + 1) → ProductAnswer n W :=
  fun idx => productRead G (passQuery side k t hs idx)

theorem productRead_cols {z : Finset (Fin n)} (hz : z ⊆ cols side) {i : Fin n}
    (hi : side i = false) : ((productRead G z i : ℕ) : ℤ) = ∑ j ∈ z, ((G.w i j : ℕ) : ℤ) := by
  have hiz : i ∉ z := fun h => by have := mem_cols.mp (hz h); rw [hi] at this; exact absurd this (by simp)
  rw [productRead_val, productNat_of_not_mem G z hiz]
  push_cast; rfl

theorem dEst_honest (st : HState n) (hs : Fin t → Fin n → Fin k) {i : Fin n}
    (hi : side i = false) : dEst side k t st (ansG G side k t hs) i = rowDeg side G st.H i := by
  rw [dEst, ansG, passQuery_last, productRead_cols G subset_rfl hi, rowDeg, ← Finset.sum_sub_distrib]
  rfl

theorem bucket_subset (h : Fin n → Fin k) (b : Fin k) : bucket side k h b ⊆ cols side :=
  Finset.filter_subset _ _

theorem ubEst_honest (st : HState n) (hs : Fin t → Fin n → Fin k) (s : Fin t) {i : Fin n}
    (hi : side i = false) (j : Fin n) :
    ubEst side k t st hs (ansG G side k t hs) s i j =
      ∑ j' ∈ bucket side k (hs s) (hs s j), resid G st.H i j' := by
  rw [ubEst, ansG, passQuery_bIdx, productRead_cols G (bucket_subset _ _) hi,
    ← Finset.sum_sub_distrib]
  rfl

/-- The bucket of `j` holds `R_ij` plus the colliding weight. -/
theorem bucket_sum_eq (H : Fin n → Fin n → ℕ) (h : Fin n → Fin k) {i j : Fin n}
    (hj : j ∈ cols side) :
    ∑ j' ∈ bucket side k h (h j), resid G H i j' = resid G H i j + collide (cols side) (resid G H i) j h := by
  have : bucket side k h (h j) =
      insert j ((cols side).filter fun j' => j' ≠ j ∧ h j' = h j) := by
    ext j'
    simp only [bucket, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hj', hh⟩
      by_cases hjj : j' = j
      · left; exact hjj
      · right; exact ⟨hj', hjj, hh⟩
    · rintro (rfl | ⟨hj', -, hh⟩)
      · exact ⟨hj, rfl⟩
      · exact ⟨hj', hh⟩
  rw [this, Finset.sum_insert (by simp), collide]

end Honest

/-! ## The invariant and one good pass -/

section Inv

variable {n W : ℕ} (side : Fin n → Bool) (k : ℕ) (G : CapacityGraph (Fin n) W)

/-- The rows of a state are spread. -/
def RowSpread (H : Fin n → Fin n → ℕ) (i : Fin n) : Prop :=
  ∀ j, side j = true → (k : ℤ) * resid G H i j ≤ 4 * rowDeg side G H i

/-- **The invariant with `N` passes left**: `H ≤ A`, frozen rows spread, active row sums
below `2^N`. -/
def HInv (N : ℕ) (st : HState n) : Prop :=
  (∀ i j, side i = false → side j = true → st.H i j ≤ (G.w i j : ℕ)) ∧
  (∀ i, side i = false → st.frozen i = true → RowSpread side k G st.H i) ∧
  (∀ i, side i = false → st.frozen i = false → rowDeg side G st.H i < 2 ^ N)

/-- **The good event of a pass**: for every active row and column, some hash keeps the colliding
weight at most `2 d_i / k`. -/
def GoodHash {t : ℕ} (st : HState n) (hs : Fin t → Fin n → Fin k) : Prop :=
  ∀ i, IsActive side st i → ∀ j ∈ cols side,
    ∃ s, (k : ℤ) * collide (cols side) (resid G st.H i) j (hs s) ≤ 2 * rowDeg side G st.H i

variable {side k G}

theorem resid_nonneg {H : Fin n → Fin n → ℕ} {i j : Fin n} (h : H i j ≤ (G.w i j : ℕ)) :
    0 ≤ resid G H i j := by
  unfold resid; omega

/-- A row of nonnegative residuals with sum below one is zero. -/
theorem resid_eq_zero_of_rowDeg {H : Fin n → Fin n → ℕ} {i : Fin n}
    (hle : ∀ j ∈ cols side, 0 ≤ resid G H i j) (hd : rowDeg side G H i ≤ 0) {j : Fin n}
    (hj : j ∈ cols side) : resid G H i j = 0 := by
  have := Finset.single_le_sum hle hj
  unfold rowDeg at hd
  have := hle j hj
  omega

/-- **Final state**: the invariant with no pass left gives a spread residual. -/
theorem spread_of_inv_zero {st : HState n} (h : HInv side k G 0 st) : Spread side k G st.H := by
  obtain ⟨hle, hfr, hact⟩ := h
  intro i hi j hj
  refine ⟨hle i j hi hj, ?_⟩
  cases hfz : st.frozen i
  · have hd := hact i hi hfz
    rw [pow_zero] at hd
    have hnn : ∀ j ∈ cols side, 0 ≤ resid G st.H i j :=
      fun j hj => resid_nonneg (hle i j hi (mem_cols.mp hj))
    rw [resid_eq_zero_of_rowDeg hnn (by omega) (mem_cols.mpr hj)]
    have : 0 ≤ rowDeg side G st.H i := Finset.sum_nonneg hnn
    omega
  · exact hfr i hi hfz j hj

/-- **Initial state**: `H₀ = 0` satisfies the invariant with `hashPasses n W` passes left. -/
theorem inv_init : HInv side k G (hashPasses n W) ⟨fun _ _ => 0, fun _ => false⟩ := by
  refine ⟨fun _ _ _ _ => Nat.zero_le _, fun _ _ h => absurd h (by simp), fun i _ _ => ?_⟩
  have hrow : rowDeg side G (fun _ _ => 0) i ≤ W * n := by
    unfold rowDeg resid
    calc ∑ j ∈ cols side, (((G.w i j : ℕ) : ℤ) - ((0 : ℕ) : ℤ))
        ≤ ∑ _j ∈ cols side, (W : ℤ) := Finset.sum_le_sum fun j _ => by
          have := (G.w i j).isLt
          push_cast; omega
      _ ≤ W * n := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have : (cols side).card ≤ n := (Finset.card_le_univ _).trans (by simp)
          have : ((cols side).card : ℤ) ≤ n := by exact_mod_cast this
          nlinarith
  have hpow : W * n + 1 ≤ 2 ^ Nat.clog 2 (W * n + 1) := Nat.le_pow_clog (by norm_num) _
  have hpow' : (2 : ℤ) ^ Nat.clog 2 (W * n + 1) < 2 ^ hashPasses n W := by
    unfold hashPasses
    exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (by omega)
  have : (W * n : ℤ) + 1 ≤ 2 ^ Nat.clog 2 (W * n + 1) := by exact_mod_cast hpow
  linarith

/-- **The freeze test reads the true residual sum**: on honest answers, for any hashes, the
residual row sum of an updated row is `dNew`. -/
theorem rowDeg_passUpdate {t : ℕ} (st : HState n) (hs : Fin t → Fin n → Fin k) {i : Fin n}
    (hiA : IsActive side st i) :
    rowDeg side G (passUpdate side k t st hs (ansG G side k t hs)).H i =
      dNew side k t st hs (ansG G side k t hs) i := by
  rw [dNew, dEst_honest G st hs hiA.1, rowDeg, rowDeg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : ((passUpdate side k t st hs (ansG G side k t hs)).H i j : ℤ) =
      ((min W (st.H i j + delta side k t st hs (ansG G side k t hs) i j) : ℕ) : ℤ) := by
    simp [passUpdate, hiA]
  unfold resid; rw [this]; ring

/-- The facts about one active row after a good pass. -/
theorem delta_facts {t : ℕ} (hk : 0 < k) {st : HState n} {hs : Fin t → Fin n → Fin k}
    {i : Fin n} (hi : side i = false)
    (hle : ∀ j ∈ cols side, 0 ≤ resid G st.H i j)
    (hgood : ∀ j ∈ cols side,
      ∃ s, (k : ℤ) * collide (cols side) (resid G st.H i) j (hs s) ≤ 2 * rowDeg side G st.H i)
    {j : Fin n} (hj : j ∈ cols side) :
    ((delta side k t st hs (ansG G side k t hs) i j : ℕ) : ℤ) ≤ resid G st.H i j ∧
      (k : ℤ) * (resid G st.H i j - delta side k t st hs (ansG G side k t hs) i j) ≤
        2 * rowDeg side G st.H i := by
  obtain ⟨s₀, hs₀⟩ := hgood j hj
  have ht : 0 < t := Fin.pos s₀
  set R := resid G st.H i j
  set d := rowDeg side G st.H i
  have hub : ∀ s, ubEst side k t st hs (ansG G side k t hs) s i j =
      R + collide (cols side) (resid G st.H i) j (hs s) := fun s => by
    rw [ubEst_honest G st hs s hi, bucket_sum_eq G st.H (hs s) hj]
  set u := uEst side k t st hs (ansG G side k t hs) i j with hu
  have hu_le : (k : ℤ) * u ≤ k * R + 2 * d := by
    have : u ≤ ubEst side k t st hs (ansG G side k t hs) s₀ i j := by
      rw [hu, uEst, dite_eq_left ht]
      exact Finset.inf'_le _ (Finset.mem_univ s₀)
    rw [hub] at this
    nlinarith
  have hu_ge : R ≤ u := by
    rw [hu, uEst, dite_eq_left ht]
    refine Finset.le_inf' _ _ fun s _ => ?_
    rw [hub]
    have := collide_nonneg (k := k) hle j (hs s)
    linarith
  have hd : dEst side k t st (ansG G side k t hs) i = d := dEst_honest G st hs hi
  have hkq : (0 : ℚ) < k := by exact_mod_cast hk
  have hdel : delta side k t st hs (ansG G side k t hs) i j =
      Int.toNat ⌈((u : ℚ) - 2 * (d : ℚ) / k)⌉ := by
    rw [delta, ite_eq_left (mem_cols.mp hj), hd]
  -- `u − 2d/k ≤ R`
  have hq1 : (u : ℚ) - 2 * (d : ℚ) / k ≤ R := by
    have h : ((k * u : ℤ) : ℚ) ≤ ((k * R + 2 * d : ℤ) : ℚ) := by exact_mod_cast hu_le
    push_cast at h
    have h1 : (u : ℚ) ≤ ((k : ℚ) * R + 2 * d) / k := by
      rw [le_div_iff₀ hkq]; linarith
    have e : ((k : ℚ) * R + 2 * d) / k = R + 2 * d / k := by field_simp
    linarith
  have hceil : ⌈((u : ℚ) - 2 * (d : ℚ) / k)⌉ ≤ R := Int.ceil_le.mpr (by exact_mod_cast hq1)
  have hR0 : 0 ≤ R := hle j hj
  refine ⟨?_, ?_⟩
  · rw [hdel]
    rcases le_or_gt ⌈((u : ℚ) - 2 * (d : ℚ) / k)⌉ 0 with h | h
    · rw [Int.toNat_of_nonpos h]; push_cast; exact hR0
    · rw [Int.toNat_of_nonneg h.le]; exact hceil
  · rw [hdel]
    have hge : ((u : ℚ) - 2 * (d : ℚ) / k) ≤ (((Int.toNat ⌈((u : ℚ) - 2 * (d : ℚ) / k)⌉ : ℕ) : ℤ) : ℚ) := by
      refine le_trans (Int.le_ceil _) ?_
      exact_mod_cast Int.self_le_toNat _
    have hR : (R : ℚ) ≤ u := by exact_mod_cast hu_ge
    have key : (k : ℚ) * ((R : ℚ) - (((Int.toNat ⌈((u : ℚ) - 2 * (d : ℚ) / k)⌉ : ℕ) : ℤ) : ℚ)) ≤
        2 * d := by
      have h1 : (R : ℚ) - (((Int.toNat ⌈((u : ℚ) - 2 * (d : ℚ) / k)⌉ : ℕ) : ℤ) : ℚ) ≤
          2 * (d : ℚ) / k := by linarith
      calc (k : ℚ) * ((R : ℚ) - (((Int.toNat ⌈((u : ℚ) - 2 * (d : ℚ) / k)⌉ : ℕ) : ℤ) : ℚ))
          ≤ k * (2 * (d : ℚ) / k) := mul_le_mul_of_nonneg_left h1 hkq.le
        _ = 2 * d := by field_simp
    have : (((k : ℤ) * (R - ((Int.toNat ⌈((u : ℚ) - 2 * (d : ℚ) / k)⌉ : ℕ) : ℤ)) : ℤ) : ℚ) ≤
        ((2 * d : ℤ) : ℚ) := by push_cast; exact key
    exact_mod_cast this

/-- **One good pass preserves the invariant with one pass fewer.** -/
theorem passUpdate_inv {t : ℕ} (hk : 0 < k) {N : ℕ} {st : HState n}
    {hs : Fin t → Fin n → Fin k} (hinv : HInv side k G (N + 1) st)
    (hgood : GoodHash side k G st hs) :
    HInv side k G N (passUpdate side k t st hs (ansG G side k t hs)) := by
  obtain ⟨hle, hfr, hact⟩ := hinv
  set st' := passUpdate side k t st hs (ansG G side k t hs) with hst'
  -- inactive rows keep their row of `H` and their flag
  have hsameH : ∀ i, ¬ IsActive side st i → st'.H i = st.H i := fun i h => by
    funext j; simp [hst', passUpdate, h]
  have hsameF : ∀ i, ¬ IsActive side st i → st'.frozen i = st.frozen i := fun i h => by
    simp [hst', passUpdate, h]
  have hrowSame : ∀ i, ¬ IsActive side st i → rowDeg side G st'.H i = rowDeg side G st.H i ∧
      ∀ j, resid G st'.H i j = resid G st.H i j := fun i h => by
    refine ⟨?_, fun j => ?_⟩
    · unfold rowDeg resid; rw [hsameH i h]
    · unfold resid; rw [hsameH i h]
  -- an active row: the new residual entries are in `[0, 2 d / k]`
  have hactRow : ∀ i, IsActive side st i →
      (∀ j ∈ cols side, 0 ≤ resid G st'.H i j ∧
        (k : ℤ) * resid G st'.H i j ≤ 2 * rowDeg side G st.H i) ∧
      rowDeg side G st'.H i = dNew side k t st hs (ansG G side k t hs) i := by
    intro i hiA
    have hi : side i = false := hiA.1
    have hnn : ∀ j ∈ cols side, 0 ≤ resid G st.H i j :=
      fun j hj => resid_nonneg (hle i j hi (mem_cols.mp hj))
    have hH' : ∀ j ∈ cols side,
        st'.H i j = st.H i j + delta side k t st hs (ansG G side k t hs) i j := fun j hj => by
      have h1 := (delta_facts hk hi hnn (hgood i hiA) hj).1
      have hw := (G.w i j).isLt
      have hcap : st.H i j + delta side k t st hs (ansG G side k t hs) i j ≤ W := by
        unfold resid at h1; omega
      simp only [hst', passUpdate, ite_eq_left hiA]
      exact min_eq_right hcap
    have hres : ∀ j ∈ cols side, resid G st'.H i j =
        resid G st.H i j - delta side k t st hs (ansG G side k t hs) i j := fun j hj => by
      unfold resid; rw [hH' j hj]; push_cast; ring
    refine ⟨fun j hj => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := delta_facts hk hi hnn (hgood i hiA) hj
      rw [hres j hj]
      exact ⟨by linarith, h2⟩
    · exact rowDeg_passUpdate st hs hiA
  refine ⟨fun i j hi hj => ?_, fun i hi hf => ?_, fun i hi hf => ?_⟩
  · -- `H ≤ A`
    by_cases hiA : IsActive side st i
    · have h := ((hactRow i hiA).1 j (mem_cols.mpr hj)).1
      unfold resid at h
      omega
    · rw [hsameH i hiA]; exact hle i j hi hj
  · -- frozen rows are spread
    by_cases hiA : IsActive side st i
    · obtain ⟨hrow, hdeg⟩ := hactRow i hiA
      have hflag : st'.frozen i = decide (dNew side k t st hs (ansG G side k t hs) i = 0 ∨
          dEst side k t st (ansG G side k t hs) i ≤ 2 * dNew side k t st hs (ansG G side k t hs) i) := by
        simp [hst', passUpdate, hiA]
      rw [hflag, decide_eq_true_iff, dEst_honest G st hs hi, ← hdeg] at hf
      intro j hj
      obtain ⟨h0, h2⟩ := hrow j (mem_cols.mpr hj)
      rcases hf with hz | hhalf
      · have hnn' : ∀ j ∈ cols side, 0 ≤ resid G st'.H i j := fun j hj => (hrow j hj).1
        rw [resid_eq_zero_of_rowDeg hnn' hz.le (mem_cols.mpr hj), hz]
        simp
      · linarith
    · intro j hj
      obtain ⟨hd, hr⟩ := hrowSame i hiA
      rw [hr j, hd]
      exact hfr i hi (by rw [← hsameF i hiA]; exact hf) j hj
  · -- active rows halve
    by_cases hiA : IsActive side st i
    · obtain ⟨-, hdeg⟩ := hactRow i hiA
      have hflag : st'.frozen i = decide (dNew side k t st hs (ansG G side k t hs) i = 0 ∨
          dEst side k t st (ansG G side k t hs) i ≤ 2 * dNew side k t st hs (ansG G side k t hs) i) := by
        simp [hst', passUpdate, hiA]
      rw [hflag, decide_eq_false_iff_not, dEst_honest G st hs hi, ← hdeg] at hf
      push Not at hf
      have hold := hact i hi hiA.2
      rw [pow_succ] at hold
      omega
    · obtain ⟨hd, -⟩ := hrowSame i hiA
      rw [hd]
      have hf' : st.frozen i = false := by rw [← hsameF i hiA]; exact hf
      exact absurd ⟨hi, hf'⟩ hiA

/-! ## The probability of a bad pass -/

/-- **A pass is bad with probability at most `n² 2^{-t}`**, from any state with `H ≤ A`. -/
theorem mass_not_goodHash_le {t : ℕ} (hk : 0 < k) [Nonempty (Fin k)] {st : HState n}
    (hle : ∀ i j, side i = false → side j = true → st.H i j ≤ (G.w i j : ℕ)) :
    mass (PMF.uniformOfFintype (Fin t → Fin n → Fin k)) (fun hs => ¬ GoodHash side k G st hs) ≤
      (n ^ 2 : ℝ≥0∞) * (2 ^ t)⁻¹ := by
  classical
  have hsub : ∀ hs : Fin t → Fin n → Fin k, ¬ GoodHash side k G st hs →
      ∃ p ∈ (Finset.univ : Finset (Fin n × Fin n)), (IsActive side st p.1 ∧ p.2 ∈ cols side ∧
        ∀ s, hs s ∈ Finset.univ.filter fun h : Fin n → Fin k =>
          2 * rowDeg side G st.H p.1 < k * collide (cols side) (resid G st.H p.1) p.2 h) := by
    intro hs hbad
    unfold GoodHash at hbad
    push Not at hbad
    obtain ⟨i, hiA, j, hj, hall⟩ := hbad
    exact ⟨(i, j), Finset.mem_univ _, hiA, hj, fun s => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hall s⟩⟩
  calc mass (PMF.uniformOfFintype (Fin t → Fin n → Fin k)) (fun hs => ¬ GoodHash side k G st hs)
      ≤ mass (PMF.uniformOfFintype (Fin t → Fin n → Fin k)) (fun hs =>
          ∃ p ∈ (Finset.univ : Finset (Fin n × Fin n)), (IsActive side st p.1 ∧
            p.2 ∈ cols side ∧ ∀ s, hs s ∈ Finset.univ.filter fun h : Fin n → Fin k =>
              2 * rowDeg side G st.H p.1 < k * collide (cols side) (resid G st.H p.1) p.2 h)) :=
        mass_mono _ hsub
    _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)), mass
          (PMF.uniformOfFintype (Fin t → Fin n → Fin k)) (fun hs => IsActive side st p.1 ∧
            p.2 ∈ cols side ∧ ∀ s, hs s ∈ Finset.univ.filter fun h : Fin n → Fin k =>
              2 * rowDeg side G st.H p.1 < k * collide (cols side) (resid G st.H p.1) p.2 h) :=
        mass_exists_finset_le _ _ _
    _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin n × Fin n)), (2 ^ t : ℝ≥0∞)⁻¹ := by
        refine Finset.sum_le_sum fun p _ => ?_
        by_cases hp : IsActive side st p.1 ∧ p.2 ∈ cols side
        · refine le_trans (mass_mono _ fun hs h => h.2.2) (mass_all_bad_le t _ ?_)
          have hi : side p.1 = false := hp.1.1
          have hnn : ∀ j' ∈ cols side, 0 ≤ resid G st.H p.1 j' :=
            fun j' hj' => resid_nonneg (hle p.1 j' hi (mem_cols.mp hj'))
          have hD : ∑ j' ∈ (cols side).filter (fun j' => j' ≠ p.2), resid G st.H p.1 j' ≤
              rowDeg side G st.H p.1 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun j' hj' _ => hnn j' hj'
          have := two_mul_card_collide_le (k := k) hk hnn p.2 hD
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
          exact this
        · refine le_trans (mass_mono _ (Q := fun _ => False) fun hs h => hp ⟨h.1, h.2.1⟩) ?_
          simp
    _ = (n ^ 2 : ℝ≥0∞) * (2 ^ t)⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-- **One pass breaks the invariant with probability at most `n² 2^{-t}`.** -/
theorem mass_pass_le {t : ℕ} (hk : 0 < k) {N : ℕ} {st : HState n}
    (hinv : HInv side k G (N + 1) st) :
    mass ((passTree (W := W) side k t st).eval (productRead G))
      (fun st' => ¬ HInv side k G N st') ≤ (n ^ 2 : ℝ≥0∞) * (2 ^ t)⁻¹ := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have heval : (passTree (W := W) side k t st).eval (productRead G) =
      (PMF.uniformOfFintype (Fin t → Fin n → Fin k)).map fun hs =>
        passUpdate side k t st hs (ansG G side k t hs) := by
    rw [passTree, dite_eq_left hk, RTree.eval_mix, PMF.bind_map]
    rw [PMF.map]
    congr 1
    funext hs
    simp only [Function.comp, RTree.eval, RTree.run_ofDeterministic, PMF.pure_map]
    congr 1
    exact batchTree_eval _ _ _ _
  rw [heval, mass_map]
  refine le_trans (mass_mono _ fun hs h => ?_) (mass_not_goodHash_le hk hinv.1)
  exact fun hg => h (passUpdate_inv hk hinv hg)

/-! ## Public bounds on every transcript -/

/-- **Stored entries stay in `[0, W]`**, for any hashes and any answers. -/
theorem passUpdate_le {t : ℕ} {st : HState n} (hst : ∀ i j, st.H i j ≤ W)
    (hs : Fin t → Fin n → Fin k) (ans : Fin (t * k + 1) → ProductAnswer n W) (i j : Fin n) :
    (passUpdate side k t st hs ans).H i j ≤ W := by
  simp only [passUpdate]
  split_ifs
  · exact min_le_left _ _
  · exact hst i j

/-- One pass keeps the entries bounded, for every answer function. -/
theorem mass_pass_bounded {t : ℕ} (read : Finset (Fin n) → ProductAnswer n W) {st : HState n}
    (hst : ∀ i j, st.H i j ≤ W) :
    mass ((passTree (W := W) side k t st).eval read) (fun st' => ¬ ∀ i j, st'.H i j ≤ W) = 0 := by
  unfold passTree
  split_ifs with hk
  · have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    rw [RTree.eval_mix, PMF.bind_map]
    rw [mass_bind]
    refine ENNReal.tsum_eq_zero.mpr fun hs => ?_
    have heval : (Function.comp (fun T => RTree.eval T read) fun hs =>
        RTree.ofDeterministic (batchTree (t * k + 1) (passQuery side k t hs)
          (passUpdate side k t st hs))) hs =
        PMF.pure (passUpdate side k t st hs fun idx => read (passQuery side k t hs idx)) := by
      simp only [Function.comp, RTree.eval, RTree.run_ofDeterministic, PMF.pure_map]
      congr 1
      exact batchTree_eval _ _ _ _
    rw [heval, mass_pure, ite_eq_right (not_not.mpr (passUpdate_le hst hs _)), mul_zero]
  · rw [RTree.eval_pure, mass_pure, ite_eq_right (not_not.mpr hst)]

/-- **Every output of the hashing phase has entries in `[0, W]`**, with probability one, for
every answer function (honest or not). -/
theorem hashPhase_bounded (n W k t : ℕ) (side : Fin n → Bool)
    (read : Finset (Fin n) → ProductAnswer n W) :
    mass ((hashPhase n W side k t).eval read) (fun H₀ => ¬ ∀ i j, H₀ i j ≤ W) = 0 := by
  have hiter := RTree.iterate_failure_le (passTree (W := W) side k t) read
    (fun _ (st : HState n) => ∀ i j, st.H i j ≤ W) 0
    (fun N st h => (mass_pass_bounded read h).le) (hashPasses n W)
    ⟨fun _ _ => 0, fun _ => false⟩ (fun _ _ => Nat.zero_le _)
  rw [hashPhase, RTree.eval_map, mass_map]
  exact le_antisymm (by simpa using hiter) (zero_le)

/-- **The hashing phase is correct**: except with probability at most
`hashPasses n W · n² / 2^t`, the learned `H₀` leaves a spread residual. -/
theorem hashPhase_spec (n W k t : ℕ) (side : Fin n → Bool) (hk : 1 ≤ k) (ht : 1 ≤ t)
    (G : CapacityGraph (Fin n) W) :
    mass ((hashPhase n W side k t).eval (productRead G)) (fun H₀ => ¬ Spread side k G H₀) ≤
      (hashPasses n W : ℝ≥0∞) * (n ^ 2 : ℝ≥0∞) / 2 ^ t := by
  have _ := ht
  have hk0 : 0 < k := hk
  have hiter := RTree.iterate_failure_le (passTree (W := W) side k t) (productRead G)
    (HInv side k G) ((n ^ 2 : ℝ≥0∞) * (2 ^ t)⁻¹) (fun N st h => mass_pass_le hk0 h)
    (hashPasses n W) _ inv_init
  rw [hashPhase, RTree.eval_map, mass_map]
  refine le_trans (mass_mono _ fun st h => fun h0 => h (spread_of_inv_zero h0)) ?_
  refine hiter.trans (le_of_eq ?_)
  rw [div_eq_mul_inv, mul_assoc]

end Inv

end

end CutQueryComplexity.Quantum.WeightedGlobalMinCut
