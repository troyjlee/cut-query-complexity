import CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower.HardFamily

set_option autoImplicit false

/-! # The regular hard family

Write `N = 4m + r` with `m = 2k`, `k = ⌊N/8⌋` and `0 ≤ r ≤ 7`. The first `4m` vertices form `m`
groups `X, Y, Z, W`, numbered `0, 1, 2, 3`; the other `r` are extra. Let `d = 8 h` be the smallest
multiple of eight that is at least `2m + 12`, and `D = (d - 2m) / 2`, which is `6` or `8`.

* Inside a group: the cycle `X, Y, W, Z, X`. A **switch** deletes `XY, XZ` and adds `YZ`, which
  lowers the degree of `X` by two and changes no other degree.
* The groups split into two halves of `k` positions. A group at position `a` of the first half is
  **protected** against the groups at the positions `a, a + 1, …, a + D - 1` (mod `k`) of the second
  half: `D` edge-disjoint perfect matchings of the groups. A protected pair carries `K_{4,4}`.
* An unprotected pair `i < j` carries a block of the input: a Boolean `4 × 4` matrix with all row
  and column sums two (`Block`). The inputs `Noise k` are all choices of these blocks.
* Padding: the extra vertex `x` is joined to the eight vertices at each of the `h` consecutive
  positions `x h, …, x h + h - 1` (mod `k`). A position is taken `cnt` times, at most four; that
  many edge-disjoint perfect matchings are deleted from the protected `K_{4,4}` between the two
  groups at that position.

Every vertex has degree `d`, except that the root `X` of a switched group has degree `d - 2`
(`zgraph_degree_old`, `zgraph_degree_extra`, in `Graph.lean`). For `k ≥ 34` every proper cut is at least the minimum degree, and only singleton
cuts and their complements attain it (`hardInput_mincutValue`, `hardInput_isMinCut_singleton`).
`hardGraph_cut` is the cut as a function of the blocks and the switches (`MinCut.lean`).
-/

open CutQueryComplexity QuantumQueryComplexity

namespace CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower.ZeroError

noncomputable section

/-! ### Blocks -/

/-- The `0/1` value of a Boolean. -/
def b2z (b : Bool) : ℤ := if b = true then 1 else 0

@[simp] theorem b2z_true : b2z true = 1 := rfl
@[simp] theorem b2z_false : b2z false = 0 := rfl

/-- The margin-two condition on a Boolean `4 × 4` matrix. -/
def MarginTwo (M : Fin 4 → Fin 4 → Bool) : Prop :=
  (∀ p, ∑ q, b2z (M p q) = 2) ∧ ∀ q, ∑ p, b2z (M p q) = 2

instance (M : Fin 4 → Fin 4 → Bool) : Decidable (MarginTwo M) := by
  unfold MarginTwo
  infer_instance

/-- **The blocks**: Boolean `4 × 4` matrices with all row and column sums two. -/
abbrev Block := {M : Fin 4 → Fin 4 → Bool // MarginTwo M}

/-- The distinguished block `B₀ = P₀ + Q`. -/
def B₀ : Block := ⟨![![true, false, false, true], ![false, true, true, false],
  ![false, true, true, false], ![true, false, false, true]], by decide⟩

/-- The distinguished block `B₊ = P₊ + Q`. -/
def Bp : Block := ⟨![![false, true, false, true], ![false, true, true, false],
  ![true, false, true, false], ![true, false, false, true]], by decide⟩

/-- The distinguished block `B₋ = P₋ + Q`. -/
def Bm : Block := ⟨![![false, false, true, true], ![true, true, false, false],
  ![false, true, true, false], ![true, false, false, true]], by decide⟩

theorem Bp_ne : Bp ≠ B₀ := by decide
theorem Bm_ne : Bm ≠ B₀ := by decide
theorem Bp_ne_Bm : Bp ≠ Bm := by decide

/-- The cycle `X, Y, W, Z, X`, or, after a switch, the triangle `Y, Z, W`. -/
def inner (s : Bool) : Fin 4 → Fin 4 → Bool :=
  if s = true then ![![false, false, false, false], ![false, false, true, true],
    ![false, true, false, true], ![false, true, true, false]]
  else ![![false, true, true, false], ![true, false, false, true],
    ![true, false, false, true], ![false, true, true, false]]

theorem inner_symm (s : Bool) (p q : Fin 4) : inner s p q = inner s q p := by
  revert s p q
  decide

theorem inner_self (s : Bool) (p : Fin 4) : inner s p p = false := by
  revert s p
  decide

theorem inner_sum (s : Bool) (p : Fin 4) :
    ∑ q, b2z (inner s p q) = 2 - (if s = true ∧ p = 0 then 2 else 0) := by
  revert s p
  decide

/-- The matrix of a `K_{4,4}` with `c` edge-disjoint perfect matchings deleted. -/
def cutMatch (c : ℕ) (p q : Fin 4) : Bool := decide (c ≤ (q - p).val)

theorem cutMatch_row (c : ℕ) (hc : c ≤ 4) (p : Fin 4) : ∑ q, b2z (cutMatch c p q) = 4 - c := by
  interval_cases c <;> revert p <;> decide

theorem cutMatch_col (c : ℕ) (hc : c ≤ 4) (q : Fin 4) : ∑ p, b2z (cutMatch c p q) = 4 - c := by
  interval_cases c <;> revert q <;> decide

/-! ### Cyclic positions -/

/-- The cyclic distance from `a` to `b` in `Fin k`. -/
def cdiff {k : ℕ} (a b : Fin k) : ℕ := (b.val + (k - a.val)) % k

theorem cdiff_lt {k : ℕ} (a b : Fin k) : cdiff a b < k := Nat.mod_lt _ (Fin.pos a)

theorem cdiff_self {k : ℕ} (a : Fin k) : cdiff a a = 0 := by
  have := a.isLt
  rw [cdiff, show a.val + (k - a.val) = k by omega, Nat.mod_self]

theorem cdiff_eq_zero {k : ℕ} {a b : Fin k} : cdiff a b = 0 ↔ a = b := by
  refine ⟨fun h => ?_, fun h => by rw [h]; exact cdiff_self b⟩
  have ha := a.isLt
  have hb := b.isLt
  apply Fin.ext
  rw [cdiff] at h
  by_cases hab : a.val ≤ b.val
  · rw [show b.val + (k - a.val) = (b.val - a.val) + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at h
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at h
    omega

theorem cdiff_injective_right {k : ℕ} (a : Fin k) :
    Function.Injective fun b : Fin k => (⟨cdiff a b, cdiff_lt a b⟩ : Fin k) := by
  intro b b' h
  have h' : cdiff a b = cdiff a b' := congrArg Fin.val h
  have ha := a.isLt
  have hb := b.isLt
  have hb' := b'.isLt
  apply Fin.ext
  have e : b.val + (k - a.val) ≡ b'.val + (k - a.val) [MOD k] := h'
  have e' := Nat.ModEq.add_right_cancel' (k - a.val) e
  exact Nat.ModEq.eq_of_lt_of_lt e' hb hb'

theorem cdiff_injective_left {k : ℕ} (b : Fin k) :
    Function.Injective fun a : Fin k => (⟨cdiff a b, cdiff_lt a b⟩ : Fin k) := by
  intro a a' h
  have h' : cdiff a b = cdiff a' b := congrArg Fin.val h
  have ha := a.isLt
  have ha' := a'.isLt
  apply Fin.ext
  have e : b.val + (k - a.val) ≡ b.val + (k - a'.val) [MOD k] := h'
  have e' := Nat.ModEq.add_left_cancel' b.val e
  have e₂ : (k - a.val) + (a.val + a'.val) ≡ (k - a'.val) + (a.val + a'.val) [MOD k] :=
    e'.add_right _
  rw [show (k - a.val) + (a.val + a'.val) = a'.val + k by omega,
    show (k - a'.val) + (a.val + a'.val) = a.val + k by omega] at e₂
  have e₃ : a'.val ≡ a.val [MOD k] := Nat.ModEq.add_right_cancel' k e₂
  exact (Nat.ModEq.eq_of_lt_of_lt e₃ ha' ha).symm

/-- The number of residues below `D`. -/
theorem card_val_lt {k D : ℕ} (hD : D ≤ k) :
    (Finset.univ.filter fun x : Fin k => x.val < D).card = D := by
  have h := Fin.card_filter_val_lt (n := k) (m := D)
  rw [h]
  exact min_eq_right hD

theorem card_cdiff_right {k D : ℕ} (hD : D ≤ k) (a : Fin k) :
    (Finset.univ.filter fun b : Fin k => cdiff a b < D).card = D := by
  have hbij := (Finite.injective_iff_bijective).mp (cdiff_injective_right a)
  refine (Finset.card_bij (fun b _ => ⟨cdiff a b, cdiff_lt a b⟩) (fun b hb => by simpa using hb)
    (fun b _ b' _ h => cdiff_injective_right a h) (fun x hx => ?_)).trans (card_val_lt hD)
  obtain ⟨b, hb⟩ := hbij.2 x
  refine ⟨b, ?_, hb⟩
  rw [← hb] at hx
  simpa using hx

theorem card_cdiff_left {k D : ℕ} (hD : D ≤ k) (b : Fin k) :
    (Finset.univ.filter fun a : Fin k => cdiff a b < D).card = D := by
  have hbij := (Finite.injective_iff_bijective).mp (cdiff_injective_left b)
  refine (Finset.card_bij (fun a _ => ⟨cdiff a b, cdiff_lt a b⟩) (fun a ha => by simpa using ha)
    (fun a _ a' _ h => cdiff_injective_left b h) (fun x hx => ?_)).trans (card_val_lt hD)
  obtain ⟨a, ha⟩ := hbij.2 x
  refine ⟨a, ?_, ha⟩
  rw [← ha] at hx
  simpa using hx

/-! ### The parameters -/

/-- The number of positions taken by an extra vertex. -/
def hP (k : ℕ) : ℕ := (4 * k + 19) / 8

/-- The degree: the smallest multiple of eight that is at least `4k + 12 = 2m + 12`. -/
def dP (k : ℕ) : ℕ := 8 * hP k

/-- The number of protected matchings. -/
def DP (k : ℕ) : ℕ := (dP k - 4 * k) / 2

theorem dP_eq (k : ℕ) : dP k = 4 * k + 2 * DP k := by
  unfold dP DP dP hP
  omega

theorem le_dP (k : ℕ) : 4 * k + 12 ≤ dP k := by
  unfold dP hP
  omega

theorem DP_le (k : ℕ) : DP k ≤ 9 := by
  unfold DP dP hP
  omega

theorem hP_le {k : ℕ} (hk : 34 ≤ k) : hP k ≤ k := by
  unfold hP
  omega

/-! ### Groups, protected pairs and padding -/

section Groups

variable {k : ℕ}

/-- The half of a group. -/
def side (i : Fin (2 * k)) : Fin 2 := (finProdFinEquiv.symm i).1

/-- The position of a group in its half. -/
def pos (i : Fin (2 * k)) : Fin k := (finProdFinEquiv.symm i).2

theorem side_pos_val (i : Fin (2 * k)) : i.val = (pos i).val + k * (side i).val := by
  have h := finProdFinEquiv.apply_symm_apply i
  have h' := congrArg Fin.val h
  rw [finProdFinEquiv_apply_val] at h'
  exact h'.symm

/-- The pair `(i, j)` is protected: `i` is in the first half, `j` in the second, and `j` is one of
the `D` positions starting at that of `i`. -/
def prot (i j : Fin (2 * k)) : Prop := side i = 0 ∧ side j = 1 ∧ cdiff (pos i) (pos j) < DP k

instance (i j : Fin (2 * k)) : Decidable (prot i j) := by
  unfold prot
  infer_instance

theorem prot_lt {i j : Fin (2 * k)} (h : prot i j) : i < j := by
  obtain ⟨h₁, h₂, -⟩ := h
  have hi := side_pos_val i
  have hj := side_pos_val j
  rw [h₁] at hi
  rw [h₂] at hj
  have := (pos i).isLt
  rw [Fin.lt_def]
  simp only [Fin.val_zero, Fin.val_one, mul_zero, mul_one] at hi hj
  omega

/-- The unprotected pairs. -/
abbrev UPairs (k : ℕ) := {p : Fin (2 * k) × Fin (2 * k) // p.1 < p.2 ∧ ¬ prot p.1 p.2}

/-- **The random part of an input**: a block on every unprotected pair. -/
abbrev Noise (k : ℕ) := UPairs k → Block

instance : Nonempty (Noise k) := ⟨fun _ => B₀⟩

variable {r : ℕ}

/-- The extra vertex `x` takes the position `a`. -/
def alloc (x : Fin r) (a : Fin k) : Bool :=
  decide (cdiff ⟨(x.val * hP k) % k, Nat.mod_lt _ (Fin.pos a)⟩ a < hP k)

/-- The number of extra vertices that take a position. -/
def cnt (r : ℕ) (a : Fin k) : ℕ := (Finset.univ.filter fun x : Fin r => alloc x a = true).card

theorem sum_alloc (hk : 34 ≤ k) (x : Fin r) : ∑ a : Fin k, b2z (alloc x a) = hP k := by
  have hpos : 0 < k := by omega
  have h := card_cdiff_right (hP_le hk) (⟨(x.val * hP k) % k, Nat.mod_lt _ hpos⟩ : Fin k)
  have e : ∀ a : Fin k, b2z (alloc x a) =
      if cdiff (⟨(x.val * hP k) % k, Nat.mod_lt _ hpos⟩ : Fin k) a < hP k then 1 else 0 := by
    intro a
    simp [b2z, alloc]
  simp only [e]
  rw [Finset.sum_boole, h]

theorem sum_alloc_extra (a : Fin k) : ∑ x : Fin r, b2z (alloc x a) = cnt r a := by
  simp only [b2z, cnt]
  rw [Finset.sum_boole]

/-- **A position is taken at most four times.** -/
theorem cnt_le (hk : 34 ≤ k) (hr : r ≤ 7) (a : Fin k) : cnt r a ≤ 4 := by
  have hpos : 0 < k := by omega
  have hh : 0 < hP k := by unfold hP; omega
  -- the integer taken by `x` in the residue class of `a`
  set y : Fin r → ℕ := fun x =>
    x.val * hP k + cdiff (⟨(x.val * hP k) % k, Nat.mod_lt _ hpos⟩ : Fin k) a with hy
  have hmod : ∀ x, y x % k = a.val := by
    intro x
    have ha := a.isLt
    set z := x.val * hP k with hz
    have hzk : z % k < k := Nat.mod_lt _ hpos
    change (z + (a.val + (k - z % k)) % k) % k = a.val
    rw [Nat.add_mod_mod]
    have e : z + (a.val + (k - z % k)) = a.val + k * (z / k + 1) := by
      have := Nat.div_add_mod z k
      rw [mul_add, mul_one]
      omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have hbound : ∀ x ∈ Finset.univ.filter (fun x : Fin r => alloc x a = true), y x / k < 4 := by
    intro x hx
    have hx' : cdiff (⟨(x.val * hP k) % k, Nat.mod_lt _ hpos⟩ : Fin k) a < hP k := by
      simpa [alloc] using hx
    have hxr := x.isLt
    have h₁ : y x < (x.val + 1) * hP k := by
      simp only [hy]
      rw [add_mul, one_mul]
      omega
    have h₂ : (x.val + 1) * hP k ≤ 7 * hP k := Nat.mul_le_mul_right _ (by omega)
    have h₃ : 7 * hP k ≤ 4 * k := by unfold hP; omega
    exact (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
  have hinj : Set.InjOn (fun x => y x / k)
      (Finset.univ.filter (fun x : Fin r => alloc x a = true) : Finset (Fin r)) := by
    intro x hx x' hx' h
    have hxx : y x = y x' := by
      rw [← Nat.div_add_mod (y x) k, ← Nat.div_add_mod (y x') k, hmod, hmod]
      simp only at h
      rw [h]
    have hdiv : ∀ x ∈ Finset.univ.filter (fun x : Fin r => alloc x a = true),
        y x / hP k = x.val := by
      intro x hx
      have hx' : cdiff (⟨(x.val * hP k) % k, Nat.mod_lt _ hpos⟩ : Fin k) a < hP k := by
        simpa [alloc] using hx
      change (x.val * hP k + cdiff _ a) / hP k = x.val
      rw [add_comm, Nat.add_mul_div_right _ _ hh, Nat.div_eq_of_lt hx', zero_add]
    apply Fin.ext
    rw [← hdiv x (Finset.mem_coe.mp hx), ← hdiv x' (Finset.mem_coe.mp hx'), hxx]
  have hcard := Finset.card_le_card_of_injOn (t := Finset.range 4) (fun x => y x / k)
    (fun x hx => Finset.mem_coe.mpr (Finset.mem_range.mpr (hbound x (Finset.mem_coe.mp hx)))) hinj
  simpa [cnt] using hcard

/-- The group of a half at a position. -/
def grp (s : Fin 2) (a : Fin k) : Fin (2 * k) := finProdFinEquiv (s, a)

theorem side_grp (s : Fin 2) (a : Fin k) : side (grp s a) = s := by
  rw [side, grp, Equiv.symm_apply_apply]

theorem pos_grp (s : Fin 2) (a : Fin k) : pos (grp s a) = a := by
  rw [pos, grp, Equiv.symm_apply_apply]

theorem grp_ext {j j' : Fin (2 * k)} (h₁ : side j = side j') (h₂ : pos j = pos j') : j = j' :=
  finProdFinEquiv.symm.injective (Prod.ext h₁ h₂)

theorem side_cases (i : Fin (2 * k)) : side i = 0 ∨ side i = 1 := by
  have : ∀ s : Fin 2, s = 0 ∨ s = 1 := by decide
  exact this _

theorem prot_or_of_left {i j : Fin (2 * k)} (hi : side i = 0) :
    prot i j ∨ prot j i ↔ side j = 1 ∧ cdiff (pos i) (pos j) < DP k := by
  constructor
  · rintro (h | h)
    · exact h.2
    · exact absurd (hi.symm.trans h.2.1) (by decide)
  · rintro ⟨h₁, h₂⟩
    exact Or.inl ⟨hi, h₁, h₂⟩

theorem prot_or_of_right {i j : Fin (2 * k)} (hi : side i = 1) :
    prot i j ∨ prot j i ↔ side j = 0 ∧ cdiff (pos j) (pos i) < DP k := by
  constructor
  · rintro (h | h)
    · exact absurd (h.1.symm.trans hi) (by decide)
    · exact ⟨h.1, h.2.2⟩
  · rintro ⟨h₁, h₂⟩
    exact Or.inr ⟨h₁, hi, h₂⟩

/-- The number of groups protected against a group. -/
theorem card_prot (hk : 34 ≤ k) (i : Fin (2 * k)) :
    (Finset.univ.filter fun j : Fin (2 * k) => prot i j ∨ prot j i).card = DP k := by
  have hD : DP k ≤ k := (DP_le k).trans (by omega)
  rcases side_cases i with hi | hi
  · refine (Finset.card_bij (fun j _ => pos j) (fun j hj => ?_) (fun j hj j' hj' h => ?_)
      (fun b hb => ?_)).trans (card_cdiff_right hD (pos i))
    · rw [Finset.mem_filter, prot_or_of_left hi] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2.2⟩
    · rw [Finset.mem_filter, prot_or_of_left hi] at hj hj'
      exact grp_ext (hj.2.1.trans hj'.2.1.symm) h
    · refine ⟨grp 1 b, ?_, pos_grp 1 b⟩
      rw [Finset.mem_filter, prot_or_of_left hi, side_grp, pos_grp]
      exact ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp hb).2⟩
  · refine (Finset.card_bij (fun j _ => pos j) (fun j hj => ?_) (fun j hj j' hj' h => ?_)
      (fun b hb => ?_)).trans (card_cdiff_left hD (pos i))
    · rw [Finset.mem_filter, prot_or_of_right hi] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2.2⟩
    · rw [Finset.mem_filter, prot_or_of_right hi] at hj hj'
      exact grp_ext (hj.2.1.trans hj'.2.1.symm) h
    · refine ⟨grp 0 b, ?_, pos_grp 0 b⟩
      rw [Finset.mem_filter, prot_or_of_right hi, side_grp, pos_grp]
      exact ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp hb).2⟩

theorem DP_pos (k : ℕ) : 0 < DP k := by
  have h₁ := le_dP k
  have h₂ := dP_eq k
  omega

/-- Exactly one group is protected against `i` at the same position. -/
theorem card_prot_same (i : Fin (2 * k)) :
    (Finset.univ.filter fun j : Fin (2 * k) => (prot i j ∨ prot j i) ∧ pos i = pos j).card = 1 := by
  rw [Finset.card_eq_one]
  rcases side_cases i with hi | hi
  · refine ⟨grp 1 (pos i), ?_⟩
    ext j
    rw [Finset.mem_filter, prot_or_of_left hi, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h, hp⟩
      exact grp_ext (by rw [side_grp, h.1]) (by rw [pos_grp, hp])
    · rintro rfl
      rw [side_grp, pos_grp, cdiff_self]
      exact ⟨Finset.mem_univ _, ⟨rfl, DP_pos k⟩, rfl⟩
  · refine ⟨grp 0 (pos i), ?_⟩
    ext j
    rw [Finset.mem_filter, prot_or_of_right hi, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h, hp⟩
      exact grp_ext (by rw [side_grp, h.1]) (by rw [pos_grp, hp])
    · rintro rfl
      rw [side_grp, pos_grp, cdiff_self]
      exact ⟨Finset.mem_univ _, ⟨rfl, DP_pos k⟩, rfl⟩

end Groups

end

end CutQueryComplexity.Quantum.SimpleGlobalMinCut.Lower.ZeroError
