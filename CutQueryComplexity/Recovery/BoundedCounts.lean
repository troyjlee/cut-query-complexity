import CutQueryComplexity.StarContraction2022.Recovery.Decode

/-!
# Decoding bounded counts (det-sparsifier.tex, `lem:counts`, Lemma 18)

A *measurement* of a vector `x : C → ℕ` returns its sum `measure S x = ∑ j ∈ S, x j` over a
subset `S` of the coordinates. Both decoders here are deterministic and nonadaptive: each
measures a public family of subsets (a `TestFamily`) that is a function of the public parameters
alone, and the decoder is a total function of the answers, which are indexed by the members of
that family. The number of measurements is the cardinality of the family.

**(i) Unequal caps.** Let `p` be the number of coordinates and `0 ≤ x j ≤ d j` with known caps
`d`. A coordinate with `d j = 0` is never measured. The others are grouped into dyadic bands
`2^a ≤ d j < 2^(a+1)` (`capBand`). A band with `m` coordinates and `m² < p` is measured
coordinate by coordinate; a larger band uses the library's dense family `denseFamily` for
entries in `[0, 2^(a+1)]`. The band tests are lifted to the original coordinates and joined
(`countFamily`), and each band is decoded separately (`countCandidate`). The decoder
`countDecode` checks the assembled candidate against the caps and all answers and returns the
public zero vector on a malformed reply (`countDecode_sound`); honest answers pass
(`countDecode_correct`).
With caps at most `N`, there are at most `⌊log₂ N⌋ + 1 ≤ 2 log(2N)` bands, and a small band has
fewer than `√p` coordinates. In a large band `log(2m) ≥ ½ log(2p)` and
`log(2^(a+1) + 1) ≤ 2 log(1 + d j)` for each of its coordinates. Hence
`|countFamily d| ≤ 2 √p log(2N) + 65536 ∑ⱼ log(1 + d j) / log(2p)` (`countFamily_card_le`).
`countDecodeInt_correct` restates the recovery for integer vectors and integer answers.

**(ii) Sparse binary vectors.** For `N` coordinates and at most `D` ones, measure every
coordinate when `N ≤ D`, and otherwise use the library's sparse family `sparseFamily`
(`sparseCountFamily`, `sparseCountDecode`). When `N ≤ D⁴`, its bound
`1024 D log(2N) / log(2D)` is at most `4096 D` (`sparseCountFamily_card_le`).

`lem_counts_i` and `lem_counts_ii` state Lemma 18 with its hypotheses (`N ≥ 2`, `p ≤ 2N`,
`0 ≤ x j ≤ d j ≤ N`; `D ≥ N^(1/4)` and at most `D` ones) and an absolute constant chosen before
all parameters; `lem_counts_i_real` allows real bounds `d j`, measured with the caps `⌊d j⌋`.
The proofs do not use `N ≥ 2` or `p ≤ 2N`, and the theorems with explicit constants omit them.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CutQueryComplexity.Recovery

open Finset
open scoped Classical
open CutQueryComplexity.StarContraction2022.Recovery

noncomputable section

variable {C : Type} [Fintype C] [DecidableEq C]

/-- A singleton family has at most one test per coordinate. -/
theorem singletonFamily_card_le (R : Type) [Fintype R] [DecidableEq R] :
    (singletonFamily R).card ≤ Fintype.card R :=
  card_image_le.trans_eq card_univ

/-! ## Part (i): integer vectors with unequal coordinate caps -/

/-- The coordinates with a positive cap. A coordinate with cap `0` is `0` and is never
measured. -/
def capSupport (d : C → ℕ) : Finset C := univ.filter fun j => d j ≠ 0

/-- The dyadic band `2^a ≤ d j < 2^(a+1)`: the positive caps with `⌊log₂ (d j)⌋ = a`. -/
def capBand (d : C → ℕ) (a : ℕ) : Finset C :=
  (capSupport d).filter fun j => Nat.log 2 (d j) = a

/-- The indices of the nonempty bands. -/
def bandIndices (d : C → ℕ) : Finset ℕ := (capSupport d).image fun j => Nat.log 2 (d j)

/-- The tests of band `a`, on the band's own coordinates: every coordinate when the band has
`m` coordinates with `m² < p`, where `p` is the total number of coordinates, and otherwise the
library's dense family for entries in `[0, 2^(a+1)]`. -/
def bandTests (d : C → ℕ) (a : ℕ) : TestFamily {j // j ∈ capBand d a} :=
  if (capBand d a).card ^ 2 < Fintype.card C then singletonFamily _
  else denseFamily _ (2 ^ (a + 1))

/-- A subset of the coordinates of a band, as a subset of the original coordinates. -/
def liftBand (d : C → ℕ) (a : ℕ) (S : Finset {j // j ∈ capBand d a}) : Finset C :=
  S.map (Function.Embedding.subtype _)

/-- **The measurements of Lemma 18(i)** (det-sparsifier.tex, `lem:counts`): the lifted tests of
all nonempty bands. The family depends only on the coordinate set and the caps `d`. -/
def countFamily (d : C → ℕ) : TestFamily C :=
  (bandIndices d).biUnion fun a => (bandTests d a).image (liftBand d a)

/-- The answers to the tests of band `a`, read off the answers to their lifts. -/
def bandAnswers (d : C → ℕ) (a : ℕ) (ans : countFamily d → ℕ) : bandTests d a → ℕ :=
  fun S => if h : liftBand d a S.1 ∈ countFamily d then ans ⟨_, h⟩ else 0

/-- Decode band `a` by the library's exhaustive search over the box `[0, 2^(a+1)]`; zeros if no
vector of the box is consistent with the answers. -/
def bandDecode (d : C → ℕ) (a : ℕ) (ans : countFamily d → ℕ) :
    {j // j ∈ capBand d a} → ℕ :=
  (decode (box _ (2 ^ (a + 1))) (bandTests d a) (bandAnswers d a ans)).getD fun _ => 0

theorem mem_capSupport {d : C → ℕ} {j : C} : j ∈ capSupport d ↔ d j ≠ 0 := by
  simp [capSupport]

theorem mem_capBand {d : C → ℕ} {a : ℕ} {j : C} :
    j ∈ capBand d a ↔ d j ≠ 0 ∧ Nat.log 2 (d j) = a := by
  simp [capBand, capSupport]

theorem mem_capBand_log {d : C → ℕ} {j : C} (hj : d j ≠ 0) :
    j ∈ capBand d (Nat.log 2 (d j)) :=
  mem_capBand.mpr ⟨hj, rfl⟩

/-- The unvalidated candidate of Lemma 18(i): a coordinate with cap `0` is `0`, and any other
coordinate is read off the decoded vector of its band. On a malformed reply a band may decode a
value above the coordinate's cap (its box is `[0, 2^(a+1)]`), so `countDecode` validates this
candidate before returning it. -/
def countCandidate (d : C → ℕ) (ans : countFamily d → ℕ) : C → ℕ := fun j =>
  if hj : d j = 0 then 0 else bandDecode d (Nat.log 2 (d j)) ans ⟨j, mem_capBand_log hj⟩

/-- **The decoder of Lemma 18(i)** (det-sparsifier.tex, `lem:counts`): assemble the candidate
from the bands (`countCandidate`), then check it against the public caps and **all** cached
answers. On a malformed reply, one that this candidate does not reproduce within the caps, return
the public zero vector. The check asks no new question. -/
def countDecode (d : C → ℕ) (ans : countFamily d → ℕ) : C → ℕ :=
  if (∀ j, countCandidate d ans j ≤ d j) ∧
      signature (countFamily d) (countCandidate d ans) = ans then
    countCandidate d ans
  else 0

/-! ### Correctness -/

theorem bandTests_separates (d : C → ℕ) (a : ℕ) :
    Separates (bandTests d a) (box {j // j ∈ capBand d a} (2 ^ (a + 1))) := by
  unfold bandTests
  split_ifs
  · exact singletonFamily_separates _
  · exact minimumFamily_separates _

theorem liftBand_mem {d : C → ℕ} {a : ℕ} (ha : a ∈ bandIndices d)
    {S : Finset {j // j ∈ capBand d a}} (hS : S ∈ bandTests d a) :
    liftBand d a S ∈ countFamily d :=
  mem_biUnion.mpr ⟨a, ha, mem_image_of_mem _ hS⟩

theorem measure_liftBand (d : C → ℕ) (a : ℕ) (S : Finset {j // j ∈ capBand d a})
    (x : C → ℕ) :
    StarContraction2022.Recovery.measure (liftBand d a S) x =
      StarContraction2022.Recovery.measure S fun i => x i.1 := by
  simp [StarContraction2022.Recovery.measure, liftBand]

theorem bandAnswers_signature {d : C → ℕ} {a : ℕ} (ha : a ∈ bandIndices d) (x : C → ℕ) :
    bandAnswers d a (signature (countFamily d) x) =
      signature (bandTests d a) fun i => x i.1 := by
  funext S
  simp only [bandAnswers, dite_eq_left (liftBand_mem ha S.2), signature, measure_liftBand]

theorem bandDecode_signature {d : C → ℕ} {a : ℕ} (ha : a ∈ bandIndices d) {x : C → ℕ}
    (hx : ∀ j, x j ≤ d j) (i : {j // j ∈ capBand d a}) :
    bandDecode d a (signature (countFamily d) x) i = x i.1 := by
  have hbox : (fun i : {j // j ∈ capBand d a} => x i.1) ∈ box _ (2 ^ (a + 1)) := by
    apply mem_box.mpr
    intro i
    obtain ⟨-, hia⟩ := mem_capBand.mp i.2
    have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (d i.1)
    rw [hia] at hlt
    exact (hx i.1).trans hlt.le
  unfold bandDecode
  rw [bandAnswers_signature ha, decode_correct (bandTests_separates d a) hbox, Option.getD_some]

/-- The band candidate is exact on honest answers. -/
theorem countCandidate_correct (d : C → ℕ) {x : C → ℕ} (hx : ∀ j, x j ≤ d j) :
    countCandidate d (signature (countFamily d) x) = x := by
  funext j
  unfold countCandidate
  split_ifs with hj
  · have := hx j
    omega
  · exact bandDecode_signature (mem_image_of_mem _ (mem_capSupport.mpr hj)) hx _

/-- **Lemma 18(i), recovery** (det-sparsifier.tex, `lem:counts`): the honest answers to
`countFamily d` determine every vector `x` with `x j ≤ d j`. -/
theorem countDecode_correct (d : C → ℕ) {x : C → ℕ} (hx : ∀ j, x j ≤ d j) :
    countDecode d (signature (countFamily d) x) = x := by
  have hc := countCandidate_correct d hx
  unfold countDecode
  split_ifs with h
  · exact hc
  · exfalso
    apply h
    rw [hc]
    exact ⟨hx, rfl⟩

/-- **Validation of malformed replies**: on every answer function, `countDecode` returns the
public zero vector, or a vector within the caps that reproduces every answer. -/
theorem countDecode_sound (d : C → ℕ) (ans : countFamily d → ℕ) :
    countDecode d ans = 0 ∨
      ((∀ j, countDecode d ans j ≤ d j) ∧
        signature (countFamily d) (countDecode d ans) = ans) := by
  unfold countDecode
  split_ifs with h
  · exact Or.inr h
  · exact Or.inl rfl

/-! ### Integer vectors and integer answers -/

/-- Measurements of an integer vector: its subset sums in `ℤ`. -/
def signatureInt (F : TestFamily C) (x : C → ℤ) : F → ℤ := fun S => ∑ j ∈ S.1, x j

/-- The decoder of Lemma 18(i) on integer answers. The band candidate is computed from the
answers read through `Int.toNat`; it is then checked against the caps and the **integer** answers,
before any information is lost to `Int.toNat` (so a negative reply is rejected), and the public
zero vector is returned on a malformed reply. It measures the same family `countFamily d`. -/
def countDecodeInt (d : C → ℕ) (ans : countFamily d → ℤ) : C → ℤ :=
  if (∀ j, countCandidate d (fun S => (ans S).toNat) j ≤ d j) ∧
      signatureInt (countFamily d)
        (fun j => (countCandidate d (fun S => (ans S).toNat) j : ℤ)) = ans then
    fun j => (countCandidate d (fun S => (ans S).toNat) j : ℤ)
  else 0

/-- **Lemma 18(i), recovery for integer vectors** (det-sparsifier.tex, `lem:counts`): the
honest integer answers to `countFamily d` determine every `x : C → ℤ` with
`0 ≤ x j ≤ d j`. -/
theorem countDecodeInt_correct (d : C → ℕ) {x : C → ℤ} (h0 : ∀ j, 0 ≤ x j)
    (hx : ∀ j, x j ≤ d j) : countDecodeInt d (signatureInt (countFamily d) x) = x := by
  let y : C → ℕ := fun j => (x j).toNat
  have hy : ∀ j, (y j : ℤ) = x j := fun j => Int.toNat_of_nonneg (h0 j)
  have hyd : ∀ j, y j ≤ d j := fun j => by
    have h := hx j
    rw [← hy j] at h
    exact_mod_cast h
  have hsig : (fun S => (signatureInt (countFamily d) x S).toNat) =
      signature (countFamily d) y := by
    funext S
    have he : ∑ j ∈ S.1, x j = ((∑ j ∈ S.1, y j : ℕ) : ℤ) := by
      push_cast
      exact sum_congr rfl fun j _ => (hy j).symm
    simp only [signatureInt, signature, StarContraction2022.Recovery.measure, he,
      Int.toNat_natCast]
  have hc : countCandidate d (fun S => (signatureInt (countFamily d) x S).toNat) = y := by
    rw [hsig]
    exact countCandidate_correct d hyd
  have hyx : (fun j => (y j : ℤ)) = x := funext hy
  unfold countDecodeInt
  split_ifs with h
  · rw [hc]
    exact hyx
  · exfalso
    apply h
    rw [hc, hyx]
    exact ⟨hyd, rfl⟩

/-- **Validation of malformed integer replies**: on every integer answer function,
`countDecodeInt` returns the public zero vector, or a nonnegative vector within the caps that
reproduces every answer. -/
theorem countDecodeInt_sound (d : C → ℕ) (ans : countFamily d → ℤ) :
    countDecodeInt d ans = 0 ∨
      ((∀ j, 0 ≤ countDecodeInt d ans j ∧ countDecodeInt d ans j ≤ d j) ∧
        signatureInt (countFamily d) (countDecodeInt d ans) = ans) := by
  unfold countDecodeInt
  split_ifs with h
  · refine Or.inr ⟨fun j => ⟨Int.natCast_nonneg _, ?_⟩, h.2⟩
    beta_reduce
    exact_mod_cast h.1 j
  · exact Or.inl rfl

/-- A reply that no vector within the caps produces is mapped to the public zero vector. -/
theorem countDecode_eq_zero_of_malformed (d : C → ℕ) (ans : countFamily d → ℕ)
    (h : ¬ ∃ x : C → ℕ, (∀ j, x j ≤ d j) ∧ signature (countFamily d) x = ans) :
    countDecode d ans = 0 := by
  rcases countDecode_sound d ans with h0 | ⟨hb, hs⟩
  · exact h0
  · exact absurd ⟨_, hb, hs⟩ h

/-- An integer reply that no admissible vector (`0 ≤ x j ≤ d j`) produces is mapped to the public
zero vector. -/
theorem countDecodeInt_eq_zero_of_malformed (d : C → ℕ) (ans : countFamily d → ℤ)
    (h : ¬ ∃ x : C → ℤ, (∀ j, 0 ≤ x j ∧ x j ≤ d j) ∧ signatureInt (countFamily d) x = ans) :
    countDecodeInt d ans = 0 := by
  rcases countDecodeInt_sound d ans with h0 | ⟨hb, hs⟩
  · exact h0
  · exact absurd ⟨_, hb, hs⟩ h

/-! ### Edge cases -/

/-- With all caps zero (in particular with no coordinates, `p = 0`) nothing is measured. -/
theorem countFamily_eq_empty_of_caps_zero {d : C → ℕ} (hd : ∀ j, d j = 0) :
    countFamily d = ∅ := by
  have hs : capSupport d = ∅ := by
    ext j
    simp [mem_capSupport, hd j]
  simp [countFamily, bandIndices, hs]

/-- The empty vector has an empty family. -/
theorem countFamily_eq_empty_of_isEmpty [IsEmpty C] (d : C → ℕ) : countFamily d = ∅ :=
  countFamily_eq_empty_of_caps_zero fun j => isEmptyElim j

/-! ### Cardinality -/

/-- `log (2^(a+1) + 1) ≤ 2 log (1 + c)` whenever `2^a ≤ c`. -/
theorem log_bandCap_le {a c : ℕ} (hc : 2 ^ a ≤ c) :
    Real.log (((2 ^ (a + 1) : ℕ) : ℝ) + 1) ≤ 2 * Real.log (1 + (c : ℝ)) := by
  have hcR : (2 : ℝ) ^ a ≤ c := by exact_mod_cast hc
  have hle : ((2 ^ (a + 1) : ℕ) : ℝ) + 1 ≤ (1 + (c : ℝ)) ^ 2 := by
    push_cast
    rw [pow_succ]
    nlinarith [sq_nonneg (c : ℝ)]
  calc Real.log (((2 ^ (a + 1) : ℕ) : ℝ) + 1) ≤ Real.log ((1 + (c : ℝ)) ^ 2) :=
        Real.log_le_log (by positivity) hle
    _ = 2 * Real.log (1 + (c : ℝ)) := by rw [Real.log_pow]; norm_num

/-- `⌊log₂ N⌋ + 1 ≤ 2 log (2N)` for `N ≥ 1`. -/
theorem natLog_succ_le_log {N : ℕ} (hN : 1 ≤ N) :
    ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 2 * Real.log (2 * (N : ℝ)) := by
  have hpow : 2 ^ (Nat.log 2 N + 1) ≤ 2 * N := by
    rw [pow_succ]
    have := Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
    omega
  have hpowR : (2 : ℝ) ^ (Nat.log 2 N + 1) ≤ 2 * (N : ℝ) := by exact_mod_cast hpow
  have hlog := Real.log_le_log (by positivity) hpowR
  rw [Real.log_pow] at hlog
  have h2 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hk : (0 : ℝ) ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem one_le_card_capBand {d : C → ℕ} {a : ℕ} (ha : a ∈ bandIndices d) :
    1 ≤ (capBand d a).card := by
  obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
  exact card_pos.mpr ⟨j, mem_capBand_log (mem_capSupport.mp hj)⟩

/-- One band: fewer than `√p` singleton tests, or a dense family paid for by the caps of the
band. -/
theorem bandTests_card_le {d : C → ℕ} {a : ℕ} (ha : a ∈ bandIndices d) :
    ((bandTests d a).card : ℝ) ≤ Real.sqrt (Fintype.card C) +
      65536 * ∑ j ∈ capBand d a,
        Real.log (1 + (d j : ℝ)) / Real.log (2 * (Fintype.card C : ℝ)) := by
  set p := Fintype.card C
  set m := (capBand d a).card
  have hm1 : 1 ≤ m := one_le_card_capBand ha
  have hmp : m ≤ p := card_le_univ _
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hpR : (m : ℝ) ≤ p := by exact_mod_cast hmp
  have hlogp : 0 < Real.log (2 * (p : ℝ)) := Real.log_pos (by linarith)
  have hS : 0 ≤ ∑ j ∈ capBand d a, Real.log (1 + (d j : ℝ)) := by
    apply sum_nonneg
    intro j _
    exact Real.log_nonneg (by linarith [(Nat.cast_nonneg (d j) : (0 : ℝ) ≤ d j)])
  have hsq := Real.sqrt_nonneg (p : ℝ)
  rw [← sum_div]
  have hT : 0 ≤ (∑ j ∈ capBand d a, Real.log (1 + (d j : ℝ))) / Real.log (2 * (p : ℝ)) :=
    div_nonneg hS hlogp.le
  unfold bandTests
  split_ifs with h
  · have hc : ((singletonFamily {j // j ∈ capBand d a}).card : ℝ) ≤ m := by
      exact_mod_cast (singletonFamily_card_le _).trans_eq (Fintype.card_coe _)
    have hm : (m : ℝ) ≤ Real.sqrt p :=
      (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr (by exact_mod_cast h.le)
    linarith
  · have hF := denseFamily_card_bound {j // j ∈ capBand d a} (2 ^ (a + 1))
      (by rw [Fintype.card_coe]; exact hm1) Nat.one_le_two_pow
    rw [Fintype.card_coe] at hF
    have hlogm : 0 < Real.log (2 * (m : ℝ)) := Real.log_pos (by linarith)
    have hpm : Real.log (2 * (p : ℝ)) ≤ 2 * Real.log (2 * (m : ℝ)) := by
      have hpm2 : (p : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast not_lt.mp h
      calc Real.log (2 * (p : ℝ)) ≤ Real.log ((2 * (m : ℝ)) ^ 2) :=
            Real.log_le_log (by linarith) (by nlinarith)
        _ = 2 * Real.log (2 * (m : ℝ)) := by rw [Real.log_pow]; norm_num
    have hsum : (m : ℝ) * Real.log (((2 ^ (a + 1) : ℕ) : ℝ) + 1) ≤
        2 * ∑ j ∈ capBand d a, Real.log (1 + (d j : ℝ)) := by
      have hj : ∀ j ∈ capBand d a,
          Real.log (((2 ^ (a + 1) : ℕ) : ℝ) + 1) ≤ 2 * Real.log (1 + (d j : ℝ)) := by
        intro j hj
        obtain ⟨hj0, hja⟩ := mem_capBand.mp hj
        apply log_bandCap_le
        rw [← hja]
        exact Nat.pow_log_le_self 2 hj0
      calc (m : ℝ) * Real.log (((2 ^ (a + 1) : ℕ) : ℝ) + 1) =
            ∑ j ∈ capBand d a, Real.log (((2 ^ (a + 1) : ℕ) : ℝ) + 1) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ capBand d a, 2 * Real.log (1 + (d j : ℝ)) := sum_le_sum hj
        _ = 2 * ∑ j ∈ capBand d a, Real.log (1 + (d j : ℝ)) := by rw [mul_sum]
    set S := ∑ j ∈ capBand d a, Real.log (1 + (d j : ℝ))
    set E := Real.log (((2 ^ (a + 1) : ℕ) : ℝ) + 1)
    have hdense : 16384 * (m : ℝ) * E / Real.log (2 * (m : ℝ)) ≤
        65536 * (S / Real.log (2 * (p : ℝ))) := by
      rw [div_le_iff₀ hlogm]
      have h1 : S / Real.log (2 * (p : ℝ)) * Real.log (2 * (p : ℝ)) = S :=
        div_mul_cancel₀ S hlogp.ne'
      nlinarith [mul_le_mul_of_nonneg_left hpm hT]
    linarith

theorem countFamily_card_le_sum (d : C → ℕ) :
    (countFamily d).card ≤ ∑ a ∈ bandIndices d, (bandTests d a).card :=
  card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)

/-- The family never has more members than there are coordinates with a positive cap. -/
theorem countFamily_card_le_card (d : C → ℕ) : (countFamily d).card ≤ (capSupport d).card := by
  calc (countFamily d).card ≤ ∑ a ∈ bandIndices d, (bandTests d a).card :=
        countFamily_card_le_sum d
    _ ≤ ∑ a ∈ bandIndices d, (capBand d a).card := by
        apply sum_le_sum
        intro a _
        unfold bandTests
        split_ifs
        · exact (singletonFamily_card_le _).trans_eq (Fintype.card_coe _)
        · exact (minimumFamily_card_le_dimension _).trans_eq (Fintype.card_coe _)
    _ = (capSupport d).card :=
        (card_eq_sum_card_fiberwise fun _ hj => mem_image_of_mem _ hj).symm

theorem bandIndices_card_le {N : ℕ} {d : C → ℕ} (hd : ∀ j, d j ≤ N) :
    (bandIndices d).card ≤ Nat.log 2 N + 1 := by
  have hsub : bandIndices d ⊆ range (Nat.log 2 N + 1) := by
    intro a ha
    obtain ⟨j, _, rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hd j)))
  simpa using card_le_card hsub

theorem sum_capBand (d : C → ℕ) (f : C → ℝ) :
    ∑ a ∈ bandIndices d, ∑ j ∈ capBand d a, f j = ∑ j ∈ capSupport d, f j :=
  sum_fiberwise_of_maps_to (fun _ hj => mem_image_of_mem _ hj) f

/-- **Lemma 18(i), measurement count** (det-sparsifier.tex, `lem:counts`), with explicit
constants: for caps `d j ≤ N`, `countFamily d` has at most
`2 √p log(2N) + 65536 ∑ⱼ log(1 + d j) / log(2p)` members, where `p` is the number of
coordinates. -/
theorem countFamily_card_le (N : ℕ) (d : C → ℕ) (hd : ∀ j, d j ≤ N) :
    ((countFamily d).card : ℝ) ≤
      2 * Real.sqrt (Fintype.card C) * Real.log (2 * (N : ℝ)) +
        65536 * ∑ j, Real.log (1 + (d j : ℝ)) / Real.log (2 * (Fintype.card C : ℝ)) := by
  set p := Fintype.card C
  set f : C → ℝ := fun j => Real.log (1 + (d j : ℝ)) / Real.log (2 * (p : ℝ))
  have hf : ∀ j, 0 ≤ f j := by
    intro j
    apply div_nonneg (Real.log_nonneg (by linarith [(Nat.cast_nonneg (d j) : (0 : ℝ) ≤ d j)]))
    have := Real.log_natCast_nonneg (2 * p)
    push_cast at this
    exact this
  have h1 : ((countFamily d).card : ℝ) ≤ ∑ a ∈ bandIndices d, ((bandTests d a).card : ℝ) := by
    exact_mod_cast countFamily_card_le_sum d
  have h2 : ∑ a ∈ bandIndices d, ((bandTests d a).card : ℝ) ≤
      ∑ a ∈ bandIndices d, (Real.sqrt p + 65536 * ∑ j ∈ capBand d a, f j) :=
    sum_le_sum fun a ha => bandTests_card_le ha
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_capBand] at h2
  have h3 : ∑ j ∈ capSupport d, f j ≤ ∑ j, f j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hf j)
  have h4 : ((bandIndices d).card : ℝ) * Real.sqrt p ≤
      2 * Real.sqrt p * Real.log (2 * (N : ℝ)) := by
    rcases (bandIndices d).eq_empty_or_nonempty with he | hne
    · rw [he, card_empty, Nat.cast_zero, zero_mul]
      have := Real.log_natCast_nonneg (2 * N)
      push_cast at this
      positivity
    · obtain ⟨a, ha⟩ := hne
      obtain ⟨j, hj, _⟩ := mem_image.mp ha
      have hN : 1 ≤ N := (Nat.one_le_iff_ne_zero.mpr (mem_capSupport.mp hj)).trans (hd j)
      have hc0 : ((bandIndices d).card : ℝ) ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) := by
        exact_mod_cast bandIndices_card_le hd
      have hc : ((bandIndices d).card : ℝ) ≤ 2 * Real.log (2 * (N : ℝ)) :=
        hc0.trans (natLog_succ_le_log hN)
      nlinarith [Real.sqrt_nonneg (p : ℝ)]
  linarith

/-- **Lemma 18(i), measurement count** (det-sparsifier.tex, `lem:counts`), with one absolute
constant: `|countFamily d| ≤ 65536 (√p log(2N) + ∑ⱼ log(1 + d j) / log(2p))` for caps
`d j ≤ N`. -/
theorem countFamily_card_bound (N : ℕ) (d : C → ℕ) (hd : ∀ j, d j ≤ N) :
    ((countFamily d).card : ℝ) ≤
      65536 * (Real.sqrt (Fintype.card C) * Real.log (2 * (N : ℝ)) +
        ∑ j, Real.log (1 + (d j : ℝ)) / Real.log (2 * (Fintype.card C : ℝ))) := by
  have h := countFamily_card_le N d hd
  have hl := Real.log_natCast_nonneg (2 * N)
  push_cast at hl
  have hsq := Real.sqrt_nonneg (Fintype.card C : ℝ)
  nlinarith [mul_nonneg hsq hl]

/-! ## Part (ii): sparse binary vectors -/

/-- **The measurements of Lemma 18(ii)** (det-sparsifier.tex, `lem:counts`): every coordinate
when there are at most `D` coordinates, and otherwise the library's sparse family. The family
depends only on the coordinate set and `D`. -/
def sparseCountFamily (C : Type) [Fintype C] [DecidableEq C] (D : ℕ) : TestFamily C :=
  if Fintype.card C ≤ D then singletonFamily C else sparseFamily C D

/-- **The decoder of Lemma 18(ii)** (det-sparsifier.tex, `lem:counts`): the library's exhaustive
search over binary vectors with at most `D` ones; zeros if none is consistent. -/
def sparseCountDecode (D : ℕ) (ans : sparseCountFamily C D → ℕ) : C → ℕ :=
  (decode (sparse C D) (sparseCountFamily C D) ans).getD fun _ => 0

theorem sparseCountFamily_separates (D : ℕ) :
    Separates (sparseCountFamily C D) (sparse C D) := by
  unfold sparseCountFamily
  split_ifs
  · exact singletonFamily_separates _
  · exact minimumFamily_separates _

/-- **Lemma 18(ii), recovery** (det-sparsifier.tex, `lem:counts`): the honest answers to
`sparseCountFamily C D` determine every binary vector with at most `D` ones. -/
theorem sparseCountDecode_correct {D : ℕ} {x : C → ℕ} (hx : ∀ c, x c ≤ 1)
    (hD : ∑ c, x c ≤ D) : sparseCountDecode D (signature (sparseCountFamily C D) x) = x := by
  unfold sparseCountDecode
  rw [decode_correct (sparseCountFamily_separates D) (mem_sparse.mpr ⟨hx, hD⟩),
    Option.getD_some]

/-- **Validation of malformed replies** for Lemma 18(ii): the library's `decode` returns only a
binary vector with at most `D` ones that reproduces every answer (`decode_sound`), and otherwise
the public zero vector is returned. -/
theorem sparseCountDecode_sound (D : ℕ) (ans : sparseCountFamily C D → ℕ) :
    sparseCountDecode D ans = 0 ∨
      ((∀ c, sparseCountDecode D ans c ≤ 1) ∧ ∑ c, sparseCountDecode D ans c ≤ D ∧
        signature (sparseCountFamily C D) (sparseCountDecode D ans) = ans) := by
  unfold sparseCountDecode
  cases h : decode (sparse C D) (sparseCountFamily C D) ans with
  | none => exact Or.inl rfl
  | some x =>
    obtain ⟨hx, hsig⟩ := decode_sound h
    obtain ⟨h1, h2⟩ := mem_sparse.mp hx
    exact Or.inr ⟨h1, h2, hsig⟩

/-- For a binary vector, the number of ones is the sum of the entries. -/
theorem card_ones_eq_sum {x : C → ℕ} (hx : ∀ c, x c ≤ 1) :
    (univ.filter fun c => x c = 1).card = ∑ c, x c := by
  have h := boolean_support_card hx
  unfold StarContraction2022.Recovery.measure at h
  rw [← h]
  congr 1
  ext c
  have := hx c
  simp only [mem_filter, mem_univ, true_and]
  omega

/-- The family never has more members than there are coordinates. -/
theorem sparseCountFamily_card_le_card (D : ℕ) :
    (sparseCountFamily C D).card ≤ Fintype.card C := by
  unfold sparseCountFamily
  split_ifs
  · exact singletonFamily_card_le C
  · exact minimumFamily_card_le_dimension _

/-- With at least as many allowed ones as coordinates, every coordinate is measured. -/
theorem sparseCountFamily_of_card_le {D : ℕ} (h : Fintype.card C ≤ D) :
    sparseCountFamily C D = singletonFamily C := ite_eq_left h

/-- **Lemma 18(ii), measurement count** (det-sparsifier.tex, `lem:counts`): if `N ≤ D⁴`, where
`N` is the number of coordinates, then `sparseCountFamily C D` has at most `4096 D` members. -/
theorem sparseCountFamily_card_le {D : ℕ} (hND : Fintype.card C ≤ D ^ 4) :
    (sparseCountFamily C D).card ≤ 4096 * D := by
  unfold sparseCountFamily
  split_ifs with h
  · exact (singletonFamily_card_le C).trans (h.trans (by omega))
  · replace h := not_le.mp h
    set N := Fintype.card C
    have hD2 : 2 ≤ D := by
      rcases Nat.lt_or_ge D 2 with hlt | hge
      · interval_cases D <;> simp at hND <;> omega
      · exact hge
    have hF := sparseFamily_card_bound (C := C) D (by omega) h.le
    have hDR : (2 : ℝ) ≤ D := by exact_mod_cast hD2
    have hlogD : 0 < Real.log (2 * (D : ℝ)) := Real.log_pos (by linarith)
    have hlog : Real.log (2 * (N : ℝ)) ≤ 4 * Real.log (2 * (D : ℝ)) := by
      have hNR : (N : ℝ) ≤ (D : ℝ) ^ 4 := by exact_mod_cast hND
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      have hD4 : (0 : ℝ) ≤ (D : ℝ) ^ 4 := by positivity
      calc Real.log (2 * (N : ℝ)) ≤ Real.log ((2 * (D : ℝ)) ^ 4) :=
            Real.log_le_log (by linarith) (by nlinarith)
        _ = 4 * Real.log (2 * (D : ℝ)) := by rw [Real.log_pow]; norm_num
    have key : ((sparseFamily C D).card : ℝ) ≤ 4096 * D := by
      calc ((sparseFamily C D).card : ℝ) ≤
            1024 * D * Real.log (2 * (N : ℝ)) / Real.log (2 * (D : ℝ)) := hF
        _ ≤ 1024 * D * (4 * Real.log (2 * (D : ℝ))) / Real.log (2 * (D : ℝ)) := by
            gcongr
        _ = 4096 * D := by rw [div_eq_iff hlogD.ne']; ring
    exact_mod_cast key

/-- `D ≥ N^(1/4)` is `N ≤ D⁴`. -/
theorem quarterRoot_le_iff (N D : ℕ) : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ D ↔ N ≤ D ^ 4 := by
  rw [one_div, Real.rpow_inv_le_iff_of_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by norm_num), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact_mod_cast Iff.rfl

/-! ## Lemma 18 as stated -/

/-- **Lemma 18(i)** (det-sparsifier.tex, `lem:counts`), with the hypotheses of the lemma. There
is an absolute constant `K` such that for all `N ≥ 2`, `p ≤ 2N` and caps `d j ≤ N` on `p`
coordinates, the public family `countFamily d` recovers every integer vector with
`0 ≤ x j ≤ d j` from its honest subset sums, and has at most
`K (√p log(2N) + ∑ⱼ log(1 + d j) / log(2p))` members. -/
theorem lem_counts_i :
    ∃ K : ℝ, ∀ (N p : ℕ) (d : Fin p → ℕ), 2 ≤ N → p ≤ 2 * N → (∀ j, d j ≤ N) →
      (∀ x : Fin p → ℤ, (∀ j, 0 ≤ x j ∧ x j ≤ d j) →
        countDecodeInt d (signatureInt (countFamily d) x) = x) ∧
      ((countFamily d).card : ℝ) ≤
        K * (Real.sqrt p * Real.log (2 * (N : ℝ)) +
          ∑ j, Real.log (1 + (d j : ℝ)) / Real.log (2 * (p : ℝ))) := by
  refine ⟨65536, fun N p d _ _ hd => ⟨fun x hx => ?_, ?_⟩⟩
  · exact countDecodeInt_correct d (fun j => (hx j).1) (fun j => (hx j).2)
  · simpa only [Fintype.card_fin] using countFamily_card_bound N d hd

/-- **Lemma 18(i) with real bounds** (det-sparsifier.tex, `lem:counts`): if the known bounds
`0 ≤ d j ≤ N` are real numbers, measure with the integer caps `⌊d j⌋`; the measurement count is
bounded in terms of the real `d j`. -/
theorem lem_counts_i_real :
    ∃ K : ℝ, ∀ (N p : ℕ) (d : Fin p → ℝ), 2 ≤ N → p ≤ 2 * N → (∀ j, 0 ≤ d j ∧ d j ≤ N) →
      (∀ x : Fin p → ℤ, (∀ j, 0 ≤ x j ∧ (x j : ℝ) ≤ d j) →
        countDecodeInt (fun j => ⌊d j⌋₊) (signatureInt (countFamily fun j => ⌊d j⌋₊) x) = x) ∧
      ((countFamily fun j => ⌊d j⌋₊).card : ℝ) ≤
        K * (Real.sqrt p * Real.log (2 * (N : ℝ)) +
          ∑ j, Real.log (1 + d j) / Real.log (2 * (p : ℝ))) := by
  refine ⟨65536, fun N p d _ _ hd => ⟨fun x hx => ?_, ?_⟩⟩
  · apply countDecodeInt_correct _ (fun j => (hx j).1)
    intro j
    have he := Int.toNat_of_nonneg (hx j).1
    have h1 : ((x j).toNat : ℝ) ≤ d j := by
      have h := (hx j).2
      rw [← he] at h
      exact_mod_cast h
    have h2 : (x j).toNat ≤ ⌊d j⌋₊ := Nat.le_floor h1
    omega
  · have hb := countFamily_card_bound N (fun j => ⌊d j⌋₊) fun j => Nat.floor_le_of_le (hd j).2
    simp only [Fintype.card_fin] at hb
    refine hb.trans (mul_le_mul_of_nonneg_left (add_le_add_right (sum_le_sum fun j _ => ?_) _)
      (by norm_num))
    have hp := Real.log_natCast_nonneg (2 * p)
    push_cast at hp
    apply div_le_div_of_nonneg_right _ hp
    exact Real.log_le_log (by positivity) (by linarith [Nat.floor_le (hd j).1])

/-- **Lemma 18(ii)** (det-sparsifier.tex, `lem:counts`), with the hypotheses of the lemma. There
is an absolute constant `K` such that for all `N ≥ 2` and `D` with `D ≥ N^(1/4)`, the public
family `sparseCountFamily (Fin N) D` recovers every binary vector on `N` coordinates with at
most `D` ones from its honest subset sums, and has at most `K D` members. -/
theorem lem_counts_ii :
    ∃ K : ℕ, ∀ N D : ℕ, 2 ≤ N → (N : ℝ) ^ ((1 : ℝ) / 4) ≤ D →
      (∀ x : Fin N → ℕ, (∀ c, x c ≤ 1) → (univ.filter fun c => x c = 1).card ≤ D →
        sparseCountDecode D (signature (sparseCountFamily (Fin N) D) x) = x) ∧
      (sparseCountFamily (Fin N) D).card ≤ K * D := by
  refine ⟨4096, fun N D _ hD => ⟨fun x hx hones => ?_, ?_⟩⟩
  · exact sparseCountDecode_correct hx (by rwa [← card_ones_eq_sum hx])
  · exact sparseCountFamily_card_le (by rw [Fintype.card_fin]; exact (quarterRoot_le_iff N D).mp hD)

end

end CutQueryComplexity.Recovery
