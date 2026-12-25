import CutQueryComplexity.Cut48.WeightedCertificate.Small

set_option autoImplicit false

/-! # Uniform weighted directed global certificate, with a square-root parameter
The fully assembled bound has no promise on the precision, spread, or support
of the input or of consistent competitors.
-/

namespace CutQueryComplexity.Cut48.WeightedCertificate

open DirectedCertificate
open Finset DirectedCertificate.WeightedDiGraph DirectedCertificate.Completion

variable {V : Type} [Fintype V] [DecidableEq V]

theorem exists_relative_uniform_certificate (G : WeightedDiGraph V) (r : V)
    {k : ℕ} (hk : 1 ≤ k) (hkn : k < Fintype.card V) :
    let n := Fintype.card V
    let l := Nat.clog 2 n
    ∃ Q S, Q.card ≤ 30*n + 400*n*k + 30*n*l*(k*l+1) +
      60*n*(k+1) + 120*n*(ceilDiv n k + 1) + 1 ∧
      IsMinCutWitnessCertificate G Q S := by
  classical
  dsimp only
  have hn : 2 ≤ Fintype.card V := by omega
  by_cases hlam : 0 < G.minValue
  · let : Nonempty V := ⟨r⟩
    obtain ⟨C⟩ := exists_pruningCert G
    obtain ⟨Qs, hQs, hsmall⟩ := exists_relative_pruned_small_certificate C r hk hkn hlam
    obtain ⟨Ql, hQl, hlarge⟩ := exists_largeShore_certificate G r hk hkn.le
    obtain ⟨S, hS⟩ := exists_isGlobalMinCut G hn
    refine ⟨insert S ((C.queries ∪ Qs) ∪ Ql), S, ?_, mem_insert_self _ _, fun G' hc => ?_⟩
    · have hlargeBound : Ql.card ≤ 120 * Fintype.card V * (ceilDiv (Fintype.card V) k + 1) := by
        calc Ql.card ≤ 30 * Fintype.card V *
            (4 * (FractionalForest.ceilA (Fintype.card V) k - 1) + 3) := hQl
          _ ≤ 30 * Fintype.card V * (4 * (ceilDiv (Fintype.card V) k + 1)) := by
            apply Nat.mul_le_mul_left (30 * Fintype.card V)
            change 4 * (ceilDiv (Fintype.card V) k - 1) + 3 ≤
              4 * (ceilDiv (Fintype.card V) k + 1)
            omega
          _ = _ := by ring
      have hc' := card_union_le C.queries Qs
      have hc'' := card_union_le (C.queries ∪ Qs) Ql
      have hins := card_insert_le S ((C.queries ∪ Qs) ∪ Ql)
      have hc0 := C.card_queries
      omega
    · refine ⟨hS.1, fun T hT => ?_⟩
      rw [hc S (mem_insert_self _ _), hS.out_eq_minValue]
      have hc' := hc.mono (subset_insert S ((C.queries ∪ Qs) ∪ Ql))
      by_cases hs : T.card ≤ k ∨ Tᶜ.card ≤ k
      · exact (hsmall G' (hc'.mono (subset_union_right.trans subset_union_left)) T hT hs).trans
          (C.out_le G' (hc'.mono (subset_union_left.trans subset_union_left)) T)
      · push Not at hs
        exact hlarge G' (hc'.mono subset_union_right) T (by omega) (by omega)
  · obtain ⟨S, hS⟩ := exists_isGlobalMinCut G hn
    have hz : G.minValue = 0 := le_antisymm (le_of_not_gt hlam)
      ((G.out_nonneg S).trans_eq hS.out_eq_minValue)
    obtain ⟨T, -, ht⟩ := exists_zero_witnessCertificate G hn hz
    exact ⟨{T}, T, by simp, ht⟩

private theorem logL_pos_of_one_le (n : ℕ) (hn : 1 ≤ n) : 1 ≤ logL n := by
  have hpow := Nat.le_pow_clog (by decide : 1 < 2) (2 * n)
  by_contra h
  have hz : logL n = 0 := by omega
  change 2 * n ≤ 2 ^ logL n at hpow
  rw [hz] at hpow
  norm_num at hpow
  omega

/-- A coarser budget that separates the two parameter-dependent costs. -/
theorem exists_relative_uniform_certificate_simple (G : WeightedDiGraph V) (r : V)
    {k : ℕ} (hk : 1 ≤ k) (hkn : k < Fintype.card V) :
    let n := Fintype.card V
    ∃ Q S, (Q.card : ℝ) ≤ 800 * n * (k : ℝ) * (logL n : ℝ)^2 +
        120 * n * ((ceilDiv n k : ℝ) + 1) ∧ IsMinCutWitnessCertificate G Q S := by
  obtain ⟨Q,S,hQ,hcert⟩ := exists_relative_uniform_certificate G r hk hkn
  let n := Fintype.card V
  let l : ℝ := Nat.clog 2 n
  let L : ℝ := logL n
  have hq : (Q.card : ℝ) ≤ 30*(n : ℝ) + 400*n*(k : ℝ) + 30*n*l*(k*l+1) +
      60*n*((k : ℝ)+1) + 120*n*((ceilDiv n k : ℝ)+1) + 1 := by
    dsimp only [l, n]
    exact_mod_cast hQ
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hL : 1 ≤ L := by
    change (1 : ℝ) ≤ (logL n : ℝ)
    exact_mod_cast logL_pos_of_one_le n (by omega)
  have hle : l ≤ L := by
    change (Nat.clog 2 n : ℝ) ≤ (Nat.clog 2 (2 * n) : ℝ)
    exact_mod_cast Nat.clog_monotone 2 (by omega : n ≤ 2*n)
  have hl0 : 0 ≤ l := Nat.cast_nonneg _
  have hL0 : 0 ≤ L := by linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hnk : (n : ℝ) ≤ (n : ℝ) * k :=
    (mul_le_mul_of_nonneg_left hkR hn0).trans_eq' (by ring)
  have hnk1 : (1 : ℝ) ≤ n * k := hn.trans hnk
  have hLsq : 1 ≤ L^2 := by nlinarith only [hL, sq_nonneg (L-1)]
  have htree : l*(k*l+1) ≤ 2*(k : ℝ)*L^2 := by
    have hsq : l^2 ≤ L^2 := pow_le_pow_left₀ hl0 hle 2
    have hsq' := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg k)
    have hLL : L ≤ L^2 := by nlinarith only [mul_nonneg hL0 (sub_nonneg.mpr hL)]
    have hLK : L^2 ≤ (k : ℝ) * L^2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hkR (sq_nonneg L)
    nlinarith only [hsq', hle, hLL, hLK]
  have ht := mul_le_mul_of_nonneg_left htree (by positivity : 0 ≤ (30 : ℝ) * n)
  have hr := mul_le_mul_of_nonneg_left hLsq (by positivity : 0 ≤ (n : ℝ) * k)
  refine ⟨Q, S, hq.trans ?_, hcert⟩
  change 30*(n : ℝ) + 400*n*(k : ℝ) + 30*n*l*(k*l+1) + 60*n*((k : ℝ)+1) +
      120*n*((ceilDiv n k : ℝ)+1) + 1 ≤
      800*n*(k : ℝ)*L^2 + 120*n*((ceilDiv n k : ℝ)+1)
  nlinarith only [hnk, hnk1, ht, hr]

/-- End-to-end O(n^(3/2) log(2n)) witness and value certificate, with an
explicit constant and the binary ceiling logarithm. -/
theorem exists_weighted_directed_global_certificate (G : WeightedDiGraph V)
    (hn2 : 2 ≤ Fintype.card V) :
    let n := Fintype.card V
    ∃ Q S, (Q.card : ℝ) ≤ 1500 * n * Real.sqrt n * (logL n : ℝ) ∧
      IsMinCutWitnessCertificate G Q S := by
  let n := Fintype.card V
  let b : ℝ := Real.sqrt n
  let L : ℝ := logL n
  have hn : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hL1 : 1 ≤ L := by
    change (1 : ℝ) ≤ (logL n : ℝ)
    exact_mod_cast logL_pos_of_one_le n (by omega)
  have hLp : 0 < L := by linarith
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hbsq : b^2 = n := Real.sq_sqrt hn0
  have hb1 : 1 ≤ b := by nlinarith only [hn, hb0, hbsq]
  have hbn : b < n := by
    have hbp : 0 < b := by linarith
    have hb1' : 1 < b := by nlinarith only [hn, hb0, hbsq]
    have hh := mul_lt_mul_of_pos_left hb1' hbp
    nlinarith only [hh, hbsq]
  let a := b / L
  have ha0 : 0 ≤ a := div_nonneg hb0 hLp.le
  have hab : a ≤ b := div_le_self hb0 hL1
  by_cases ha : 1 ≤ a
  · obtain ⟨k, hk, hkn, hka, hparam⟩ := exists_fractional_source_parameter n hn2 ha
      (hab.trans_lt hbn)
    let r : V := Classical.choice (Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V))
    obtain ⟨Q,S,hQ,hcert⟩ := exists_relative_uniform_certificate_simple G r hk hkn
    refine ⟨Q, S, hQ.trans ?_, hcert⟩
    have han : (n : ℝ) / a = b*L := by
      dsimp [a]
      have hbp : 0 < b := by linarith
      field_simp [ne_of_gt hbp, ne_of_gt hLp]
      nlinarith only [hbsq]
    rw [han] at hparam
    have hsmall : 800 * (n : ℝ) * (k : ℝ) * L^2 ≤ 800 * n * b * L := by
      have hh := mul_le_mul_of_nonneg_left hka (show 0 ≤ 800*(n : ℝ)*L^2 by positivity)
      have haL : a * L = b := div_mul_cancel₀ _ (ne_of_gt hLp)
      have he : a * L^2 = b * L := by rw [pow_two, ← mul_assoc, haL]
      nlinarith only [hh, congrArg (fun x : ℝ => 800 * (n : ℝ) * x) he]
    have hbL : b ≤ b*L := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL1 hb0
    have h1bL : (1 : ℝ) ≤ b*L := hb1.trans hbL
    have hna := mul_le_mul_of_nonneg_left (hab.trans hbL) hn0
    have hnbL := mul_le_mul_of_nonneg_left h1bL hn0
    change 800*n*(k : ℝ)*L^2 + 120*n*((ceilDiv n k : ℝ)+1) ≤ 1500*n*b*L
    nlinarith only [hparam, hsmall, hna, hnbL,
      show 0 ≤ (n : ℝ) * k by positivity]
  · obtain ⟨Q,S,hQ,hcert⟩ := exists_quadratic_witnessCertificate G hn2
    refine ⟨Q, S, hQ.trans ?_, hcert⟩
    have hbL : b ≤ L := by
      have h := (div_le_iff₀ hLp).mp (le_of_not_ge ha)
      simpa [a] using h
    have hle := mul_le_mul_of_nonneg_left hbL (show 0 ≤ (n : ℝ)*b by positivity)
    have hnb0 : 0 ≤ (n : ℝ)*b*L := by positivity
    change 20 * (n : ℝ)^2 ≤ 1500*n*b*L
    nlinarith only [hle, hnb0, congrArg (fun x : ℝ => (n : ℝ) * x) hbsq]

end CutQueryComplexity.Cut48.WeightedCertificate

#print axioms CutQueryComplexity.Cut48.WeightedCertificate.exists_relative_uniform_certificate
#print axioms CutQueryComplexity.Cut48.WeightedCertificate.exists_weighted_directed_global_certificate
