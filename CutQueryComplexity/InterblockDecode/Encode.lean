import CutQueryComplexity.InterblockDecode.Decode

/-! # Counting candidate interblock graphs ([LS] Lemma 3)

Milestone M3 of `docs/RANDOMIZED_GOMORY_HU_PLAN.md`. A simple graph on `V` is an edge set
`E : Finset (Sym2 V)` of non-diagonal pairs (`pairs V`); `n = |V|`. [LS] Lemma 3 bounds the
logarithms of the sizes of three families by `O(n^{3/2})`:

1. `orderFamily V Λ`: edge sets admitting an order `π : V ≃ Fin n` with
   `∑_{uv ∈ E} |π u - π v| ≤ Λ` ([LS] family 1 at `Λ = n²`);
2. `blockFamily p M`: edge sets inside the blocks of `p : V → B` with at most `M` edges in each
   block ([LS] family 2 at `M = 8n`);
3. `smallFamily V M`: arbitrary edge sets with at most `M` edges ([LS]'s `O(n^{7/5})` extra edges).

`unionFamily p M` collects the unions of one member of each, and `graphFamily p q M` restricts
these unions to the pairs between different blocks of a second block map `q`, as 0/1 graphs
(`ofEdges`): the candidate list that M4 hands to the decoder of M2.

**Method.** One generating-function count (`card_filter_sum_le`): for `a ≥ 0`, the subsets of `S`
of total length at most `Λ` number at most `exp (a Λ + ∑_{e ∈ S} e^{-a ℓ e})`, since each of them
has `1 ≤ e^{a Λ} ∏_{e ∈ E} e^{-a ℓ e}` and `∑_{E ⊆ S} ∏_{e ∈ E} x_e = ∏_{e ∈ S} (1 + x_e)`.

* Family 1, as in [LS]: a union over the `n!` orders. For each order
  `∑_{pairs} e^{-a·len} ≤ 2n (1 + 1/a)` (`sum_exp_len_le`); take `a = n^{-1/2}` and `Λ = n²`, so
  `log |orderFamily V (n²)| ≤ log n! + 5 n^{3/2} ≤ 7 n^{3/2}` (`log_card_orderFamily_le`).
* Families 2 and 3: all lengths `1` and `e^{-a} = t`, so for `0 < t ≤ 1` at most
  `exp (M log t⁻¹ + t |S|)` subsets of `S` have at most `M` elements (`card_filter_card_le`).
  A block with `b` vertices has at most `b²` pairs, and its count has log at most `2 √M b`
  (`log_card_small_le`): for `M = 0` the only member is `∅`; otherwise take `t = 1` if `b² ≤ M`
  and `t = √M / b` if `b² > M`. This replaces [LS]'s binomial-sum case split. Summing over the
  blocks, `log |blockFamily p M| ≤ 2 √M n` (`log_card_blockFamily_le`), and `≤ 6 n^{3/2}` at
  `M = 8n`. For the extra edges, `log |smallFamily V M| ≤ 2 M log 2n + 1`: if there are no pairs
  (`n = 1`) the only member is `∅`; otherwise take `t = 1 / |pairs V|`.

`encode_count` is [LS] Lemma 3 with `C = 14`; [LS]'s "`O(n^{7/5})` arbitrary edges" is the term
`M log 2n` before substituting `M = O(n^{7/5})`. `graphFamily_spec` packages the restricted
family for M2: 0/1 weights and no edge inside a `q`-block, the same log-count bound, and
membership of `G.residual q` whenever every edge of `G` between different `q`-blocks lies in a
union `A ∪ D ∪ R ⊆ edgesOf G` of members of the three families.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace CutQueryComplexity.InterblockDecode

open Finset
noncomputable section

/-! ## The generating-function count -/

section Count

variable {α : Type} [DecidableEq α]

/-- **Generating-function count.** For `a ≥ 0`, the subsets `E ⊆ S` with `∑_{e ∈ E} ℓ e ≤ Λ`
number at most `exp (a Λ + ∑_{e ∈ S} e^{-a ℓ e})`. -/
theorem card_filter_sum_le (S : Finset α) (ℓ : α → ℝ) (Λ : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ((S.powerset.filter fun E => ∑ e ∈ E, ℓ e ≤ Λ).card : ℝ) ≤
      Real.exp (a * Λ + ∑ e ∈ S, Real.exp (-(a * ℓ e))) := by
  have key : ∀ E ∈ S.powerset.filter (fun E => ∑ e ∈ E, ℓ e ≤ Λ),
      (1 : ℝ) ≤ Real.exp (a * Λ) * ∏ e ∈ E, Real.exp (-(a * ℓ e)) := by
    intro E hE
    have h := (mem_filter.mp hE).2
    rw [← Real.exp_sum, ← Real.exp_add]
    apply Real.one_le_exp
    rw [sum_neg_distrib, ← mul_sum]
    have := mul_nonneg ha (sub_nonneg.mpr h)
    linarith
  calc ((S.powerset.filter fun E => ∑ e ∈ E, ℓ e ≤ Λ).card : ℝ)
      = ∑ E ∈ S.powerset.filter (fun E => ∑ e ∈ E, ℓ e ≤ Λ), (1 : ℝ) := by simp
    _ ≤ ∑ E ∈ S.powerset.filter (fun E => ∑ e ∈ E, ℓ e ≤ Λ),
          Real.exp (a * Λ) * ∏ e ∈ E, Real.exp (-(a * ℓ e)) := sum_le_sum key
    _ ≤ ∑ E ∈ S.powerset, Real.exp (a * Λ) * ∏ e ∈ E, Real.exp (-(a * ℓ e)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = Real.exp (a * Λ) * ∏ e ∈ S, (1 + Real.exp (-(a * ℓ e))) := by
        rw [prod_one_add, mul_sum]
    _ ≤ Real.exp (a * Λ) * ∏ e ∈ S, Real.exp (Real.exp (-(a * ℓ e))) := by
        gcongr with e he
        linarith [Real.add_one_le_exp (Real.exp (-(a * ℓ e)))]
    _ = Real.exp (a * Λ + ∑ e ∈ S, Real.exp (-(a * ℓ e))) := by
        rw [← Real.exp_sum, ← Real.exp_add]

/-- **Small subsets.** For `0 < t ≤ 1`, the subsets of `S` with at most `M` elements number at
most `exp (M log t⁻¹ + t |S|)`. -/
theorem card_filter_card_le (S : Finset α) (M : ℕ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ((S.powerset.filter fun E => E.card ≤ M).card : ℝ) ≤
      Real.exp (M * Real.log t⁻¹ + t * S.card) := by
  have ha : 0 ≤ Real.log t⁻¹ := Real.log_nonneg ((one_le_inv₀ ht0).mpr ht1)
  have h := card_filter_sum_le S (fun _ => (1 : ℝ)) M ha
  have hfilt : (S.powerset.filter fun E => ∑ e ∈ E, (fun _ => (1 : ℝ)) e ≤ (M : ℝ)) =
      S.powerset.filter fun E => E.card ≤ M := by
    refine filter_congr fun E _ => ?_
    simp only [sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
  have hexp : Real.exp (-(Real.log t⁻¹ * 1)) = t := by
    rw [mul_one, Real.log_inv, neg_neg, Real.exp_log ht0]
  rw [hfilt, hexp, sum_const, nsmul_eq_mul] at h
  calc ((S.powerset.filter fun E => E.card ≤ M).card : ℝ)
      ≤ Real.exp (Real.log t⁻¹ * M + S.card * t) := h
    _ = Real.exp (M * Real.log t⁻¹ + t * S.card) := by ring_nf

/-- The `1` in `e ≤ exp` form: a family with at most `e^X` members and a member has log size at
most `X`. -/
theorem log_card_le_of_le {s : Finset α} (hs : s.Nonempty) {X : ℝ} (h : (s.card : ℝ) ≤ Real.exp X) :
    Real.log s.card ≤ X :=
  (Real.log_le_log (by exact_mod_cast hs.card_pos) h).trans_eq (Real.log_exp X)

/-- `(k + 1).choose 2 ≤ k²`: a set of `k` elements has at most `k²` unordered pairs. -/
theorem card_sym2_le_sq (s : Finset α) : s.sym2.card ≤ s.card ^ 2 := by
  rw [card_sym2, Nat.choose_two_right, Nat.add_sub_cancel]
  apply Nat.div_le_of_le_mul
  nlinarith [Nat.le_mul_self s.card]

/-- **Per block.** If `|S| ≤ b²`, the subsets of `S` with at most `M` elements have log count at
most `2 √M b`. -/
theorem log_card_small_le (S : Finset α) {b : ℕ} (hS : S.card ≤ b ^ 2) (M : ℕ) :
    Real.log ((S.powerset.filter fun E => E.card ≤ M).card) ≤ 2 * Real.sqrt M * b := by
  have hne : (S.powerset.filter fun E => E.card ≤ M).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by simp⟩⟩
  have hSR : (S.card : ℝ) ≤ (b : ℝ) ^ 2 := by exact_mod_cast hS
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hM0 : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    have h1 : (S.powerset.filter fun E => E.card ≤ 0).card ≤ 1 := by
      refine card_le_one.mpr fun E hE F hF => ?_
      simp only [mem_filter, nonpos_iff_eq_zero, card_eq_zero] at hE hF
      rw [hE.2, hF.2]
    have : Real.log ((S.powerset.filter fun E => E.card ≤ 0).card) ≤ 0 :=
      Real.log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast h1)
    simpa using this
  by_cases hbM : (b : ℝ) ^ 2 ≤ M
  · have h := card_filter_card_le S M (t := 1) one_pos le_rfl
    simp only [inv_one, Real.log_one, mul_zero, zero_add, one_mul] at h
    have hlog := log_card_le_of_le hne h
    have hb : (b : ℝ) ≤ Real.sqrt M := Real.le_sqrt_of_sq_le hbM
    nlinarith
  · push Not at hbM
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    have hsqM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hMpos
    have hbpos : (0 : ℝ) < b := by
      rcases hb0.lt_or_eq with h | h
      · exact h
      · rw [← h] at hbM; norm_num at hbM; linarith
    have hsqb : Real.sqrt M < b := (Real.sqrt_lt' hbpos).mpr hbM
    have ht0 : 0 < Real.sqrt M / b := div_pos hsqM hbpos
    have ht1 : Real.sqrt M / b ≤ 1 := (div_le_one hbpos).mpr hsqb.le
    have h := card_filter_card_le S M ht0 ht1
    have hlog := log_card_le_of_le hne h
    have hl : Real.log (Real.sqrt M / b)⁻¹ ≤ (Real.sqrt M / b)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr ht0)
    have hsq : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hMpos.le
    have hMt : (M : ℝ) * (Real.sqrt M / b)⁻¹ = Real.sqrt M * b := by
      rw [inv_div, mul_div_assoc', div_eq_iff hsqM.ne']
      linear_combination (b : ℝ) * hsq.symm
    have hts : Real.sqrt M / b * S.card ≤ Real.sqrt M * b := by
      calc Real.sqrt M / b * S.card ≤ Real.sqrt M / b * (b : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hSR ht0.le
        _ = Real.sqrt M * b := by field_simp
    have hMl := mul_le_mul_of_nonneg_left hl hMpos.le
    nlinarith

end Count

/-! ## Edge sets -/

section Edges

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The non-diagonal pairs: the possible edges of a simple graph on `V`. -/
def pairs (V : Type) [Fintype V] [DecidableEq V] : Finset (Sym2 V) :=
  univ.filter fun e => ¬e.IsDiag

theorem mk_mem_pairs {u v : V} : s(u, v) ∈ pairs V ↔ u ≠ v := by
  simp [pairs]

theorem card_pairs_le : (pairs V).card ≤ Fintype.card V ^ 2 := by
  calc (pairs V).card ≤ (univ : Finset V).sym2.card :=
        card_le_card fun e _ => mem_sym2_iff.mpr fun _ _ => mem_univ _
    _ ≤ (univ : Finset V).card ^ 2 := card_sym2_le_sq _
    _ = Fintype.card V ^ 2 := by rw [card_univ]

/-! ### Family 1: bounded total length in some order -/

/-- The distance `|i - j|` of two natural numbers. -/
def gap (i j : ℕ) : ℕ := i - j + (j - i)

theorem gap_comm (i j : ℕ) : gap i j = gap j i := by unfold gap; omega

/-- The length `|π u - π v|` of the pair `uv` in the order `π`. -/
def len (π : V ≃ Fin (Fintype.card V)) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun u v => gap (π u) (π v), fun _ _ => gap_comm _ _⟩

@[simp] theorem len_mk (π : V ≃ Fin (Fintype.card V)) (u v : V) :
    len π s(u, v) = gap (π u) (π v) := rfl

/-- **[LS] family 1**: edge sets admitting an order `π` with `∑_{uv ∈ E} |π u - π v| ≤ Λ`.
The families are irreducible, so that concrete instances never evaluate them; their values are
the `_eq` lemmas. -/
@[irreducible] def orderFamily (V : Type) [Fintype V] [DecidableEq V] (Λ : ℕ) :
    Finset (Finset (Sym2 V)) :=
  (pairs V).powerset.filter fun E => ∃ π : V ≃ Fin (Fintype.card V), ∑ e ∈ E, len π e ≤ Λ

theorem orderFamily_eq (Λ : ℕ) : orderFamily V Λ =
    (pairs V).powerset.filter fun E => ∃ π : V ≃ Fin (Fintype.card V), ∑ e ∈ E, len π e ≤ Λ := by
  unfold orderFamily; rfl

theorem mem_orderFamily {Λ : ℕ} {E : Finset (Sym2 V)} :
    E ∈ orderFamily V Λ ↔
      E ⊆ pairs V ∧ ∃ π : V ≃ Fin (Fintype.card V), ∑ e ∈ E, len π e ≤ Λ := by
  simp [orderFamily_eq]

theorem empty_mem_orderFamily (Λ : ℕ) : (∅ : Finset (Sym2 V)) ∈ orderFamily V Λ :=
  mem_orderFamily.mpr ⟨empty_subset _, Fintype.equivFin V, by simp⟩

/-- A geometric sum: `∑_{k < m} r^k ≤ (1 - r)⁻¹` for `0 ≤ r < 1`. -/
theorem geom_sum_le_inv {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (m : ℕ) :
    ∑ k ∈ range m, r ^ k ≤ (1 - r)⁻¹ := by
  rw [← one_div, le_div_iff₀ (sub_pos.mpr h1), geom_sum_mul_neg]
  linarith [pow_nonneg h0 m]

/-- Distances from one point of `Fin n`: `∑_j r^{|i - j|} ≤ 2 (1 - r)⁻¹`. -/
theorem sum_fin_dist_le {n : ℕ} (i : Fin n) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    ∑ j : Fin n, r ^ gap i j ≤ 2 * (1 - r)⁻¹ := by
  rw [Fin.sum_univ_eq_sum_range (fun j => r ^ gap i j) n]
  have hi : (i : ℕ) + 1 ≤ n := i.isLt
  rw [← sum_range_add_sum_Ico _ hi]
  have e1 : ∑ j ∈ range ((i : ℕ) + 1), r ^ gap i j = ∑ j ∈ range ((i : ℕ) + 1), r ^ j := by
    rw [← sum_range_reflect (fun j => r ^ j) ((i : ℕ) + 1)]
    refine sum_congr rfl fun j hj => ?_
    have : j < (i : ℕ) + 1 := mem_range.mp hj
    congr 1
    unfold gap
    omega
  have e2 : ∑ j ∈ Ico ((i : ℕ) + 1) n, r ^ gap i j ≤
      ∑ k ∈ range (n - ((i : ℕ) + 1)), r ^ k := by
    rw [sum_Ico_eq_sum_range]
    refine sum_le_sum fun k _ => ?_
    exact pow_le_pow_of_le_one h0 h1.le (by unfold gap; omega)
  rw [e1]
  linarith [geom_sum_le_inv h0 h1 ((i : ℕ) + 1), geom_sum_le_inv h0 h1 (n - ((i : ℕ) + 1))]

/-- `(1 - e^{-a})⁻¹ ≤ 1 + 1/a` for `a > 0`, since `e^a ≥ 1 + a`. -/
theorem inv_one_sub_exp_le {a : ℝ} (ha : 0 < a) : (1 - Real.exp (-a))⁻¹ ≤ 1 + 1 / a := by
  set x := Real.exp (-a)
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hax : (a + 1) * x ≤ 1 := by
    calc (a + 1) * x ≤ Real.exp a * x :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp a]) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr hx1)]
  have h2 : x ≤ (1 - x) / a := by rw [le_div_iff₀ ha]; linarith
  have e : (1 + 1 / a) * (1 - x) = (1 - x) + (1 - x) / a := by ring
  rw [e]
  linarith

/-- **The weight of all pairs in one order**: `∑_{e ∈ pairs V} e^{-a·len π e} ≤ 2n (1 + 1/a)`. -/
theorem sum_exp_len_le (π : V ≃ Fin (Fintype.card V)) {a : ℝ} (ha : 0 < a) :
    ∑ e ∈ pairs V, Real.exp (-(a * (len π e : ℝ))) ≤ 2 * Fintype.card V * (1 + 1 / a) := by
  have hr0 : 0 ≤ Real.exp (-a) := (Real.exp_pos _).le
  have hr1 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpow : ∀ d : ℕ, Real.exp (-(a * d)) = Real.exp (-a) ^ d := fun d => by
    rw [← Real.exp_nat_mul]; ring_nf
  have hsub : pairs V ⊆ (univ : Finset (V × V)).image fun x => s(x.1, x.2) := by
    intro e _
    induction e using Sym2.ind with
    | h u v => exact mem_image.mpr ⟨(u, v), mem_univ _, rfl⟩
  calc ∑ e ∈ pairs V, Real.exp (-(a * (len π e : ℝ)))
      ≤ ∑ e ∈ (univ : Finset (V × V)).image (fun x => s(x.1, x.2)),
          Real.exp (-(a * (len π e : ℝ))) :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le
    _ ≤ ∑ x : V × V, Real.exp (-(a * (len π s(x.1, x.2) : ℝ))) :=
        sum_image_le_of_nonneg fun _ _ => (Real.exp_pos _).le
    _ = ∑ i : Fin (Fintype.card V), ∑ j : Fin (Fintype.card V),
          Real.exp (-a) ^ gap i j := by
        rw [Fintype.sum_prod_type]
        simp only [len_mk, hpow]
        refine Fintype.sum_equiv π _ _ fun u => ?_
        exact Fintype.sum_equiv π _ _ fun _ => rfl
    _ ≤ ∑ _i : Fin (Fintype.card V), 2 * (1 - Real.exp (-a))⁻¹ :=
        sum_le_sum fun i _ => sum_fin_dist_le i hr0 hr1
    _ = 2 * Fintype.card V * (1 - Real.exp (-a))⁻¹ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ 2 * Fintype.card V * (1 + 1 / a) := by
        gcongr
        exact inv_one_sub_exp_le ha

/-- **Family 1 count**: `|orderFamily V Λ| ≤ n! · exp (a Λ + 2n (1 + 1/a))` for every `a > 0`. -/
theorem card_orderFamily_le (Λ : ℕ) {a : ℝ} (ha : 0 < a) :
    ((orderFamily V Λ).card : ℝ) ≤
      (Fintype.card V).factorial * Real.exp (a * Λ + 2 * Fintype.card V * (1 + 1 / a)) := by
  have hsub : orderFamily V Λ ⊆ (univ : Finset (V ≃ Fin (Fintype.card V))).biUnion fun π =>
      (pairs V).powerset.filter fun E => ∑ e ∈ E, (len π e : ℝ) ≤ Λ := by
    intro E hE
    obtain ⟨hE, π, hπ⟩ := mem_orderFamily.mp hE
    refine mem_biUnion.mpr ⟨π, mem_univ _, mem_filter.mpr ⟨mem_powerset.mpr hE, ?_⟩⟩
    exact_mod_cast hπ
  have hcard := (card_le_card hsub).trans card_biUnion_le
  calc ((orderFamily V Λ).card : ℝ)
      ≤ ∑ π : V ≃ Fin (Fintype.card V),
          (((pairs V).powerset.filter fun E => ∑ e ∈ E, (len π e : ℝ) ≤ Λ).card : ℝ) := by
        exact_mod_cast hcard
    _ ≤ ∑ _π : V ≃ Fin (Fintype.card V),
          Real.exp (a * Λ + 2 * Fintype.card V * (1 + 1 / a)) := by
        refine sum_le_sum fun π _ => (card_filter_sum_le _ _ _ ha.le).trans ?_
        exact Real.exp_le_exp.mpr (by linarith [sum_exp_len_le π ha])
    _ = (Fintype.card V).factorial * Real.exp (a * Λ + 2 * Fintype.card V * (1 + 1 / a)) := by
        rw [sum_const, card_univ, Fintype.card_equiv (Fintype.equivFin V), nsmul_eq_mul]

/-- `n^{3/2} = n √n`. -/
theorem rpow_three_halves_eq (x : ℕ) : (x : ℝ) ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add' (Nat.cast_nonneg x) (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]

/-- `log x ≤ 2 √x` for `x > 0`. -/
theorem log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h
  linarith

/-- **[LS] family 1**: `log |orderFamily V (n²)| ≤ 7 n^{3/2}`. -/
theorem log_card_orderFamily_le (hn : 1 ≤ Fintype.card V) :
    Real.log (orderFamily V (Fintype.card V ^ 2)).card ≤
      7 * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) := by
  obtain ⟨n, hndef⟩ : ∃ n, n = Fintype.card V := ⟨_, rfl⟩
  rw [← hndef] at hn ⊢
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  have h := card_orderFamily_le (V := V) (Fintype.card V ^ 2) (a := (Real.sqrt n)⁻¹)
    (by positivity)
  rw [← hndef] at h
  have hne : (orderFamily V (n ^ 2)).Nonempty := ⟨∅, empty_mem_orderFamily _⟩
  have hpos : (0 : ℝ) < (orderFamily V (n ^ 2)).card := by exact_mod_cast hne.card_pos
  have hlog := Real.log_le_log hpos h
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hfact : Real.log (n.factorial : ℝ) ≤ 2 * (n * Real.sqrt n) := by
    have h1 : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 := log_le_two_sqrt hn0
    nlinarith
  have e1 : (Real.sqrt n)⁻¹ * ((n ^ 2 : ℕ) : ℝ) = n * Real.sqrt n := by
    push_cast
    rw [inv_mul_eq_div, div_eq_iff (by positivity)]
    linear_combination (n : ℝ) * hsq.symm
  have e2 : 1 / (Real.sqrt n)⁻¹ = Real.sqrt n := by simp
  rw [e1, e2] at hlog
  rw [rpow_three_halves_eq]
  nlinarith

/-! ### Family 2: at most `M` edges inside each block -/

variable {B : Type} [Fintype B] [DecidableEq B]

/-- The pairs with both ends in block `β`. -/
def blockPairs (p : V → B) (β : B) : Finset (Sym2 V) :=
  (pairs V).filter fun e => e.map p = s(β, β)

/-- The pairs inside some block. -/
def inPairs (p : V → B) : Finset (Sym2 V) :=
  (pairs V).filter fun e => (e.map p).IsDiag

/-- **[LS] family 2**: edge sets inside the blocks of `p` with at most `M` edges in each block. -/
@[irreducible] def blockFamily (p : V → B) (M : ℕ) : Finset (Finset (Sym2 V)) :=
  (inPairs p).powerset.filter fun E => ∀ β, (E.filter fun e => e.map p = s(β, β)).card ≤ M

theorem blockFamily_eq (p : V → B) (M : ℕ) : blockFamily p M =
    (inPairs p).powerset.filter fun E => ∀ β, (E.filter fun e => e.map p = s(β, β)).card ≤ M := by
  unfold blockFamily; rfl

theorem mk_mem_inPairs {p : V → B} {u v : V} : s(u, v) ∈ inPairs p ↔ u ≠ v ∧ p u = p v := by
  simp [inPairs, pairs]

theorem mk_map_eq_iff {p : V → B} {u v : V} {β : B} :
    s(u, v).map p = s(β, β) ↔ p u = β ∧ p v = β := by
  simp only [Sym2.map_mk, Sym2.eq_iff]
  tauto

theorem mem_blockFamily {p : V → B} {M : ℕ} {E : Finset (Sym2 V)} :
    E ∈ blockFamily p M ↔
      E ⊆ inPairs p ∧ ∀ β, (E.filter fun e => e.map p = s(β, β)).card ≤ M := by
  simp [blockFamily_eq]

theorem empty_mem_blockFamily (p : V → B) (M : ℕ) : (∅ : Finset (Sym2 V)) ∈ blockFamily p M :=
  mem_blockFamily.mpr ⟨empty_subset _, fun _ => by simp⟩

theorem blockPairs_subset (p : V → B) (β : B) :
    blockPairs p β ⊆ (univ.filter fun v => p v = β).sym2 := by
  intro e he
  rw [mem_sym2_iff]
  intro v hv
  have he' := (mem_filter.mp he).2
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have : p v ∈ e.map p := Sym2.mem_map.mpr ⟨v, hv, rfl⟩
  rw [he'] at this
  exact (Sym2.mem_iff.mp this).elim id id

/-- The local family of block `β`. -/
abbrev localFamily (p : V → B) (M : ℕ) (β : B) : Finset (Finset (Sym2 V)) :=
  (blockPairs p β).powerset.filter fun E => E.card ≤ M

/-- Splitting by blocks is injective on the family: `|blockFamily p M| ≤ ∏_β |localFamily β|`. -/
theorem card_blockFamily_le (p : V → B) (M : ℕ) :
    (blockFamily p M).card ≤ ∏ β, (localFamily p M β).card := by
  rw [← Fintype.card_piFinset]
  refine card_le_card_of_injOn (fun E β => E.filter fun e => e.map p = s(β, β)) ?_ ?_
  · intro E hE
    obtain ⟨hsub, hcard⟩ := mem_blockFamily.mp hE
    refine Fintype.mem_piFinset.mpr fun β => mem_filter.mpr ⟨mem_powerset.mpr ?_, hcard β⟩
    intro e he
    obtain ⟨heE, hβ⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨(mem_filter.mp (hsub heE)).1, hβ⟩
  · intro E hE F hF h
    have key : ∀ {E F : Finset (Sym2 V)}, E ∈ (blockFamily p M : Set (Finset (Sym2 V))) →
        (fun β => E.filter fun e => e.map p = s(β, β)) =
          (fun β => F.filter fun e => e.map p = s(β, β)) → E ⊆ F := by
      intro E F hE h e he
      have hin := (mem_blockFamily.mp hE).1 he
      induction e using Sym2.ind with
      | h u v =>
        have hβ : s(u, v).map p = s(p u, p u) :=
          mk_map_eq_iff.mpr ⟨rfl, ((mk_mem_inPairs.mp hin).2).symm⟩
        have : s(u, v) ∈ E.filter fun e => e.map p = s(p u, p u) := mem_filter.mpr ⟨he, hβ⟩
        rw [congrFun h (p u)] at this
        exact (mem_filter.mp this).1
    exact Subset.antisymm (key hE h) (key hF h.symm)

/-- **[LS] family 2**: `log |blockFamily p M| ≤ 2 √M n`. -/
theorem log_card_blockFamily_le (p : V → B) (M : ℕ) :
    Real.log (blockFamily p M).card ≤ 2 * Real.sqrt M * Fintype.card V := by
  have hloc : ∀ β, (localFamily p M β).Nonempty := fun β =>
    ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by simp⟩⟩
  have hpos : (0 : ℝ) < (blockFamily p M).card := by
    exact_mod_cast card_pos.mpr ⟨∅, empty_mem_blockFamily p M⟩
  calc Real.log (blockFamily p M).card
      ≤ Real.log (∏ β, ((localFamily p M β).card : ℝ)) :=
        Real.log_le_log hpos (by exact_mod_cast card_blockFamily_le p M)
    _ = ∑ β, Real.log ((localFamily p M β).card : ℝ) := by
        rw [Real.log_prod]
        intro β _
        exact_mod_cast (hloc β).card_pos.ne'
    _ ≤ ∑ β, 2 * Real.sqrt M * ((univ.filter fun v => p v = β).card : ℝ) :=
        sum_le_sum fun β _ => log_card_small_le _
          ((card_le_card (blockPairs_subset p β)).trans (card_sym2_le_sq _)) M
    _ = 2 * Real.sqrt M * Fintype.card V := by
        rw [← mul_sum]
        congr 1
        have h := card_eq_sum_card_fiberwise (s := (univ : Finset V)) (t := (univ : Finset B))
          (f := p) fun v _ => mem_univ (p v)
        rw [card_univ] at h
        exact_mod_cast h.symm

/-- **[LS] family 2 at `M = 8n`**: `log |blockFamily p (8n)| ≤ 6 n^{3/2}`. -/
theorem log_card_blockFamily_eight_le (p : V → B) :
    Real.log (blockFamily p (8 * Fintype.card V)).card ≤
      6 * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) := by
  have h := log_card_blockFamily_le p (8 * Fintype.card V)
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hsq : Real.sqrt ((8 * Fintype.card V : ℕ) : ℝ) ≤ 3 * Real.sqrt (Fintype.card V) := by
    have h9 : Real.sqrt (9 * (Fintype.card V : ℝ)) = 3 * Real.sqrt (Fintype.card V) := by
      rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [← h9]
    push_cast
    exact Real.sqrt_le_sqrt (by linarith)
  rw [rpow_three_halves_eq]
  nlinarith

/-! ### Family 3: at most `M` arbitrary edges -/

/-- **[LS]'s extra edges**: arbitrary edge sets with at most `M` edges. -/
@[irreducible] def smallFamily (V : Type) [Fintype V] [DecidableEq V] (M : ℕ) :
    Finset (Finset (Sym2 V)) :=
  (pairs V).powerset.filter fun E => E.card ≤ M

theorem smallFamily_eq (M : ℕ) :
    smallFamily V M = (pairs V).powerset.filter fun E => E.card ≤ M := by
  unfold smallFamily; rfl

theorem mem_smallFamily {M : ℕ} {E : Finset (Sym2 V)} :
    E ∈ smallFamily V M ↔ E ⊆ pairs V ∧ E.card ≤ M := by
  simp [smallFamily_eq]

theorem empty_mem_smallFamily (M : ℕ) : (∅ : Finset (Sym2 V)) ∈ smallFamily V M :=
  mem_smallFamily.mpr ⟨empty_subset _, by simp⟩

/-- `log |smallFamily V M| ≤ 2 M log 2n + 1`. -/
theorem log_card_smallFamily_le (hn : 1 ≤ Fintype.card V) (M : ℕ) :
    Real.log (smallFamily V M).card ≤ 2 * M * Real.log (2 * Fintype.card V) + 1 := by
  have hn1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hl2 : 0 ≤ Real.log (2 * Fintype.card V) := Real.log_nonneg (by linarith)
  have hne : (smallFamily V M).Nonempty := ⟨∅, empty_mem_smallFamily M⟩
  rcases Nat.eq_zero_or_pos (pairs V).card with hP | hP
  · have h1 : (smallFamily V M).card ≤ 1 := by
      refine card_le_one.mpr fun E hE F hF => ?_
      have hE' := (mem_smallFamily.mp hE).1
      have hF' := (mem_smallFamily.mp hF).1
      rw [card_eq_zero] at hP
      rw [hP, subset_empty] at hE' hF'
      rw [hE', hF']
    have : Real.log (smallFamily V M).card ≤ 0 :=
      Real.log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast h1)
    have : (0 : ℝ) ≤ 2 * M * Real.log (2 * Fintype.card V) := by positivity
    linarith
  · have hPR : (0 : ℝ) < (pairs V).card := by exact_mod_cast hP
    have ht1 : ((pairs V).card : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hP)
    have h := card_filter_card_le (pairs V) M (inv_pos.mpr hPR) ht1
    rw [← smallFamily_eq] at h
    rw [inv_inv, inv_mul_cancel₀ hPR.ne'] at h
    have hlog := log_card_le_of_le hne h
    have hP2 : ((pairs V).card : ℝ) ≤ (2 * Fintype.card V) ^ 2 := by
      have : ((pairs V).card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by exact_mod_cast card_pairs_le
      nlinarith
    have hlP : Real.log (pairs V).card ≤ 2 * Real.log (2 * Fintype.card V) := by
      have := Real.log_le_log hPR hP2
      rw [Real.log_pow] at this
      push_cast at this
      linarith
    have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    nlinarith

/-! ### The union -/

/-- **[LS] Lemma 3, the union**: `A ∪ D ∪ R` with `A` in family 1 at `Λ = n²`, `D` in family 2 at
`8n` edges per block, and `R` an arbitrary set of at most `M` edges. -/
@[irreducible] def unionFamily (p : V → B) (M : ℕ) : Finset (Finset (Sym2 V)) :=
  ((orderFamily V (Fintype.card V ^ 2) ×ˢ blockFamily p (8 * Fintype.card V)) ×ˢ
    smallFamily V M).image fun x => x.1.1 ∪ x.1.2 ∪ x.2

theorem unionFamily_eq (p : V → B) (M : ℕ) : unionFamily p M =
    ((orderFamily V (Fintype.card V ^ 2) ×ˢ blockFamily p (8 * Fintype.card V)) ×ˢ
      smallFamily V M).image fun x => x.1.1 ∪ x.1.2 ∪ x.2 := by
  unfold unionFamily; rfl

theorem union_mem_unionFamily {p : V → B} {M : ℕ} {A D R : Finset (Sym2 V)}
    (hA : A ∈ orderFamily V (Fintype.card V ^ 2)) (hD : D ∈ blockFamily p (8 * Fintype.card V))
    (hR : R ∈ smallFamily V M) : A ∪ D ∪ R ∈ unionFamily p M :=
  unionFamily_eq p M ▸ mem_image.mpr ⟨((A, D), R), mem_product.mpr ⟨mem_product.mpr ⟨hA, hD⟩, hR⟩, rfl⟩

theorem unionFamily_nonempty (p : V → B) (M : ℕ) : (unionFamily p M).Nonempty :=
  ⟨_, union_mem_unionFamily (empty_mem_orderFamily _) (empty_mem_blockFamily p _)
    (empty_mem_smallFamily M)⟩

/-- **The union**: `log |unionFamily p M| ≤ 14 (n^{3/2} + M log 2n)`. -/
theorem log_card_unionFamily_le (p : V → B) (M : ℕ) (hn : 1 ≤ Fintype.card V) :
    Real.log (unionFamily p M).card ≤
      14 * ((Fintype.card V : ℝ) ^ (3 / 2 : ℝ) + M * Real.log (2 * Fintype.card V)) := by
  have h1 : (orderFamily V (Fintype.card V ^ 2)).Nonempty := ⟨∅, empty_mem_orderFamily _⟩
  have h2 : (blockFamily p (8 * Fintype.card V)).Nonempty := ⟨∅, empty_mem_blockFamily p _⟩
  have h3 : (smallFamily V M).Nonempty := ⟨∅, empty_mem_smallFamily M⟩
  have hcard : (unionFamily p M).card ≤ (orderFamily V (Fintype.card V ^ 2)).card *
      (blockFamily p (8 * Fintype.card V)).card * (smallFamily V M).card := by
    rw [unionFamily_eq]
    refine card_image_le.trans ?_
    rw [card_product, card_product]
  have hpos : (0 : ℝ) < (unionFamily p M).card := by
    exact_mod_cast (unionFamily_nonempty p M).card_pos
  have hlog := Real.log_le_log hpos (by exact_mod_cast hcard :
    ((unionFamily p M).card : ℝ) ≤ (orderFamily V (Fintype.card V ^ 2)).card *
      (blockFamily p (8 * Fintype.card V)).card * (smallFamily V M).card)
  rw [Real.log_mul (by positivity) (by exact_mod_cast h3.card_pos.ne'),
    Real.log_mul (by exact_mod_cast h1.card_pos.ne') (by exact_mod_cast h2.card_pos.ne')] at hlog
  have l1 := log_card_orderFamily_le hn
  have l2 := log_card_blockFamily_eight_le p
  have l3 := log_card_smallFamily_le hn M
  have hn1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hrp : 1 ≤ (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) := by
    rw [rpow_three_halves_eq]
    nlinarith [Real.one_le_sqrt.mpr hn1]
  have hl : 0 ≤ (M : ℝ) * Real.log (2 * Fintype.card V) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))
  nlinarith

/-- **[LS] Lemma 3.** There is `C` such that for every `V` with `n ≥ 1`, every block map `p` and
every `M`: the graphs admitting an order with total edge length at most `n²` number at most
`e^{C n^{3/2}}`; the graphs inside the blocks of `p` with at most `8n` edges per block number at
most `e^{C n^{3/2}}`; and the unions of one of each with at most `M` arbitrary further edges
number at most `e^{C (n^{3/2} + M log 2n)}`. -/
theorem encode_count :
    ∃ C : ℝ, 0 < C ∧ ∀ (V B : Type) [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
      (p : V → B) (M : ℕ), 1 ≤ Fintype.card V →
      Real.log (orderFamily V (Fintype.card V ^ 2)).card ≤
          C * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) ∧
        Real.log (blockFamily p (8 * Fintype.card V)).card ≤
          C * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) ∧
        Real.log (unionFamily p M).card ≤
          C * ((Fintype.card V : ℝ) ^ (3 / 2 : ℝ) + M * Real.log (2 * Fintype.card V)) := by
  refine ⟨14, by norm_num, fun V B _ _ _ _ p M hn => ⟨?_, ?_, log_card_unionFamily_le p M hn⟩⟩
  · have h := log_card_orderFamily_le (V := V) hn
    have : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) := by positivity
    linarith
  · have h := log_card_blockFamily_eight_le (V := V) p
    have : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) := by positivity
    linarith

end Edges

/-! ## As 0/1 graphs: the candidate list for M2 -/

section Graphs

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The 0/1 graph with edge set `E`. -/
def ofEdges (E : Finset (Sym2 V)) : WeightedGraph V where
  w u v := if s(u, v) ∈ E ∧ u ≠ v then 1 else 0
  symm u v := if_congr (and_congr (by rw [Sym2.eq_swap]) ne_comm) rfl rfl
  nonneg u v := by split_ifs <;> norm_num
  diag v := by simp

theorem ofEdges_w (E : Finset (Sym2 V)) (u v : V) :
    (ofEdges E).w u v = if s(u, v) ∈ E ∧ u ≠ v then 1 else 0 := rfl

theorem ofEdges_unweighted (E : Finset (Sym2 V)) : AllPairsAudit.Unweighted (ofEdges E) := by
  intro u v
  rw [ofEdges_w]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The weight of a pair. -/
def pairWeight (G : WeightedGraph V) : Sym2 V → ℝ :=
  Sym2.lift ⟨G.w, G.symm⟩

/-- The edge set of a graph: the pairs of weight `1`. -/
def edgesOf (G : WeightedGraph V) : Finset (Sym2 V) :=
  (pairs V).filter fun e => pairWeight G e = 1

theorem mk_mem_edgesOf {G : WeightedGraph V} {u v : V} :
    s(u, v) ∈ edgesOf G ↔ u ≠ v ∧ G.w u v = 1 := by
  rw [edgesOf, mem_filter, mk_mem_pairs]
  rfl

/-- A 0/1 graph is the graph of its edge set. -/
theorem ofEdges_edgesOf {G : WeightedGraph V} (hG : AllPairsAudit.Unweighted G) :
    ofEdges (edgesOf G) = G := by
  ext u v
  simp only [ofEdges_w, mk_mem_edgesOf]
  by_cases huv : u = v
  · subst huv
    simp [G.diag]
  · rcases hG u v with h | h <;> simp [huv, h]

/-- The edge set of the graph of an edge set of non-diagonal pairs is that edge set. -/
theorem edgesOf_ofEdges {E : Finset (Sym2 V)} (hE : E ⊆ pairs V) : edgesOf (ofEdges E) = E := by
  ext e
  induction e using Sym2.ind with
  | h u v =>
    rw [mk_mem_edgesOf, ofEdges_w]
    by_cases huv : u = v
    · subst huv
      exact ⟨fun h => absurd rfl h.1, fun h => absurd rfl (mk_mem_pairs.mp (hE h))⟩
    · by_cases he : s(u, v) ∈ E <;> simp [he, huv]

/-- The pairs between different blocks of `q`. -/
def crossPairs {Q : Type} [DecidableEq Q] (q : V → Q) : Finset (Sym2 V) :=
  (pairs V).filter fun e => ¬(e.map q).IsDiag

theorem mk_mem_crossPairs {Q : Type} [DecidableEq Q] {q : V → Q} {u v : V} :
    s(u, v) ∈ crossPairs q ↔ u ≠ v ∧ q u ≠ q v := by
  simp [crossPairs, pairs]

/-- The edges of the interblock graph are the edges between different blocks. -/
theorem edgesOf_residual {Q : Type} [DecidableEq Q] (q : V → Q) (G : WeightedGraph V) :
    edgesOf (G.residual q) = edgesOf G ∩ crossPairs q := by
  ext e
  induction e using Sym2.ind with
  | h u v =>
    rw [mem_inter, mk_mem_edgesOf, mk_mem_edgesOf, mk_mem_crossPairs]
    change u ≠ v ∧ (if q u = q v then 0 else G.w u v) = 1 ↔ _
    by_cases h : q u = q v
    · simp [h]
    · simp only [h, ite_false, ne_eq, not_false_eq_true, and_true]
      exact ⟨fun h' => ⟨h', h'.1⟩, fun h' => h'.1⟩

variable {B Q : Type} [Fintype B] [DecidableEq B] [DecidableEq Q]

open Classical in
/-- **The candidate list for M2**: the members of `unionFamily p M` restricted to the pairs
between different blocks of `q`, as 0/1 graphs. -/
@[irreducible] def graphFamily (p : V → B) (q : V → Q) (M : ℕ) : Finset (WeightedGraph V) :=
  (unionFamily p M).image fun E => ofEdges (E ∩ crossPairs q)

open Classical in
theorem graphFamily_eq (p : V → B) (q : V → Q) (M : ℕ) :
    graphFamily p q M = (unionFamily p M).image fun E => ofEdges (E ∩ crossPairs q) := by
  unfold graphFamily; rfl

/-- **[LS] Lemma 3, as used with Lemma 2.** For `n ≥ 1`, every block maps `p` and `q` and every
`M`:
* every member of `graphFamily p q M` has 0/1 weights and no edge inside a `q`-block (the
  hypothesis of `interblock_decode`);
* `log |graphFamily p q M| ≤ 14 (n^{3/2} + M log 2n)`;
* `G.residual q` belongs to it for every simple graph `G` whose edges between different
  `q`-blocks lie in a union `A ∪ D ∪ R` of edges of `G`, with `A` in family 1, `D` in family 2
  for the blocks of `p`, and `R` at most `M` further edges. -/
theorem graphFamily_spec (p : V → B) (q : V → Q) (M : ℕ) (hn : 1 ≤ Fintype.card V) :
    (∀ F ∈ graphFamily p q M, AllPairsAudit.Unweighted F ∧ ∀ u v, q u = q v → F.w u v = 0) ∧
    Real.log (graphFamily p q M).card ≤
      14 * ((Fintype.card V : ℝ) ^ (3 / 2 : ℝ) + M * Real.log (2 * Fintype.card V)) ∧
    ∀ G : WeightedGraph V, AllPairsAudit.Unweighted G →
      ∀ A ∈ orderFamily V (Fintype.card V ^ 2), ∀ D ∈ blockFamily p (8 * Fintype.card V),
        ∀ R ∈ smallFamily V M, A ∪ D ∪ R ⊆ edgesOf G → edgesOf G ∩ crossPairs q ⊆ A ∪ D ∪ R →
          G.residual q ∈ graphFamily p q M := by
  classical
  rw [graphFamily_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro F hF
    obtain ⟨E, -, rfl⟩ := mem_image.mp hF
    refine ⟨ofEdges_unweighted _, fun u v huv => ?_⟩
    rw [ofEdges_w, ite_eq_right_iff]
    rintro ⟨he, hne⟩
    exact absurd huv (mk_mem_crossPairs.mp (mem_inter.mp he).2).2
  · have hne := (unionFamily_nonempty p M).image fun E => ofEdges (E ∩ crossPairs q)
    have hpos := hne.card_pos
    have hle : (((unionFamily p M).image fun E => ofEdges (E ∩ crossPairs q)).card : ℝ) ≤
        (unionFamily p M).card := by
      exact_mod_cast card_image_le
    exact (Real.log_le_log (by exact_mod_cast hpos) hle).trans (log_card_unionFamily_le p M hn)
  · intro G hG A hA D hD R hR hsub hcov
    have heq : (A ∪ D ∪ R) ∩ crossPairs q = edgesOf (G.residual q) := by
      rw [edgesOf_residual]
      refine Subset.antisymm ?_ ?_
      · intro e he
        obtain ⟨h1, h2⟩ := mem_inter.mp he
        exact mem_inter.mpr ⟨hsub h1, h2⟩
      · intro e he
        exact mem_inter.mpr ⟨hcov he, (mem_inter.mp he).2⟩
    refine mem_image.mpr ⟨A ∪ D ∪ R, union_mem_unionFamily hA hD hR, ?_⟩
    rw [heq, ofEdges_edgesOf (residual_unweighted q hG)]

end Graphs

end

end CutQueryComplexity.InterblockDecode
