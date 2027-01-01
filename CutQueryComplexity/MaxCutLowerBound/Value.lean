import CutQueryComplexity.MaxCutLowerBound.LinearQueries

/-! # Estimating the value of the maximum cut

A deterministic algorithm that outputs a number `ν` with `c · MaxCut(w) ≤ ν ≤ MaxCut(w)` on
every nonnegative weighting `w` of the pairs makes quadratically many queries on the unit
complete graph, for every fixed `c > 1/2`.

The algorithm is a decision tree whose queries come from a type `A`; the query `a` is answered
by the linear form `φ a ⬝ᵥ w`. Two cases are named:

* `LinearValueTree`: `A` is the set of all real vectors and `φ` is the identity, so the queries
  are arbitrary adaptive real linear queries;
* `CutValueTree`: `A` is the set of sign vectors and `φ z` is the row of `cuts n` at `z`, so
  the queries are cut queries.

`MaxCut(w)` is the largest of the finitely many numbers `(cuts n).row z ⬝ᵥ w`, so the two
conditions on `ν` are stated as: some cut has weight at least `ν`, and `c` times the weight of
every cut is at most `ν`.

* `value_transcript_certificate`: the queries made on the unit weighting certify the bound `B`
  on every cut as soon as `n² / 4 ≤ c B`.
* `value_explicit`: at least `m (1 - n² / (4 c m))³ / 75` queries, where `m` is the number of
  pairs, whenever `n² / (4 c) < m`; `value_explicit_of_lt` derives that hypothesis from
  `1/2 < c` and `2c / (2c - 1) < n`.
* `value_quadratic`: at least `κ n²` queries for all large `n`.
* `linear_maxCutValue_quadratic`, `cut_maxCutValue_quadratic` and the two `_explicit` forms:
  the named cases.
-/

set_option autoImplicit false
noncomputable section
namespace CutQueryComplexity.MaxCutLowerBound
open Finset Matrix Rigidity

/-- The tree `T`, whose query `a` is answered by `φ a ⬝ᵥ w`, outputs on every nonnegative
weighting `w` a number that is at most the weight of some cut and at least `c` times the weight
of every cut: a `c`-approximation of the value of the maximum cut. -/
def ValueCorrect {A : Type} {n q : ℕ} (φ : A → Edge n → ℝ) (T : DTree A ℝ ℝ q) (c : ℝ) : Prop :=
  ∀ w : Edge n → ℝ, 0 ≤ w →
    (∃ z, T.eval (fun a => φ a ⬝ᵥ w) ≤ (cuts n).row z ⬝ᵥ w) ∧
      ∀ z, c * ((cuts n).row z ⬝ᵥ w) ≤ T.eval (fun a => φ a ⬝ᵥ w)

/-- The queries made on the unit weighting certify the threshold. Unlike
`linear_transcript_certificate`, no further vector is added. -/
theorem value_transcript_certificate {A : Type} {n q : ℕ} (φ : A → Edge n → ℝ)
    (T : DTree A ℝ ℝ q) {c B : ℝ} (hc : 0 < c) (hT : ValueCorrect φ T c)
    (hB : (n:ℝ)^2 / 4 ≤ c*B) :
    ∃ Q : Finset (Edge n → ℝ), Q.card ≤ T.cost (fun a => φ a ⬝ᵥ (fun _ => (1:ℝ))) ∧
      Certifies (Matrix.of (fun a : Q => (a : Edge n → ℝ))) B := by
  classical
  let w₀ : Edge n → ℝ := fun _ => 1
  obtain ⟨Q₀,hQ₀,hreplay⟩ := transcript_finset T (fun a => φ a ⬝ᵥ w₀)
  refine ⟨Q₀.image φ, card_image_le.trans hQ₀, ?_⟩
  intro w hw he z
  have hkeep (a : A) (ha : a ∈ Q₀) : φ a ⬝ᵥ w = φ a ⬝ᵥ w₀ :=
    congrFun he ⟨φ a, mem_image_of_mem φ ha⟩
  have hν : T.eval (fun a => φ a ⬝ᵥ w) = T.eval (fun a => φ a ⬝ᵥ w₀) :=
    hreplay _ fun a ha => hkeep a ha
  obtain ⟨z₁,hz₁⟩ := (hT w₀ fun _ => zero_le_one).1
  have h := (hT w hw).2 z
  rw [hν] at h
  exact le_of_mul_le_mul_left (h.trans (hz₁.trans
    ((unit_cut n z₁).le.trans ((unitComplete_cut_le _).trans hB)))) hc

/-- **Estimating the value, explicit bound.** If `n² / (4c)` is less than the number `m` of
pairs, a `c`-approximation of the value of the maximum cut makes at least
`m (1 - n² / (4 c m))³ / 75` queries on the unit weighting. -/
theorem value_explicit {A : Type} {n q : ℕ} (φ : A → Edge n → ℝ) (T : DTree A ℝ ℝ q)
    {c : ℝ} (hc : 0 < c) (hn : (n:ℝ)^2 / (4*c) < Fintype.card (Edge n))
    (hT : ValueCorrect φ T c) :
    (Fintype.card (Edge n) : ℝ) * (1 - (n:ℝ)^2 / (4*c) / Fintype.card (Edge n))^3 / 75 ≤
      (T.cost (fun a => φ a ⬝ᵥ (fun _ => (1:ℝ))) : ℝ) := by
  have hB : (n:ℝ)^2 / 4 ≤ c * ((n:ℝ)^2 / (4*c)) := by
    have : c * ((n:ℝ)^2 / (4*c)) = (n:ℝ)^2 / 4 := by field_simp
    exact this.ge
  obtain ⟨Q,hQ,hcert⟩ := value_transcript_certificate φ T hc hT hB
  have hr := linear_certificate_rank _ hn hcert
  have hle := hr.trans (Nat.cast_le.mpr (rank_le_card_height _))
  rw [Fintype.card_coe] at hle
  exact hle.trans (by exact_mod_cast hQ)

/-- The hypothesis of `value_explicit` in terms of `n`: it holds when `1/2 < c` and
`2c / (2c - 1) < n`. -/
theorem sq_div_lt_card_edge {c : ℝ} (hc : 1/2 < c) {n : ℕ} (hn : 2*c / (2*c - 1) < (n:ℝ)) :
    (n:ℝ)^2 / (4*c) < Fintype.card (Edge n) := by
  have hc0 : 0 < c := by linarith
  have hd : 0 < 2*c - 1 := by linarith
  have hn' := (div_lt_iff₀ hd).mp hn
  have hn0 : (0:ℝ) < n := lt_trans (div_pos (by linarith) hd) hn
  have hcard := two_mul_card_edge n
  rw [div_lt_iff₀ (by linarith)]
  nlinarith [mul_lt_mul_of_pos_right hn' hn0]

/-- `value_explicit` under the hypotheses `1/2 < c` and `2c / (2c - 1) < n`. -/
theorem value_explicit_of_lt {A : Type} {n q : ℕ} (φ : A → Edge n → ℝ) (T : DTree A ℝ ℝ q)
    {c : ℝ} (hc : 1/2 < c) (hn : 2*c / (2*c - 1) < (n:ℝ)) (hT : ValueCorrect φ T c) :
    (Fintype.card (Edge n) : ℝ) * (1 - (n:ℝ)^2 / (4*c) / Fintype.card (Edge n))^3 / 75 ≤
      (T.cost (fun a => φ a ⬝ᵥ (fun _ => (1:ℝ))) : ℝ) :=
  value_explicit φ T (by linarith) (sq_div_lt_card_edge hc hn) hT

/-- **Estimating the value, quadratic bound.** For every `c > 1/2` there are `κ > 0` and `n₀`
such that for `n ≥ n₀` every `c`-approximation of the value of the maximum cut, with any query
type and any budget, makes at least `κ n²` queries on the unit weighting. -/
theorem value_quadratic (c : ℝ) (hc : 1/2 < c) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ (A : Type) (φ : A → Edge n → ℝ) (q : ℕ) (T : DTree A ℝ ℝ q), ValueCorrect φ T c →
        κ * (n:ℝ)^2 ≤ (T.cost (fun a => φ a ⬝ᵥ (fun _ => (1:ℝ))) : ℝ) := by
  obtain ⟨θ,κ,_,ht,hκ,n₀,h⟩ := quadratic_parameters c (1/2) hc (by norm_num) (by norm_num)
  refine ⟨κ,hκ,n₀,fun n hn A φ q T hT => ?_⟩
  obtain ⟨hnum,hgap⟩ := h n hn
  let m : ℝ := Fintype.card (Edge n)
  have hm : 0 < m := by
    have hm0 : 0 ≤ m := Nat.cast_nonneg _
    by_contra! hz
    have he : m = 0 := le_antisymm hz hm0
    change (n:ℝ)^2/4 < c * (θ*m) at hgap
    rw [he, mul_zero, mul_zero] at hgap
    nlinarith
  obtain ⟨Q,hQ,hcert⟩ := value_transcript_certificate φ T (by linarith : 0 < c) hT hgap.le
  have hb : θ*m < m := mul_lt_of_lt_one_left hm ht
  have hr := linear_certificate_rank _ hb hcert
  rw [mul_div_cancel_right₀ _ hm.ne'] at hr
  have hle := hr.trans (Nat.cast_le.mpr (rank_le_card_height _))
  rw [Fintype.card_coe] at hle
  have hq : (Q.card : ℝ) ≤ (T.cost (fun a => φ a ⬝ᵥ (fun _ => (1:ℝ))) : ℝ) := by
    exact_mod_cast hQ
  change κ * (n:ℝ)^2 + n + 1 < m * (1-θ)^3/600 at hnum
  change m * (1-θ)^3/75 ≤ (Q.card:ℝ) at hle
  linarith [Nat.cast_nonneg (α := ℝ) n, show 0 ≤ m*(1-θ)^3 by
    have := sub_pos.mpr ht; positivity]

/-! ## Linear queries and cut queries -/

/-- Deterministic trees with arbitrary adaptive real linear queries that output a number. -/
abbrev LinearValueTree (n q : ℕ) := DTree (Edge n → ℝ) ℝ ℝ q

/-- Deterministic cut-query trees that output a number. The query `z` names the cut with
shore `{i | z i}` and is answered by its weight `(cuts n).row z ⬝ᵥ w`. -/
abbrev CutValueTree (n q : ℕ) := DTree (Cube n) ℝ ℝ q

/-- `ValueCorrect` for linear queries, with the answers written as `readLinear`. -/
def LinearValueCorrect {n q : ℕ} (T : LinearValueTree n q) (c : ℝ) : Prop :=
  ∀ w : Edge n → ℝ, 0 ≤ w →
    (∃ z, T.eval (readLinear w) ≤ (cuts n).row z ⬝ᵥ w) ∧
      ∀ z, c * ((cuts n).row z ⬝ᵥ w) ≤ T.eval (readLinear w)

/-- The answers of the cut queries on the weighting `w`. -/
def readCut {n : ℕ} (w : Edge n → ℝ) (z : Cube n) : ℝ := (cuts n).row z ⬝ᵥ w

/-- `ValueCorrect` for cut queries. -/
def CutValueCorrect {n q : ℕ} (T : CutValueTree n q) (c : ℝ) : Prop :=
  ∀ w : Edge n → ℝ, 0 ≤ w →
    (∃ z, T.eval (readCut w) ≤ (cuts n).row z ⬝ᵥ w) ∧
      ∀ z, c * ((cuts n).row z ⬝ᵥ w) ≤ T.eval (readCut w)

theorem linearValueCorrect_iff {n q : ℕ} (T : LinearValueTree n q) (c : ℝ) :
    LinearValueCorrect T c ↔ ValueCorrect (fun a : Edge n → ℝ => a) T c := Iff.rfl

theorem cutValueCorrect_iff {n q : ℕ} (T : CutValueTree n q) (c : ℝ) :
    CutValueCorrect T c ↔ ValueCorrect (fun z : Cube n => (cuts n).row z) T c := Iff.rfl

/-- **Estimating the value with linear queries.** Every deterministic algorithm with adaptive
real linear queries that `c`-approximates the value of the maximum cut on every nonnegative
input, `c > 1/2`, makes quadratically many queries on the unit complete graph. -/
theorem linear_maxCutValue_quadratic (c : ℝ) (hc : 1/2 < c) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ q : ℕ, ∀ T : LinearValueTree n q, LinearValueCorrect T c →
        κ * (n:ℝ)^2 ≤ (T.cost (readLinear (fun _ => 1)) : ℝ) := by
  obtain ⟨κ,hκ,n₀,h⟩ := value_quadratic c hc
  exact ⟨κ,hκ,n₀,fun n hn q T hT => h n hn _ (fun a : Edge n → ℝ => a) q T hT⟩

/-- **Estimating the value with cut queries.** The same bound for cut queries. -/
theorem cut_maxCutValue_quadratic (c : ℝ) (hc : 1/2 < c) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ q : ℕ, ∀ T : CutValueTree n q, CutValueCorrect T c →
        κ * (n:ℝ)^2 ≤ (T.cost (readCut (fun _ => 1)) : ℝ) := by
  obtain ⟨κ,hκ,n₀,h⟩ := value_quadratic c hc
  exact ⟨κ,hκ,n₀,fun n hn q T hT => h n hn _ (fun z : Cube n => (cuts n).row z) q T hT⟩

/-- The explicit bound for linear queries: for `1/2 < c` and `2c / (2c - 1) < n`, at least
`m (1 - n² / (4 c m))³ / 75` queries on the unit complete graph, `m` the number of pairs. -/
theorem linear_maxCutValue_explicit {n q : ℕ} (T : LinearValueTree n q) {c : ℝ} (hc : 1/2 < c)
    (hn : 2*c / (2*c - 1) < (n:ℝ)) (hT : LinearValueCorrect T c) :
    (Fintype.card (Edge n) : ℝ) * (1 - (n:ℝ)^2 / (4*c) / Fintype.card (Edge n))^3 / 75 ≤
      (T.cost (readLinear (fun _ => 1)) : ℝ) :=
  value_explicit_of_lt (fun a : Edge n → ℝ => a) T hc hn hT

/-- The explicit bound for cut queries. -/
theorem cut_maxCutValue_explicit {n q : ℕ} (T : CutValueTree n q) {c : ℝ} (hc : 1/2 < c)
    (hn : 2*c / (2*c - 1) < (n:ℝ)) (hT : CutValueCorrect T c) :
    (Fintype.card (Edge n) : ℝ) * (1 - (n:ℝ)^2 / (4*c) / Fintype.card (Edge n))^3 / 75 ≤
      (T.cost (readCut (fun _ => 1)) : ℝ) :=
  value_explicit_of_lt (fun z : Cube n => (cuts n).row z) T hc hn hT

end CutQueryComplexity.MaxCutLowerBound
