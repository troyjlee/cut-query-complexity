import CutQueryComplexity.DeterministicSparsifier.Params
import CutQueryComplexity.DeterministicSparsifier.Blocks
import CutQueryComplexity.DeterministicSparsifier.Cover
import CutQueryComplexity.DeterministicSparsifier.Attachments
import CutQueryComplexity.DeterministicSparsifier.Assembly
import CutQueryComplexity.DeterministicSparsifier.Recursion

/-! # One round (det-sparsifier.tex, §4.4, Remark 13)

Remark 13 (`rem:one-round`): for `1/2 < γ < 2/3`, take `A = n^γ`, `h = 1`, `s₁ ≍ √A L²` and
`r ≍ n/A`. The row procedures cost `O(n s₁ L + n r) = O(n²/A)` queries, since `A^{3/2} L³ = o(n)`.
By `eq:pools`, learning `Q₁₁` exactly costs `O((nL/s₁)² L²) = O(n²/A)` queries, and `eq:load` gives
`ℓ₁ = O(s₁ + n/r) = O(A)`. Thus Lemmas 12 and 7 already give distortion `α` with `O(n²/α)` queries
for `α` up to `n^γ`, with a single round.

`one_round` is this remark in the form of Definition 6: `∃ K, 𝒯(1 − γ, K)`, witnessed by the
explicit program `oneRoundT γ n β` of Lemma 7 (`Blocks.blocksT`, `t = 1 − γ`) whose program at
every block is the one-round program `oneRoundProg γ`.

**The program** (`oneRoundProg γ n`, graphs on `Fin n`). When the threshold test `Absorb t₀ n`
holds, with `t₀ = min{1/2, 8 − 12γ}` (`tAbs`; the test holds for every `n ≥ N_{t₀}` and gives
`L³ ≤ n^{1−3γ/2}`, i.e. `A^{3/2} L³ ≤ n`, `logLen_cube_le`), the program `routeOne γ n`:
* runs the attachment construction of Lemma 10 with a single round (`oneParams`, `oneParams_h`:
  `h = 1`, `s₁ = ⌊n^{γ/2}⌋ L²` (`sOne`), `r = 2^{⌈log₂ n^{1−γ}⌉}` (`rOne`), and the public lists of
  Lemma 9); its output gives the routing data `D`;
* computes the degrees `d_v^{11}` (`degreesQuery`, Lemma 11);
* learns `Q₁₁` exactly on the pairs of its pool `C₁ × C₁` (`Rec.exactProg`, cuts of `Q₁₁`
  simulated by `midDiagQuery`, Lemma 11);
* returns `J = K + 3 (F₁₁ + Q₁₁)` of Lemma 12 (`assemble` on the learned degrees, equal to
  `routedJ` by `assemble_learned`).
Smaller `n` are learned exactly (`Blocks.learnProg`), as in Proposition 14.

**The analysis**, one lemma per stage, on the honest oracle `G.cut`, with `q = n^{2−γ} = n²/A`:
* `attach_one`: Lemma 10 with `Ccov = 4`: valid data with the loads `loadOne`, `h = 1`,
  `|C₁| ≤ 5 n L / s₁` (`eq:pools`), and at most `21 n (L s₁ + r + L) ≤ 84 q` queries;
* `degrees_one`: at most `3 n ≤ 3 q` queries;
* `q11_one`: `Q̂₁₁ = Q₁₁` with at most `3 · 6 ⌊log₂(2r)⌋² |C₁|² ≤ 18 (L |C₁|)² ≤ 1800 q` queries;
* `assembly_one`: Lemma 12 with `B₁₁ = 1`, factor `1 + (9 + 24 ℓ₁) ≤ 970 n^γ`, since
  `ℓ₁ = 8 max{s₁, 5n/r} ≤ 40 n^γ` (`loadOne_one`, `loadOne_one_le`);
* `routeOne_spec` and `oneRoundProg_spec`: factor `a n^γ` and at most `b_γ q` queries, with
  `a = 970` (`aOne`) and `b_γ = 1887 + N_{t₀}` (`bOne`), the exact branch included;
* `oneRoundT_spec`: the guarantee of Definition 6 for the explicit program
  `oneRoundT γ n β = Blocks.blocksT (oneRoundFamily γ) (1 − γ) a n β` (Lemma 7 with the family
  given as data, `Blocks.blocksT_spec`), whose program at every block is `oneRoundProg γ`:
  at most `36 (n − 1)` edges, factor `β`, at most `Cblk · a · b_γ · n²/β` queries
  (`Cblk = 400`), for every `n ≥ 2` and `2 ≤ β ≤ n^γ`;
* `one_round_explicit`: `𝒯(1 − γ, Cblk · a · b_γ)` witnessed by `oneRoundT`, and `one_round`.

**Differences from the paper's text.** The asymptotic condition `A^{3/2} L³ = o(n)` is made
explicit through the threshold test of `Params.Absorb` at `t₀`, below which the graph is learned
exactly (the remark leaves small `n` implicit; Proposition 14 treats them the same way). The
constants are explicit. The remark's conclusion "distortion `α` with `O(n²/α)` queries for `α` up
to `n^γ`" is stated as Definition 6, `𝒯(1 − γ, K)`, which covers every target `2 ≤ β ≤ m^γ`.
-/

set_option autoImplicit false

namespace CutQueryComplexity.DeterministicSparsifier.OneRound

open Finset Search Params Routing

noncomputable section

/-! ## Parameters and the program -/

/-- The exponent `t₀ = min{1/2, 8 − 12γ}` of the threshold test `Absorb t₀ n` (`eq:absorb` at
`t₀`), which holds for every `n ≥ N_{t₀}` and gives `L³ ≤ n^{1−3γ/2}` (`logLen_cube_le`). -/
def tAbs (γ : ℝ) : ℝ := min (1 / 2) (8 - 12 * γ)

/-- `s₁ = ⌊n^{γ/2}⌋ L²`, of order `√A L²` for `A = n^γ`. -/
def sOne (γ : ℝ) (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (γ / 2)⌋₊ * logLen n ^ 2

/-- `r = 2^{⌈log₂ n^{1−γ}⌉}` (`Params.rPar (1 − γ) n`), a power of two of order
`n/A = n^{1−γ}`. -/
def rOne (γ : ℝ) (n : ℕ) : ℕ := rPar (1 - γ) n

/-- The parameters of the attachment construction (Lemma 10) with a **single round**: depth
`h = 1`, `s₁ = sOne γ n`, `r = rOne γ n`, and the public lists of Lemma 9. -/
def oneParams (γ : ℝ) (n : ℕ) : Attach.Params (Fin n) where
  h := 1
  s := fun _ => sOne γ n
  r := rOne γ n
  lists := Cover.coverLists n

/-- The depth of the construction is `h = 1`: one attachment round. -/
theorem oneParams_h (γ : ℝ) (n : ℕ) : (oneParams γ n).h = 1 := rfl

/-- The loads `ℓ_i` of `eq:load` for these parameters; `ℓ₁ = 8 max{s₁, 5n/r}` (`loadOne_one`). -/
def loadOne (γ : ℝ) (n : ℕ) : ℕ → ℝ := Attach.ell 1 (fun _ => sOne γ n) (rOne γ n) n

/-- The routed program of Remark 13: the attachment construction with one round, the degrees
`d_v^{11}` (Lemma 11), exact learning of `Q₁₁` on the pairs of its pool `C₁ × C₁` (combinator 3 of
`Rec`, cuts of `Q₁₁` simulated by `midDiagQuery`), and the graph `J = K + 3 (F₁₁ + Q₁₁)` of
Lemma 12 built from the learned data. -/
def routeOne (γ : ℝ) (n : ℕ) : Comp (Finset (Fin n)) ℝ (WeightedGraph (Fin n)) :=
  (Attach.attach (oneParams γ n)).bind fun o =>
    (degreesQuery o.toRouteData).bind fun deg =>
      (Rec.exactProg (o.toRouteData.pool 1 ×ˢ o.toRouteData.pool 1)
          (midDiagQuery o.toRouteData (deg 1 1) 1)).map fun Q =>
        assemble o.toRouteData.K o.toRouteData.h (fun i j => outerOf o.toRouteData (deg i j))
          (midOnV (fun _ => Q) (fun _ _ => 0))

open Classical in
/-- The one-round program for `n` vertices: the routed program when the threshold test
`Absorb t₀ n` holds, and otherwise exact learning (`Blocks.learnProg`, the library's
reconstruction followed by the compression of Proposition 4). The test depends only on `γ`
and `n`. -/
def oneRoundProg (γ : ℝ) (n : ℕ) : Comp (Finset (Fin n)) ℝ (WeightedGraph (Fin n)) :=
  if Absorb (tAbs γ) n then routeOne γ n else Blocks.learnProg n

/-! ## Numerical facts -/

section Numbers

variable {γ : ℝ} {n : ℕ}

/-- `t₀ > 0` for `γ < 2/3`. -/
theorem tAbs_pos (hγ2 : γ < 2 / 3) : 0 < tAbs γ := lt_min (by norm_num) (by linarith)

/-- `t₀ ≤ 1/2`, as `Params.Absorb` requires. -/
theorem tAbs_le_half (γ : ℝ) : tAbs γ ≤ 1 / 2 := min_le_left _ _

/-- `t₀/8 ≤ 1 − 3γ/2`. -/
theorem tAbs_div_eight_le (γ : ℝ) : tAbs γ / 8 ≤ 1 - 3 * γ / 2 := by
  have := min_le_right (1 / 2 : ℝ) (8 - 12 * γ)
  unfold tAbs
  linarith

/-- Under the threshold test, `L³ ≤ n^{1−3γ/2}`, i.e. `A^{3/2} L³ ≤ n` for `A = n^γ` (the paper's
`A^{3/2} L³ = o(n)`). -/
theorem logLen_cube_le (hγ2 : γ < 2 / 3) (hn : 1 ≤ n) (hab : Absorb (tAbs γ) n) :
    (logLen n : ℝ) ^ 3 ≤ (n : ℝ) ^ (1 - 3 * γ / 2) := by
  have h0 := tAbs_pos hγ2
  have hk : ((3 : ℕ) : ℝ) ≤ 20 / tAbs γ := by
    rw [le_div_iff₀ h0]
    have := tAbs_le_half γ
    push_cast
    linarith
  have h1 := absorb_pow hn hab hk
  have hL : (0 : ℝ) ≤ logLen n := Nat.cast_nonneg _
  calc (logLen n : ℝ) ^ 3 ≤ (1000 * (logLen n : ℝ)) ^ 3 := by gcongr; linarith
    _ ≤ (n : ℝ) ^ (tAbs γ / 8) := h1
    _ ≤ (n : ℝ) ^ (1 - 3 * γ / 2) := rpow_mono_exp hn (tAbs_div_eight_le γ)

/-- Under the threshold test, `L² ≤ n^{γ/2}`. -/
theorem logLen_sq_le (hγ1 : 1 / 2 < γ) (hγ2 : γ < 2 / 3) (hn : 1 ≤ n)
    (hab : Absorb (tAbs γ) n) : (logLen n : ℝ) ^ 2 ≤ (n : ℝ) ^ (γ / 2) := by
  have hL1 : (1 : ℝ) ≤ logLen n := by exact_mod_cast one_le_logLen hn
  calc (logLen n : ℝ) ^ 2 ≤ (logLen n : ℝ) ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
    _ ≤ (n : ℝ) ^ (1 - 3 * γ / 2) := logLen_cube_le hγ2 hn hab
    _ ≤ (n : ℝ) ^ (γ / 2) := rpow_mono_exp hn (by linarith)

/-- `n^a n^b = n^{a+b}` for `n ≥ 1`. -/
theorem rpow_mul_rpow (hn : 1 ≤ n) (a b : ℝ) :
    (n : ℝ) ^ a * (n : ℝ) ^ b = (n : ℝ) ^ (a + b) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_add hn0]

/-- `n · n^a = n^{1+a}` for `n ≥ 1`. -/
theorem mul_rpow_eq (hn : 1 ≤ n) (a : ℝ) : (n : ℝ) * (n : ℝ) ^ a = (n : ℝ) ^ (1 + a) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_add hn0, Real.rpow_one]

/-- `⌊n^{γ/2}⌋ ≥ 1`. -/
theorem one_le_floor_rpow (hγ : 0 ≤ γ) (hn : 1 ≤ n) : 1 ≤ ⌊(n : ℝ) ^ (γ / 2)⌋₊ :=
  Nat.one_le_floor_iff _ |>.mpr (one_le_rpow_nat hn (by linarith))

/-- `s₁ ≥ 2` (Lemma 10 requires `s₁ ≥ 2`). -/
theorem two_le_sOne (hγ : 0 ≤ γ) (hn : 2 ≤ n) : 2 ≤ sOne γ n := by
  unfold sOne
  have h1 := one_le_floor_rpow hγ (by omega : 1 ≤ n)
  have h2 := two_le_logLen hn
  have h3 : 4 ≤ logLen n ^ 2 := by nlinarith
  nlinarith

/-- `s₁ ≤ n^{γ/2} L²`. -/
theorem sOne_le : (sOne γ n : ℝ) ≤ (n : ℝ) ^ (γ / 2) * (logLen n : ℝ) ^ 2 := by
  unfold sOne
  push_cast
  have := Nat.floor_le (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (γ / 2))
  gcongr

/-- `s₁ ≥ n^{γ/2} L² / 2`. -/
theorem half_le_sOne (hγ : 0 ≤ γ) (hn : 1 ≤ n) :
    (n : ℝ) ^ (γ / 2) * (logLen n : ℝ) ^ 2 / 2 ≤ sOne γ n := by
  unfold sOne
  push_cast
  have := half_le_floor (one_le_rpow_nat hn (by linarith : 0 ≤ γ / 2))
  calc (n : ℝ) ^ (γ / 2) * (logLen n : ℝ) ^ 2 / 2 = (n : ℝ) ^ (γ / 2) / 2 * (logLen n : ℝ) ^ 2 := by
        ring
    _ ≤ (⌊(n : ℝ) ^ (γ / 2)⌋₊ : ℝ) * (logLen n : ℝ) ^ 2 := by gcongr

/-- Under the threshold test, `s₁ ≤ n^γ = A`. -/
theorem sOne_le_rpow (hγ1 : 1 / 2 < γ) (hγ2 : γ < 2 / 3) (hn : 1 ≤ n)
    (hab : Absorb (tAbs γ) n) : (sOne γ n : ℝ) ≤ (n : ℝ) ^ γ := by
  have h1 := sOne_le (γ := γ) (n := n)
  have h2 := logLen_sq_le hγ1 hγ2 hn hab
  calc (sOne γ n : ℝ) ≤ (n : ℝ) ^ (γ / 2) * (logLen n : ℝ) ^ 2 := h1
    _ ≤ (n : ℝ) ^ (γ / 2) * (n : ℝ) ^ (γ / 2) := by gcongr
    _ = (n : ℝ) ^ γ := by rw [rpow_mul_rpow hn]; ring_nf

/-- `r ≥ n^{1−γ}`. -/
theorem rpow_le_rOne (hn : 1 ≤ n) : (n : ℝ) ^ (1 - γ) ≤ rOne γ n := rpow_le_rPar hn

/-- `r ≤ 2 n^{1−γ}`. -/
theorem rOne_le (hn : 1 ≤ n) (hγ : γ ≤ 1) : (rOne γ n : ℝ) ≤ 2 * (n : ℝ) ^ (1 - γ) :=
  rPar_le hn (by linarith)

/-- `⌊log₂(2r)⌋ ≤ L`. -/
theorem natLog_rOne_le (hn : 1 ≤ n) (hγ : 0 ≤ γ) : Nat.log 2 (2 * rOne γ n) ≤ logLen n := by
  unfold rOne
  rw [natLog_two_mul_rPar]
  exact rExp_add_one_le hn (by linarith)

/-- `n / r ≤ n^γ = A`. -/
theorem n_div_rOne_le (hn : 1 ≤ n) : (n : ℝ) / rOne γ n ≤ (n : ℝ) ^ γ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) ^ (1 - γ) := Real.rpow_pos_of_pos hn0 _
  have e : (n : ℝ) ^ γ = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (1 - γ) := by
    rw [← Real.rpow_sub hn0]
    congr 1
    ring
  rw [e, Real.rpow_one]
  exact div_le_div_of_nonneg_left hn0.le hp (rpow_le_rOne hn)

/-- `n ≤ n^{2−γ}`. -/
theorem n_le_rpow (hn : 1 ≤ n) (hγ : γ ≤ 1) : (n : ℝ) ≤ (n : ℝ) ^ (2 - γ) := by
  calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (n : ℝ) ^ (2 - γ) := rpow_mono_exp hn (by linarith)

/-- `ℓ₁ = 4 · 2 · max{P₁, 5n/r} = 8 max{s₁, 5n/r}` (`eq:load` with `h = 1`). -/
theorem loadOne_one (γ : ℝ) (n : ℕ) :
    loadOne γ n 1 = 8 * max (sOne γ n : ℝ) (5 * n / rOne γ n) := by
  have hP : Attach.prodS (fun _ => sOne γ n) 1 = sOne γ n := by simp [Attach.prodS]
  unfold loadOne Attach.ell
  rw [ite_eq_right (lt_irrefl 1), hP]
  norm_num

/-- Under the threshold test, `ℓ₁ ≤ 40 n^γ = 40 A` (the paper's `ℓ₁ = O(s₁ + n/r) = O(A)`). -/
theorem loadOne_one_le (hγ1 : 1 / 2 < γ) (hγ2 : γ < 2 / 3) (hn : 1 ≤ n)
    (hab : Absorb (tAbs γ) n) : loadOne γ n 1 ≤ 40 * (n : ℝ) ^ γ := by
  rw [loadOne_one]
  have hs := sOne_le_rpow hγ1 hγ2 hn hab
  have hr : 5 * (n : ℝ) / rOne γ n ≤ 5 * (n : ℝ) ^ γ := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (n_div_rOne_le hn) (by norm_num)
  have hpos : 0 ≤ (n : ℝ) ^ γ := by positivity
  have : max (sOne γ n : ℝ) (5 * n / rOne γ n) ≤ 5 * (n : ℝ) ^ γ := max_le (by linarith) hr
  linarith

end Numbers

/-! ## The stages -/

section Stages

variable {γ : ℝ} {n : ℕ}

/-- The hypotheses of Lemma 10 for the one-round parameters: the public lists of Lemma 9
(`Ccov = 4`), `h = 1`, `s₁ ≥ 2`, and `r` a power of two. -/
theorem oneParams_hyp (hγ : 0 ≤ γ) (hn : 2 ≤ n) : Attach.Hyp (oneParams γ n) 4 where
  prov := by
    rw [Fintype.card_fin]
    exact Cover.coverProvider_coverLists n
  one_le_h := le_rfl
  two_le_s := fun _ _ _ => two_le_sOne hγ hn
  r_pow := ⟨rExp (1 - γ) n, rfl⟩

/-- **The attachment stage with one round** (Lemma 10 with `h = 1`, under the threshold test):
on the honest oracle the routing data are valid with the loads `loadOne γ n`, have depth `1` and
denominator `r`, the pool satisfies `|C₁| ≤ 5 n L / s₁` (`eq:pools` with `i = 1`), and the
construction makes at most `21 n (L s₁ + r + L) ≤ 84 n^{2−γ}` queries (the paper's
`O(n s₁ L + n r) = O(n²/A)`). -/
theorem attach_one (hγ1 : 1 / 2 < γ) (hγ2 : γ < 2 / 3) (hn : 2 ≤ n)
    (hab : Absorb (tAbs γ) n) (G : WeightedGraph (Fin n)) :
    ((Attach.attach (oneParams γ n)).eval G.cut).toRouteData.Valid G (loadOne γ n) ∧
      ((Attach.attach (oneParams γ n)).eval G.cut).toRouteData.h = 1 ∧
      ((Attach.attach (oneParams γ n)).eval G.cut).toRouteData.r = rOne γ n ∧
      ((((Attach.attach (oneParams γ n)).eval G.cut).toRouteData.pool 1).card : ℝ) ≤
        n * (5 * logLen n) / sOne γ n ∧
      ((Attach.attach (oneParams γ n)).cost G.cut : ℝ) ≤ 84 * (n : ℝ) ^ (2 - γ) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hD, hB, hc⟩ := Attach.attach_spec G (oneParams γ n) (oneParams_hyp (by linarith) hn)
  rw [Fintype.card_fin] at hD hc
  refine ⟨hD, hB.h_eq, hB.r_eq, ?_, ?_⟩
  · have h1 := hB.pool_card 1 le_rfl le_rfl
    rw [Fintype.card_fin] at h1
    have hP : Attach.prodS (oneParams γ n).s 1 = sOne γ n := by
      simp [Attach.prodS, oneParams]
    rw [hP, pow_one] at h1
    exact h1
  · have hsum : ∑ i ∈ Finset.Icc 1 (oneParams γ n).h, (oneParams γ n).s i = sOne γ n := by
      simp [oneParams]
    rw [hsum] at hc
    have hc' : ((Attach.attach (oneParams γ n)).cost G.cut : ℝ) ≤
        (((3 * 4 + 9) * n * (logLen n * sOne γ n + rOne γ n + logLen n) : ℕ) : ℝ) := by
      exact_mod_cast hc
    push_cast at hc'
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hs := sOne_le (γ := γ) (n := n)
    have hcube := logLen_cube_le hγ2 hn1 hab
    have hr := rOne_le (γ := γ) hn1 (by linarith)
    have hL := logLen_le_rpow (tAbs_pos hγ2) (tAbs_le_half γ) hn1 hab (e := 1 - γ)
      (by linarith [tAbs_div_eight_le γ])
    have hL0 : (0 : ℝ) ≤ logLen n := Nat.cast_nonneg _
    -- the three terms `n L s₁`, `n r`, `n L`
    have t1 : (n : ℝ) * (logLen n * sOne γ n) ≤ (n : ℝ) ^ (2 - γ) := by
      calc (n : ℝ) * (logLen n * sOne γ n)
          ≤ (n : ℝ) * (logLen n * ((n : ℝ) ^ (γ / 2) * (logLen n : ℝ) ^ 2)) := by gcongr
        _ = (n : ℝ) * (n : ℝ) ^ (γ / 2) * (logLen n : ℝ) ^ 3 := by ring
        _ ≤ (n : ℝ) * (n : ℝ) ^ (γ / 2) * (n : ℝ) ^ (1 - 3 * γ / 2) := by gcongr
        _ = (n : ℝ) ^ (2 - γ) := by
            rw [mul_assoc, rpow_mul_rpow hn1, mul_rpow_eq hn1]
            congr 1
            ring
    have t2 : (n : ℝ) * rOne γ n ≤ 2 * (n : ℝ) ^ (2 - γ) := by
      calc (n : ℝ) * rOne γ n ≤ (n : ℝ) * (2 * (n : ℝ) ^ (1 - γ)) := by gcongr
        _ = 2 * ((n : ℝ) * (n : ℝ) ^ (1 - γ)) := by ring
        _ = 2 * (n : ℝ) ^ (2 - γ) := by
            rw [mul_rpow_eq hn1]
            congr 2
            ring
    have t3 : (n : ℝ) * logLen n ≤ (n : ℝ) ^ (2 - γ) := by
      calc (n : ℝ) * logLen n ≤ (n : ℝ) * (n : ℝ) ^ (1 - γ) := by gcongr
        _ = (n : ℝ) ^ (2 - γ) := by
            rw [mul_rpow_eq hn1]
            congr 1
            ring
    calc ((Attach.attach (oneParams γ n)).cost G.cut : ℝ)
        ≤ 21 * (n : ℝ) * (logLen n * sOne γ n + rOne γ n + logLen n) := hc'
      _ = 21 * ((n : ℝ) * (logLen n * sOne γ n) + (n : ℝ) * rOne γ n + (n : ℝ) * logLen n) := by
          ring
      _ ≤ 21 * ((n : ℝ) ^ (2 - γ) + 2 * (n : ℝ) ^ (2 - γ) + (n : ℝ) ^ (2 - γ)) := by gcongr
      _ = 84 * (n : ℝ) ^ (2 - γ) := by ring

/-- **The degree stage with one round** (Lemma 11): on the honest oracle `degreesQuery` returns
`d_v^{11}` with at most `3 n ≤ 3 n^{2−γ}` queries. -/
theorem degrees_one (hγ : γ ≤ 1) (hn : 1 ≤ n) {G : WeightedGraph (Fin n)}
    {D : RouteData (Fin n)} {ℓ : ℕ → ℝ} (hD : D.Valid G ℓ) (hDh : D.h = 1) :
    (∀ v, (degreesQuery D).eval G.cut 1 1 v = pairDeg G D 1 1 v) ∧
      ((degreesQuery D).cost G.cut : ℝ) ≤ 3 * (n : ℝ) ^ (2 - γ) := by
  obtain ⟨hdeg, hcost⟩ := degreesQuery_spec hD
  rw [Fintype.card_fin, hDh] at hcost
  refine ⟨fun v => hdeg 1 1 le_rfl (by omega) le_rfl (by omega) v, ?_⟩
  have h1 : ((degreesQuery D).cost G.cut : ℝ) ≤ 3 * (n : ℝ) := by
    have : ((degreesQuery D).cost G.cut : ℝ) ≤ ((3 * n * 1 ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hcost
    simpa using this
  have h2 := n_le_rpow hn hγ
  linarith

/-- **`Q₁₁` learned exactly** (Remark 13, "learning `Q₁₁` exactly costs `O((nL/s₁)² L²)`"):
exact learning on the pairs of `C₁ × C₁` returns `Q₁₁` itself (factor `B₁₁ = 1`) with at most
`3 · 6 ⌊log₂(2r)⌋² |C₁|² ≤ 18 (L |C₁|)² ≤ 1800 n^{2−γ}` queries, by `|C₁| ≤ 5 n L / s₁` and
`s₁ ≥ n^{γ/2} L² / 2`. -/
theorem q11_one (hγ1 : 1 / 2 < γ) (hγ2 : γ < 2 / 3) (hn : 1 ≤ n) {G : WeightedGraph (Fin n)}
    {D : RouteData (Fin n)} {ℓ : ℕ → ℝ} (hD : D.Valid G ℓ) (hDr : D.r = rOne γ n)
    (hpool : ((D.pool 1).card : ℝ) ≤ n * (5 * logLen n) / sOne γ n) {d : Fin n → ℝ}
    (hd : ∀ v, d v = pairDeg G D 1 1 v) :
    SpectralApprox (midDiag G D 1)
        ((Rec.exactProg (D.pool 1 ×ˢ D.pool 1) (midDiagQuery D d 1)).eval G.cut) 1 ∧
      ((Rec.exactProg (D.pool 1 ×ˢ D.pool 1) (midDiagQuery D d 1)).cost G.cut : ℝ) ≤
        1800 * (n : ℝ) ^ (2 - γ) := by
  have hsim := Rec.simulates_midDiag hD le_rfl hd
  have hspec := Rec.exactProg_spec hsim
    (Rec.pairs_of_support fun u v huv => midDiag_support hD le_rfl huv)
  refine ⟨hspec.1, hspec.2.trans ?_⟩
  rw [card_product, hDr]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hy1 : (1 : ℝ) ≤ (n : ℝ) ^ (γ / 2) := one_le_rpow_nat hn (by linarith)
  have hL1 : (1 : ℝ) ≤ logLen n := by exact_mod_cast one_le_logLen hn
  have hhalf := half_le_sOne (γ := γ) (by linarith) hn
  have hs0 : (0 : ℝ) < sOne γ n := lt_of_lt_of_le (by positivity) hhalf
  set c : ℝ := ((D.pool 1).card : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have h1 : c * sOne γ n ≤ n * (5 * logLen n) := by rwa [le_div_iff₀ hs0] at hpool
  have h2 : c * ((n : ℝ) ^ (γ / 2) * (logLen n : ℝ) ^ 2 / 2) ≤ n * (5 * logLen n) :=
    (mul_le_mul_of_nonneg_left hhalf hc0).trans h1
  -- `L |C₁| n^{γ/2} ≤ 10 n`
  have h3 : (c * logLen n) * (n : ℝ) ^ (γ / 2) ≤ 10 * n := by
    have h4 : ((c * logLen n) * (n : ℝ) ^ (γ / 2)) * logLen n ≤ (10 * n) * logLen n := by
      nlinarith
    exact le_of_mul_le_mul_right h4 (by linarith)
  have hy2 : ((n : ℝ) ^ (γ / 2)) ^ 2 = (n : ℝ) ^ γ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num
  have hpow : (n : ℝ) ^ (2 - γ) * (n : ℝ) ^ γ = (n : ℝ) ^ 2 := by
    rw [rpow_mul_rpow hn, show (2 - γ + γ : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hsq : (c * logLen n) ^ 2 * (n : ℝ) ^ γ ≤ 100 * (n : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h3 2
    rw [mul_pow, hy2] at this
    linarith
  have hkey : (c * logLen n) ^ 2 ≤ 100 * (n : ℝ) ^ (2 - γ) := by
    have hnγ : 0 < (n : ℝ) ^ γ := Real.rpow_pos_of_pos hn0 _
    refine le_of_mul_le_mul_right ?_ hnγ
    rw [mul_assoc, hpow]
    exact hsq
  have hlog : ((Nat.log 2 (2 * rOne γ n) : ℕ) : ℝ) ≤ logLen n := by
    exact_mod_cast natLog_rOne_le hn (by linarith)
  have hlog0 : (0 : ℝ) ≤ ((Nat.log 2 (2 * rOne γ n) : ℕ) : ℝ) := Nat.cast_nonneg _
  calc _ = 18 * (((Nat.log 2 (2 * rOne γ n) : ℕ) : ℝ) * c) ^ 2 := by push_cast; ring
    _ ≤ 18 * ((logLen n : ℝ) * c) ^ 2 := by gcongr
    _ = 18 * (c * logLen n) ^ 2 := by ring
    _ ≤ 18 * (100 * (n : ℝ) ^ (2 - γ)) := by gcongr
    _ = 1800 * (n : ℝ) ^ (2 - γ) := by ring

/-- With one round the only pair is `(1, 1)`. -/
theorem pairs_one : pairs 1 = {(1, 1)} := by
  ext ⟨a, b⟩
  simp only [mem_pairs, mem_singleton, Prod.mk.injEq]
  omega

/-- **The assembly with one round** (Lemma 12 with `B₁₁ = 1`): if `Q₁₁ ⪯ Q̂₁₁ ⪯ Q₁₁`, the routed
graph satisfies `G ⪯ J ⪯ (1 + 9 + 24 ℓ₁) G`, and `1 + 9 + 24 ℓ₁ ≤ 970 n^γ` under the threshold
test (`loadOne_one_le`). -/
theorem assembly_one (hγ1 : 1 / 2 < γ) (hγ2 : γ < 2 / 3) (hn : 1 ≤ n)
    (hab : Absorb (tAbs γ) n) {G : WeightedGraph (Fin n)} {D : RouteData (Fin n)}
    (hD : D.Valid G (loadOne γ n)) (hDh : D.h = 1) (Qd : ℕ → WeightedGraph (Fin n))
    (Qo : ℕ → ℕ → WeightedGraph (Fin n ⊕ Fin n))
    (hQ : SpectralApprox (midDiag G D 1) (Qd 1) 1) :
    SpectralApprox G (routedJ G D Qd Qo) (970 * (n : ℝ) ^ γ) := by
  have hasm := assembly hD (fun i _ _ => Attach.ell_nonneg _ _ _ _ _) Qd Qo (fun _ _ => 1)
    (fun _ _ _ _ _ => le_rfl)
    (fun i hi1 hih => by
      have hi : i = 1 := by rw [hDh] at hih; omega
      subst hi
      exact hQ)
    (fun i j hi1 hij hjh => absurd hjh (by rw [hDh]; omega))
  rw [hDh, pairs_one, sum_singleton] at hasm
  refine hasm.mono ?_
  simp only [max_self, one_mul]
  have hl := loadOne_one_le hγ1 hγ2 hn hab
  have hnγ : (1 : ℝ) ≤ (n : ℝ) ^ γ := one_le_rpow_nat hn (by linarith)
  linarith

end Stages

/-! ## The one-round program and Remark 13 -/

section Main

variable {γ : ℝ}

/-- **The routed one-round program** (Remark 13, under the threshold test): on the honest oracle
it returns `J` with `G ⪯ J ⪯ 970 n^γ G`, using at most `(84 + 3 + 1800) n^{2−γ} = 1887 n^{2−γ}`
queries. -/
theorem routeOne_spec (hγ1 : 1 / 2 < γ) (hγ2 : γ < 2 / 3) {n : ℕ} (hn : 2 ≤ n)
    (hab : Absorb (tAbs γ) n) (G : WeightedGraph (Fin n)) :
    SpectralApprox G ((routeOne γ n).eval G.cut) (970 * (n : ℝ) ^ γ) ∧
      ((routeOne γ n).cost G.cut : ℝ) ≤ 1887 * (n : ℝ) ^ (2 - γ) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hD, hDh, hDr, hpool, hca⟩ := attach_one hγ1 hγ2 hn hab G
  obtain ⟨hdeg, hcd⟩ := degrees_one (γ := γ) (by linarith) hn1 hD hDh
  obtain ⟨hQ, hcQ⟩ := q11_one hγ1 hγ2 hn1 hD hDr hpool hdeg
  refine ⟨?_, ?_⟩
  · simp only [routeOne, Comp.eval_bind, Comp.eval_map]
    rw [assemble_learned hD]
    exact assembly_one hγ1 hγ2 hn1 hab hD hDh _ _ hQ
  · simp only [routeOne, Comp.cost_bind, Comp.cost_map]
    push_cast
    linarith

/-- The factor constant `a = 970` of the one-round program. -/
def aOne : ℝ := 970

/-- The cost constant `b_γ = 1887 + N_{t₀}` of the one-round program, `t₀ = min{1/2, 8 − 12γ}`:
it depends only on `γ`. -/
def bOne (γ : ℝ) : ℝ := 1887 + Nthr (tAbs γ)

/-- `b_γ ≥ 1`, as Lemma 7 requires. -/
theorem one_le_bOne (γ : ℝ) : 1 ≤ bOne γ := by
  unfold bOne
  have : (0 : ℝ) ≤ Nthr (tAbs γ) := Nat.cast_nonneg _
  linarith

/-- **The one-round program** (Remark 13), the hypothesis of Lemma 7 with `t = 1 − γ`: for every
`n ≥ 2` and every graph `G` on `n` vertices, `oneRoundProg γ n` (one attachment round,
`oneParams_h`) returns on the honest oracle a graph `H` with `G ⪯ H ⪯ a n^γ G`, `a = 970`, using at
most `b_γ n^{2−γ}` queries. For `n` failing the threshold test (`n < N_{t₀}`) the graph is learned
exactly with `n + C(n,2) ≤ n² ≤ N_{t₀} n^{2−γ}` queries (factor `49/25`). -/
theorem oneRoundProg_spec (hγ1 : 1 / 2 < γ) (hγ2 : γ < 2 / 3) {n : ℕ} (hn : 2 ≤ n)
    (G : WeightedGraph (Fin n)) :
    SpectralApprox G ((oneRoundProg γ n).eval G.cut) (aOne * (n : ℝ) ^ γ) ∧
      ((oneRoundProg γ n).cost G.cut : ℝ) ≤ bOne γ * (n : ℝ) ^ (2 - γ) := by
  have hn1 : 1 ≤ n := by omega
  have hq : 0 ≤ (n : ℝ) ^ (2 - γ) := by positivity
  have hN : (0 : ℝ) ≤ Nthr (tAbs γ) := Nat.cast_nonneg _
  by_cases hab : Absorb (tAbs γ) n
  · rw [oneRoundProg, ite_eq_left hab]
    obtain ⟨h1, h2⟩ := routeOne_spec hγ1 hγ2 hn hab G
    refine ⟨h1, h2.trans ?_⟩
    unfold bOne
    nlinarith
  · rw [oneRoundProg, ite_eq_right hab, Blocks.learnProg_eval, Blocks.learnProg_cost]
    refine ⟨(BSS.compress_spectral G).mono ?_, ?_⟩
    · have hnγ : (1 : ℝ) ≤ (n : ℝ) ^ γ := one_le_rpow_nat hn1 (by linarith)
      unfold aOne
      linarith
    · have hlt := lt_Nthr_of_not_absorb (tAbs_pos hγ2) (tAbs_le_half γ) hab
      have hnn : (((n + n.choose 2 : ℕ)) : ℝ) ≤ (n : ℝ) * n := by
        exact_mod_cast Blocks.add_choose_two_le n
      have hnN : (n : ℝ) ≤ Nthr (tAbs γ) := by exact_mod_cast hlt.le
      have hnq := n_le_rpow hn1 (by linarith : γ ≤ 1)
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      calc (((n + n.choose 2 : ℕ)) : ℝ) ≤ (n : ℝ) * n := hnn
        _ ≤ Nthr (tAbs γ) * (n : ℝ) ^ (2 - γ) := mul_le_mul hnN hnq hn0 hN
        _ ≤ bOne γ * (n : ℝ) ^ (2 - γ) := by
            unfold bOne
            nlinarith

/-- The family of programs run at every block of Lemma 7: `oneRoundProg γ m` (a single attachment
round) for `m ≥ 2`, and the empty program below two vertices. -/
def oneRoundFamily (γ : ℝ) (m : ℕ) : Comp (Finset (Fin m)) ℝ (WeightedGraph (Fin m)) :=
  if 2 ≤ m then oneRoundProg γ m else .pure 0

/-- **The program of Remark 13** for `n` vertices and target `β`: Lemma 7's program
`Blocks.blocksT` with `t = 1 − γ` and `a = 970`, given the family `oneRoundFamily γ` as data, so
that the program run at every block is `oneRoundProg γ` (a single attachment round). For
`β < 16 a` it learns the graph exactly and compresses it, as in Lemma 7. -/
def oneRoundT (γ : ℝ) (n : ℕ) (β : ℝ) : Comp (Finset (Fin n)) ℝ (WeightedGraph (Fin n)) :=
  Blocks.blocksT (oneRoundFamily γ) (1 - γ) aOne n β

/-- **Remark 13, the guarantee of Definition 6 for the program `oneRoundT γ n β`** (Lemma 7 for the
explicit family `oneRoundFamily γ`, `Blocks.blocksT_spec`, whose program at every block is
`oneRoundProg γ`, a single attachment round): for `1/2 < γ < 2/3`, every `n ≥ 2` and every target
`2 ≤ β ≤ n^γ`, on every honest oracle the output has at most `36 (n − 1)` positive edges and
`G ⪯ H ⪯ β G`, with at most `K n²/β` queries, `K = Cblk · a · b_γ` (`Cblk = 400`, `a = 970`,
`b_γ = 1887 + N_{t₀}`). -/
theorem oneRoundT_spec (hγ1 : 1 / 2 < γ) (hγ2 : γ < 2 / 3) {n : ℕ} (hn : 2 ≤ n) {β : ℝ}
    (hβ2 : 2 ≤ β) (hβn : β ≤ (n : ℝ) ^ γ) (G : WeightedGraph (Fin n)) :
    ((oneRoundT γ n β).eval G.cut).edgeCount ≤ 36 * (n - 1) ∧
      SpectralApprox G ((oneRoundT γ n β).eval G.cut) β ∧
      ((oneRoundT γ n β).cost G.cut : ℝ) ≤ Blocks.Cblk * aOne * bOne γ * (n : ℝ) ^ 2 / β := by
  have e1 : (1 : ℝ) - (1 - γ) = γ := by ring
  have e2 : (1 : ℝ) + (1 - γ) = 2 - γ := by ring
  refine Blocks.blocksT_spec (oneRoundFamily γ) (1 - γ) aOne (bOne γ) (by linarith)
    (by linarith) (by unfold aOne; norm_num) (one_le_bOne γ) (fun m hm H => ?_)
    (fun m hm H => ?_) hn hβ2 (by rwa [e1]) G
  · rw [oneRoundFamily, ite_eq_left hm, e1, e2]
    exact oneRoundProg_spec hγ1 hγ2 hm H
  · rw [oneRoundFamily, ite_eq_right (by omega), Search.Comp.cost_pure]

/-- **Remark 13** with explicit constants: for `1/2 < γ < 2/3`, `𝒯(1 − γ, Cblk · a · b_γ)`,
witnessed by the explicit program `oneRoundT γ n β` (`oneRoundT_spec`), whose program at every
block is `oneRoundProg γ`, a single attachment round. -/
theorem one_round_explicit (hγ1 : 1 / 2 < γ) (hγ2 : γ < 2 / 3) :
    TStatement (1 - γ) (Blocks.Cblk * aOne * bOne γ) := by
  intro n hn β hβ2 hβn
  rw [show (1 : ℝ) - (1 - γ) = γ by ring] at hβn
  exact ⟨oneRoundT γ n β, fun G => oneRoundT_spec hγ1 hγ2 hn hβ2 hβn G⟩

/-- **Remark 13** of det-sparsifier.tex (`rem:one-round`): for every fixed `1/2 < γ < 2/3`, a
single attachment round already gives `𝒯(1 − γ, K)` for a constant `K` depending only on `γ`:
distortion `α` with `O(n²/α)` queries for `α` up to `n^γ`. The witness is the explicit program
`oneRoundT γ n β` (`one_round_explicit`, `oneRoundT_spec`), which runs `oneRoundProg γ` at every
block. -/
theorem one_round (γ : ℝ) (hγ1 : 1 / 2 < γ) (hγ2 : γ < 2 / 3) : ∃ K : ℝ, TStatement (1 - γ) K :=
  ⟨_, one_round_explicit hγ1 hγ2⟩

end Main

end

end CutQueryComplexity.DeterministicSparsifier.OneRound
