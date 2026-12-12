import CutQueryComplexity.MatVecLowerBound.FinGadget
import CommunicationComplexity.Protocol.Compose

/-!
# Simulating matrix-vector queries by a two-party protocol

Alice holds a `0/1` matrix `Ya` and Bob a `0/1` matrix `Yb`, both `m × m`, and
`P = Ya Ybᵀ` (`prodMat`), so `P_ij` counts the `k` with `Ya i k` and `Yb j k`. The gadget of `P`
(`FinGadget.lean`) is the hidden graph.

* `treeProtocol`: a deterministic query tree whose queries are answered by protocols becomes one
  protocol. It runs the tree, answering each query by the corresponding protocol. Its output is
  the tree's output on the oracle given by those answers (`run_treeProtocol`). Its depth is at most
  the budget times the largest depth of an answer protocol (`depth_treeProtocol_le`).
* `queryProto q`: the answer protocol for the query set `q`. Let `a` and `b` be the indices `i`
  with `u_i ∈ q` and `v_j ∈ q`. Bob sends `Ybᵀ 1_b`, whose entries are at most `m`, and Alice
  replies with `P 1_b = Ya (Ybᵀ 1_b)`, whose entries are at most `m²`; symmetrically the players
  learn `Pᵀ 1_a`, and then the row sums `ρ = P 1` and column sums `ρ' = Pᵀ 1` the same way. Every
  number goes in binary, `L = ⌈log₂(m + 1)⌉` bits for entries at most `m` and `2L` bits for
  entries at most `m²`. The answer vector is a public function of these four vectors (`answerGV`),
  so the protocol outputs exactly `matVecRead` of the gadget (`run_queryProto`), with depth at
  most `12 m L` (`depth_queryProto_le`).
* `exists_simulation`: every deterministic matrix-vector tree with budget `k` is simulated by a
  protocol of depth at most `k · 12 m L`.
-/

namespace CutQueryComplexity.MatVecLowerBound

open Finset CommunicationComplexity CommunicationComplexity.Protocol

variable {m e : ℕ}

/-! ### Trees with protocol-answered queries -/

/-- Run the tree `D`, answering each query `i` by the protocol `ans i`. -/
def treeProtocol {X Y I A O : Type} (ans : I → Protocol X Y A) :
    {k : ℕ} → DTree I A O k → Protocol X Y O
  | 0, o => output o
  | _ + 1, Sum.inl o => output o
  | _ + 1, Sum.inr (i, next) => (ans i).bind fun a => treeProtocol ans (next a)

/-- The simulation outputs what the tree outputs on the oracle given by the answer protocols. -/
theorem run_treeProtocol {X Y I A O : Type} (ans : I → Protocol X Y A) {k : ℕ}
    (D : DTree I A O k) (x : X) (y : Y) :
    (treeProtocol ans D).run x y = D.eval fun i => (ans i).run x y := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rcases D with o | ⟨i, next⟩
      · rfl
      · simp only [treeProtocol, run_bind, ih]
        rfl

/-- The simulation has depth at most the budget times the depth of each answer protocol. -/
theorem depth_treeProtocol_le {X Y I A O : Type} (ans : I → Protocol X Y A) {K : ℕ}
    (hK : ∀ i, (ans i).depth ≤ K) {k : ℕ} (D : DTree I A O k) :
    (treeProtocol ans D).depth ≤ k * K := by
  induction k with
  | zero => simp [treeProtocol, depth]
  | succ k ih =>
      rcases D with o | ⟨i, next⟩
      · simp [treeProtocol, depth]
      · simp only [treeProtocol]
        refine (depth_bind_le _ _ fun a => ih (next a)).trans ?_
        have := hK i
        rw [Nat.succ_mul]
        omega

/-! ### Sending numbers -/

/-- Bit strings of length `B` and the numbers below `2^B`. -/
def bitsEquiv (B : ℕ) : (Fin B → Bool) ≃ Fin (2 ^ B) :=
  (Equiv.arrowCongr (Equiv.refl (Fin B)) finTwoEquiv.symm).trans finFunctionFinEquiv

/-- The `B` low bits of `n`. -/
def encodeNat (B n : ℕ) : Fin B → Bool :=
  (bitsEquiv B).symm ⟨n % 2 ^ B, Nat.mod_lt _ (Nat.two_pow_pos B)⟩

/-- The number with bits `w`. -/
def decodeNat (B : ℕ) (w : Fin B → Bool) : ℕ := (bitsEquiv B w : ℕ)

theorem decodeNat_encodeNat {B n : ℕ} (h : n < 2 ^ B) : decodeNat B (encodeNat B n) = n := by
  simp [decodeNat, encodeNat, Nat.mod_eq_of_lt h]

/-- Alice sends the number `g x` in `B` bits. Bob receives `g x % 2^B`, which is `g x` exactly when
`g x < 2^B`. -/
def aliceNat {X Y : Type} (B : ℕ) (g : X → ℕ) : Protocol X Y ℕ :=
  aliceSends B (fun x => encodeNat B (g x)) fun w => output (decodeNat B w)

/-- Bob sends the number `g y` in `B` bits. Alice receives `g y % 2^B`, which is `g y` exactly when
`g y < 2^B`. -/
def bobNat {X Y : Type} (B : ℕ) (g : Y → ℕ) : Protocol X Y ℕ :=
  bobSends B (fun y => encodeNat B (g y)) fun w => output (decodeNat B w)

/-- Alice sends the vector `g x` of `m` numbers, each in `B` bits (`aliceNat`); each entry is received
modulo `2^B`, so exactly when it is below `2^B` (`run_aliceVec`). -/
def aliceVec {X Y : Type} (B : ℕ) (g : X → Fin m → ℕ) : Protocol X Y (Fin m → ℕ) :=
  seqAll m fun i => aliceNat B fun x => g x i

/-- Bob sends the vector `g y` of `m` numbers, each in `B` bits (`bobNat`); each entry is received
modulo `2^B`, so exactly when it is below `2^B` (`run_bobVec`). -/
def bobVec {X Y : Type} (B : ℕ) (g : Y → Fin m → ℕ) : Protocol X Y (Fin m → ℕ) :=
  seqAll m fun i => bobNat B fun y => g y i

theorem run_aliceVec {X Y : Type} (B : ℕ) (g : X → Fin m → ℕ) (x : X) (y : Y)
    (h : ∀ i, g x i < 2 ^ B) : (aliceVec B g).run x y = g x := by
  funext i
  simp [aliceVec, aliceNat, run_aliceSends, run, decodeNat_encodeNat (h i)]

theorem run_bobVec {X Y : Type} (B : ℕ) (g : Y → Fin m → ℕ) (x : X) (y : Y)
    (h : ∀ i, g y i < 2 ^ B) : (bobVec B g).run x y = g y := by
  funext i
  simp [bobVec, bobNat, run_bobSends, run, decodeNat_encodeNat (h i)]

theorem depth_aliceNat_le {X Y : Type} (B : ℕ) (g : X → ℕ) : (aliceNat (Y := Y) B g).depth ≤ B :=
  (depth_aliceSends_le B _ _ (d := 0) fun w => by simp [depth]).trans (Nat.add_zero B).le

theorem depth_bobNat_le {X Y : Type} (B : ℕ) (g : Y → ℕ) : (bobNat (X := X) B g).depth ≤ B :=
  (depth_bobSends_le B _ _ (d := 0) fun w => by simp [depth]).trans (Nat.add_zero B).le

theorem depth_aliceVec_le {X Y : Type} (B : ℕ) (g : X → Fin m → ℕ) :
    (aliceVec (Y := Y) B g).depth ≤ m * B :=
  depth_seqAll_le _ _ fun _ => depth_aliceNat_le B _

theorem depth_bobVec_le {X Y : Type} (B : ℕ) (g : Y → Fin m → ℕ) :
    (bobVec (X := X) B g).depth ≤ m * B :=
  depth_seqAll_le _ _ fun _ => depth_bobNat_le B _

/-! ### The matrix `P = Ya Ybᵀ` -/

/-- A `0/1` matrix held by one player. -/
abbrev BoolMat (m : ℕ) := Fin m → Fin m → Bool

/-- `P = Ya Ybᵀ`: `P_ij = #{k | Ya i k ∧ Yb j k}`. -/
def prodMat (Ya Yb : BoolMat m) : Matrix (Fin m) (Fin m) ℕ :=
  fun i j => ∑ k, (Ya i k).toNat * (Yb j k).toNat

theorem prodMat_le (Ya Yb : BoolMat m) (i j : Fin m) : prodMat Ya Yb i j ≤ m := by
  calc prodMat Ya Yb i j ≤ ∑ _k : Fin m, 1 := Finset.sum_le_sum fun k _ =>
        (Nat.mul_le_mul (Bool.toNat_le _) (Bool.toNat_le _)).trans (by norm_num)
    _ = m := by simp

theorem admissible_prodMat (Ya Yb : BoolMat m) : Admissible m (prodMat Ya Yb) := by
  constructor
  · intro i
    calc rowSum (prodMat Ya Yb) i ≤ ∑ _j : Fin m, m := Finset.sum_le_sum fun j _ => prodMat_le _ _ _ _
      _ = m ^ 2 := by simp [sq]
  · intro j
    calc colSum (prodMat Ya Yb) j ≤ ∑ _i : Fin m, m := Finset.sum_le_sum fun i _ => prodMat_le _ _ _ _
      _ = m ^ 2 := by simp [sq]

/-! ### Learning `P 1_b` and `Pᵀ 1_a` -/

/-- The bit length `L = ⌈log₂(m + 1)⌉`, enough for every number up to `m`. -/
def bitLen (m : ℕ) : ℕ := Nat.clog 2 (m + 1)

theorem lt_two_pow_bitLen (m : ℕ) : m < 2 ^ bitLen m :=
  Nat.lt_of_succ_le (Nat.le_pow_clog (by norm_num) _)

theorem sq_lt_two_pow_bitLen (m : ℕ) : m ^ 2 < 2 ^ (2 * bitLen m) := by
  have h := lt_two_pow_bitLen m
  rw [pow_mul', sq, sq]
  exact Nat.mul_self_lt_mul_self h

/-- The players learn `(P 1_b)_i = ∑_{j ∈ b} P_ij`: Bob sends `w_k = ∑_{j ∈ b} Yb j k`, then Alice
sends `∑_k Ya i k w_k`. -/
def rowProto (b : Finset (Fin m)) : Protocol (BoolMat m) (BoolMat m) (Fin m → ℕ) :=
  (bobVec (bitLen m) fun Yb k => ∑ j ∈ b, (Yb j k).toNat).bind fun w =>
    aliceVec (2 * bitLen m) fun Ya i => ∑ k, (Ya i k).toNat * w k

/-- The players learn `(Pᵀ 1_a)_j = ∑_{i ∈ a} P_ij`: Alice sends `w_k = ∑_{i ∈ a} Ya i k`, then Bob
sends `∑_k Yb j k w_k`. -/
def colProto (a : Finset (Fin m)) : Protocol (BoolMat m) (BoolMat m) (Fin m → ℕ) :=
  (aliceVec (bitLen m) fun Ya k => ∑ i ∈ a, (Ya i k).toNat).bind fun w =>
    bobVec (2 * bitLen m) fun Yb j => ∑ k, (Yb j k).toNat * w k

theorem sum_toNat_le (s : Finset (Fin m)) (f : Fin m → Bool) : ∑ j ∈ s, (f j).toNat ≤ m :=
  calc ∑ j ∈ s, (f j).toNat ≤ ∑ _j ∈ s, 1 := Finset.sum_le_sum fun j _ => Bool.toNat_le _
    _ = s.card := by simp
    _ ≤ m := (Finset.card_le_univ s).trans (by simp)

theorem run_rowProto (b : Finset (Fin m)) (Ya Yb : BoolMat m) :
    (rowProto b).run Ya Yb = fun i => ∑ j ∈ b, prodMat Ya Yb i j := by
  have hw : ∀ k, ∑ j ∈ b, (Yb j k).toNat < 2 ^ bitLen m := fun k =>
    (sum_toNat_le b _).trans_lt (lt_two_pow_bitLen m)
  have heq : ∀ i, ∑ k, (Ya i k).toNat * ∑ j ∈ b, (Yb j k).toNat =
      ∑ j ∈ b, prodMat Ya Yb i j := by
    intro i
    simp only [prodMat, Finset.mul_sum]
    exact Finset.sum_comm
  have hv : ∀ i, ∑ k, (Ya i k).toNat * ∑ j ∈ b, (Yb j k).toNat < 2 ^ (2 * bitLen m) := by
    intro i
    rw [heq]
    calc ∑ j ∈ b, prodMat Ya Yb i j ≤ rowSum (prodMat Ya Yb) i :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ b) fun _ _ _ => Nat.zero_le _
      _ ≤ m ^ 2 := (admissible_prodMat Ya Yb).1 i
      _ < 2 ^ (2 * bitLen m) := sq_lt_two_pow_bitLen m
  rw [rowProto, run_bind, run_bobVec _ _ _ _ hw, run_aliceVec _ _ _ _ hv]
  funext i
  exact heq i

theorem run_colProto (a : Finset (Fin m)) (Ya Yb : BoolMat m) :
    (colProto a).run Ya Yb = fun j => ∑ i ∈ a, prodMat Ya Yb i j := by
  have hw : ∀ k, ∑ i ∈ a, (Ya i k).toNat < 2 ^ bitLen m := fun k =>
    (sum_toNat_le a _).trans_lt (lt_two_pow_bitLen m)
  have heq : ∀ j, ∑ k, (Yb j k).toNat * ∑ i ∈ a, (Ya i k).toNat =
      ∑ i ∈ a, prodMat Ya Yb i j := by
    intro j
    simp only [prodMat, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hv : ∀ j, ∑ k, (Yb j k).toNat * ∑ i ∈ a, (Ya i k).toNat < 2 ^ (2 * bitLen m) := by
    intro j
    rw [heq]
    calc ∑ i ∈ a, prodMat Ya Yb i j ≤ colSum (prodMat Ya Yb) j :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ a) fun _ _ _ => Nat.zero_le _
      _ ≤ m ^ 2 := (admissible_prodMat Ya Yb).2 j
      _ < 2 ^ (2 * bitLen m) := sq_lt_two_pow_bitLen m
  rw [colProto, run_bind, run_aliceVec _ _ _ _ hw, run_bobVec _ _ _ _ hv]
  funext j
  exact heq j

theorem depth_rowProto_le (b : Finset (Fin m)) : (rowProto b).depth ≤ 3 * m * bitLen m := by
  refine (depth_bind_le _ _ fun w => depth_aliceVec_le _ _).trans ?_
  have := depth_bobVec_le (X := BoolMat m) (bitLen m) fun (Yb : BoolMat m) k =>
    ∑ j ∈ b, (Yb j k).toNat
  nlinarith

theorem depth_colProto_le (a : Finset (Fin m)) : (colProto a).depth ≤ 3 * m * bitLen m := by
  refine (depth_bind_le _ _ fun w => depth_bobVec_le _ _).trans ?_
  have := depth_aliceVec_le (Y := BoolMat m) (bitLen m) fun (Ya : BoolMat m) k =>
    ∑ i ∈ a, (Ya i k).toNat
  nlinarith

/-! ### The answer to a query -/

/-- The answer `A_{G_P} 1_Q` at each vertex of the gadget, from `rb = P 1_b`, `ra = Pᵀ 1_a`, the
row sums `ρ` and the column sums `ρ'`, where `a` and `b` are the `u`- and `v`-indices of `Q`. -/
def answerGV (Q : Finset (GV m e)) (rb ra ρ ρ' : Fin m → ℕ) : GV m e → ℕ
  | Sum.inl i => rb i + (if i ∈ sV Q then 3 * delta m else 0) +
      (if Sum.inr (Sum.inr none) ∈ Q then delta m - ρ i else 0)
  | Sum.inr (Sum.inl j) => ra j + (if j ∈ sU Q then 3 * delta m else 0) +
      (if Sum.inr (Sum.inr none) ∈ Q then delta m - ρ' j else 0)
  | Sum.inr (Sum.inr none) => ∑ i ∈ sU Q, (delta m - ρ i) + ∑ j ∈ sV Q, (delta m - ρ' j) +
      3 * delta m * (sY Q).card
  | Sum.inr (Sum.inr (some _)) => if Sum.inr (Sum.inr none) ∈ Q then 3 * delta m else 0

/-- A sum over any shore splits into its `u`-, `v`-, anchor and pendant parts. -/
theorem sum_split {M : Type*} [AddCommMonoid M] (Q : Finset (GV m e)) (f : GV m e → M) :
    ∑ c ∈ Q, f c = ∑ i ∈ sU Q, f (Sum.inl i) + ∑ j ∈ sV Q, f (Sum.inr (Sum.inl j)) +
      ((if Sum.inr (Sum.inr none) ∈ Q then f (Sum.inr (Sum.inr none)) else 0) +
        ∑ k ∈ sY Q, f (Sum.inr (Sum.inr (some k)))) := by
  classical
  have h : ∑ c ∈ Q, f c = ∑ c, if c ∈ Q then f c else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [h, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_option, sU, sV, sY,
    Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, add_assoc]

/-- **The answer formula.** Column `c` of `A_{G_P} 1_Q` is `answerGV`, evaluated at `P 1_b`,
`Pᵀ 1_a`, `ρ` and `ρ'`. -/
theorem sum_wt_eq_answerGV (P : Matrix (Fin m) (Fin m) ℕ) (Q : Finset (GV m e)) (c : GV m e) :
    ∑ c' ∈ Q, wt P c' c =
      answerGV Q (fun i => ∑ j ∈ sV Q, P i j) (fun j => ∑ i ∈ sU Q, P i j) (rowSum P)
        (colSum P) c := by
  rw [sum_split]
  rcases c with i | j | _ | k
  · simp only [wt, half, answerGV, add_zero, zero_add, Finset.sum_const_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq]
  · simp only [wt, half, answerGV, add_zero, zero_add, Finset.sum_const_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq']
  · simp only [wt, half, answerGV, add_zero, zero_add, Finset.sum_const, smul_eq_mul, ite_self]
    ring
  · simp only [wt, half, answerGV, add_zero, zero_add, Finset.sum_const_zero]

/-! ### One query and the whole tree -/

/-- The answer protocol for the query set `q`. -/
noncomputable def queryProto (q : Finset (Fin (2 * m + 1 + e))) :
    Protocol (BoolMat m) (BoolMat m) (Fin (2 * m + 1 + e) → ℕ) :=
  let Q := q.map (gvEquiv m e).toEmbedding
  (rowProto (sV Q)).bind fun rb => (colProto (sU Q)).bind fun ra =>
    (rowProto univ).bind fun ρ => (colProto univ).bind fun ρ' =>
      output fun v => answerGV Q rb ra ρ ρ' (gvEquiv m e v)

/-- **The query protocol answers correctly:** it outputs `A_{G_P} 1_q` for `P = Ya Ybᵀ`. -/
theorem run_queryProto (q : Finset (Fin (2 * m + 1 + e))) (Ya Yb : BoolMat m) :
    (queryProto q).run Ya Yb =
      matVecRead (finGadget m e (prodMat Ya Yb) (admissible_prodMat Ya Yb)) q := by
  funext v
  simp only [queryProto, run_bind, run_rowProto, run_colProto, run]
  rw [finGadget, matVecRead_comap]
  simp only [gadget_w]
  rw [sum_wt_eq_answerGV]
  rfl

/-- **The query protocol communicates at most `12 m ⌈log₂(m + 1)⌉` bits.** -/
theorem depth_queryProto_le (q : Finset (Fin (2 * m + 1 + e))) :
    (queryProto q).depth ≤ 12 * m * bitLen m := by
  have h12 : 12 * m * bitLen m =
      3 * m * bitLen m + (3 * m * bitLen m + (3 * m * bitLen m + (3 * m * bitLen m + 0))) := by
    ring
  rw [h12]
  unfold queryProto
  refine (depth_bind_le _ _ fun rb => ?_).trans (Nat.add_le_add_right (depth_rowProto_le _) _)
  refine (depth_bind_le _ _ fun ra => ?_).trans (Nat.add_le_add_right (depth_colProto_le _) _)
  refine (depth_bind_le _ _ fun ρ => ?_).trans (Nat.add_le_add_right (depth_rowProto_le _) _)
  refine (depth_bind_le _ _ fun ρ' => ?_).trans (Nat.add_le_add_right (depth_colProto_le _) _)
  simp [depth]

/-- **The simulation.** Every deterministic matrix-vector tree with budget `k` on the gadgets is
simulated by a protocol of depth at most `k · 12 m ⌈log₂(m + 1)⌉` whose output, on matrices
`Ya`, `Yb`, is the tree's output on the gadget of `P = Ya Ybᵀ`. -/
theorem exists_simulation {O : Type} {k : ℕ}
    (D : DTree (Finset (Fin (2 * m + 1 + e))) (Fin (2 * m + 1 + e) → ℕ) O k) :
    ∃ π : Protocol (BoolMat m) (BoolMat m) O, π.depth ≤ k * (12 * m * bitLen m) ∧
      ∀ Ya Yb, π.run Ya Yb =
        D.eval (matVecRead (finGadget m e (prodMat Ya Yb) (admissible_prodMat Ya Yb))) := by
  refine ⟨treeProtocol queryProto D, depth_treeProtocol_le _ depth_queryProto_le D,
    fun Ya Yb => ?_⟩
  rw [run_treeProtocol]
  congr 1
  funext q
  exact run_queryProto q Ya Yb

end CutQueryComplexity.MatVecLowerBound
