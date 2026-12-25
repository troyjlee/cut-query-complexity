import CommunicationComplexity.Information.Index

set_option autoImplicit false

/-! # Public-coin one-batch INDEX lower bound

A seed fixes the whole batch before any replies. Only the address-independent
reply contributions need to be transmitted; address masks and all
postprocessing are free for Bob.
-/

namespace CutQueryComplexity.Cut48.OneBatch

open CommunicationComplexity CommunicationComplexity.LProtocol

variable {Address Answer : Type*} [Fintype Address] [Fintype Answer] {q m : ℕ}

/-- Randomized analogue of transcript-card counting. The proof compiles the
batch into the communication library's genuine public-coin INDEX protocol. -/
theorem randomized_index_transcript_bound
    (μ : FinDist (Fin m))
    (message : Fin m → (Address → Bool) → (Fin q → Answer))
    (decode : Fin m → Address → (Fin q → Answer) → Bool)
    (herr : ∀ x i, (∑ r, μ.prob r * (if decode r i (message r x) = x i then 0 else 1)) ≤ 1/3) :
    (Fintype.card Address : ℝ) / 15 ≤ (q : ℝ) * (Nat.clog 2 (Fintype.card Answer) : ℝ) := by
  classical
  let n := Fintype.card Address
  let c := q * Nat.clog 2 (Fintype.card Answer)
  let a := Fintype.equivFin Address
  obtain ⟨e⟩ : Nonempty ((Fin q → Answer) ↪ (Fin c → Bool)) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
      change Fintype.card Answer ^ q ≤ 2 ^ (q * Nat.clog 2 (Fintype.card Answer))
      rw [Nat.mul_comm q, pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
  let out (r : Fin m) (z : Fin c → Bool) (i : Fin n) : Bool :=
    if h : ∃ y, e y = z then decode r (a.symm i) h.choose else false
  have hout (r : Fin m) (y : Fin q → Answer) (i : Fin n) :
      out r (e y) i = decode r (a.symm i) y := by
    have h : ∃ z, e z = e y := ⟨y, rfl⟩
    have he := e.injective h.choose_spec
    simp only [out, dif_pos h, he]
  let π (r : Fin m) : LProtocol (Fin n → Bool) (Fin n) Bool :=
    aliceSendsThenBob c (fun x => e (message r (x ∘ a))) (out r)
  have hπ : HasOneWayPublicCoinProtocol (index n) (1 / 3) c := by
    refine ⟨m, μ, π, fun r _ => ⟨depth_aliceSendsThenBob _ _ _, isOneWay_aliceSendsThenBob _ _ _⟩,
      fun x i _ => ?_⟩
    have hi : (x ∘ a) (a.symm i) = x i := by simp
    simpa only [oneWayErrProb, wrong, index, Problem.total, π, run_aliceSendsThenBob, hout, hi] using
      herr (x ∘ a) (a.symm i)
  have hbound := indexOneWayLowerBound n (1 / 3) c (by norm_num) (by norm_num) hπ
  have hgap := index_oneThird_gap_gt
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h : (n : ℝ) / 15 ≤ c := by nlinarith
  simpa only [n, c, Nat.cast_mul] using h

/-- Direct lifting lemma for nonadaptive cut-style queries: the data term may
depend on the table and the selected query, but not the selector address.
The independently address-dependent part need not be bounded in bits. -/
theorem randomized_batch_of_address_offsets
    {Query Reply : Type*}
    (μ : FinDist (Fin m)) (query : Fin m → Fin q → Query)
    (dataReply : (Address → Bool) → Query → Answer)
    (addressReply : Address → Query → Reply)
    (combine : Answer → Reply → Reply)
    (postprocess : Fin m → Address → (Fin q → Reply) → Bool)
    (herr : ∀ x i, (∑ r, μ.prob r * (if
      postprocess r i (fun j => combine (dataReply x (query r j)) (addressReply i (query r j))) = x i
        then 0 else 1)) ≤ 1/3) :
    (Fintype.card Address : ℝ) / 15 ≤ (q : ℝ) * (Nat.clog 2 (Fintype.card Answer) : ℝ) :=
  randomized_index_transcript_bound μ (fun r x j => dataReply x (query r j))
    (fun r i y => postprocess r i fun j => combine (y j) (addressReply i (query r j))) herr

end CutQueryComplexity.Cut48.OneBatch

#print axioms CutQueryComplexity.Cut48.OneBatch.randomized_batch_of_address_offsets
