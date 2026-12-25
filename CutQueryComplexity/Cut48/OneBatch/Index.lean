import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite

/-!
# A nonadaptive INDEX transcript bound

The response at each preselected query splits into an address-independent data contribution
and an address-dependent contribution known to the decoder. No restrictions on postprocessing
are needed for the deterministic counting bound.
-/

namespace CutQueryComplexity.Cut48.OneBatch

variable {Address Answer : Type*} [Fintype Address] [Fintype Answer] {q : ℕ}

omit [Fintype Address] [Fintype Answer] in
theorem indexTranscript_injective
    (transcript : (Address → Bool) → (Fin q → Answer))
    (decode : Address → (Fin q → Answer) → Bool)
    (correct : ∀ f a, decode a (transcript f) = f a) :
    Function.Injective transcript := by
  intro f g h
  funext a
  rw [← correct f a, ← correct g a, h]

/-- Exact deterministic INDEX stores at least as many distinct transcripts as there are tables. -/
theorem indexTranscript_card
    (transcript : (Address → Bool) → (Fin q → Answer))
    (decode : Address → (Fin q → Answer) → Bool)
    (correct : ∀ f a, decode a (transcript f) = f a) :
    2 ^ Fintype.card Address ≤ Fintype.card Answer ^ q := by
  classical
  have h := Fintype.card_le_of_injective transcript (indexTranscript_injective transcript decode correct)
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h

/-- The condition needed for the graph lower bound: the data transcript determines the answer
to every address-specific query problem. -/
theorem batch_card_of_separation
    (transcript : (Address → Bool) → (Fin q → Answer))
    (separates : ∀ f g, transcript f = transcript g → ∀ a, f a = g a) :
    2 ^ Fintype.card Address ≤ Fintype.card Answer ^ q := by
  classical
  have h := Fintype.card_le_of_injective transcript (fun _ _ h => funext (separates _ _ h))
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h

end CutQueryComplexity.Cut48.OneBatch
