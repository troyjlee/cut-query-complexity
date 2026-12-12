import CutQueryComplexity.MatVecLowerBound.Expected
import CutQueryComplexityChecks.AxiomAudit

/-!
# Theorem 45: endpoint statements and axiom audit

The randomized matrix-vector lower bound for minimum cut (Theorem 45 of [QGMC]). This file restates
the endpoint and its expected-cost form with their specifications unfolded, checks that the expected
form implies the endpoint, that the hypothesis can be met and that the hard family is nonempty, prints
the axioms of both endpoints, and audits every declaration of the nine `MatVecLowerBound` modules
transitively. Their module list is disjoint from those of
`CutQueryComplexityChecks.lean` and `CutQueryComplexityChecks/Endpoints.lean`. Run it with
`lake env lean --trust=0 CutQueryComplexityChecks/MatVecLowerBound.lean`.
-/

open CutQueryComplexity CutQueryComplexity.MatVecLowerBound

/-- Theorem 45 with `Target`, `FamilyFacts` and `matVecRead` unfolded. -/
example : ∃ κ : ℝ, 0 < κ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ (W : ℕ) (𝒢 : Set (CapacityGraph (Fin n) W)) (L : Finset (Finset (Fin n)))
      (H : CapacityGraph (Fin n) W),
      W ≤ 76 * n ^ 2 ∧
      (2 * L.card ≤ n ∧ (∀ S ∈ L, S.card = 2) ∧ H.toWeighted.edgeCount ≤ 2 * n ∧
        ∀ G ∈ 𝒢, G.toWeighted.support.Connected ∧
          (∀ S, IsMinCut G.toWeighted S → S ∈ L ∨ Sᶜ ∈ L) ∧
          ∀ X, 99 * H.cut X ≤ 100 * G.cut X ∧ G.cut X ≤ H.cut X) ∧
      ∀ (q : ℕ) (T : RTree (Finset (Fin n)) (Fin n → ℕ) ℕ q),
        T.SolvesWithError (fun (G : 𝒢) (x : Finset (Fin n)) (v : Fin n) => ∑ u ∈ x, (G.1.w u v : ℕ))
          (fun G o => (o : ℝ) = mincutValue G.1.toWeighted) (1 / 3) →
        ∃ G ∈ 𝒢, ∃ p ∈ (T.run (fun x v => ∑ u ∈ x, (G.w u v : ℕ))).support,
          κ * (n : ℝ) ≤ (p.2 : ℝ) * Real.log n :=
  target_iff_unfolded.mp matVec_lower_bound

/-- Theorem 45 with expected cost, with `TargetExpected`, `FamilyFacts`, `matVecRead` and
`RTree.expectedQueries` unfolded. -/
example : ∃ κ : ℝ, 0 < κ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ (W : ℕ) (𝒢 : Set (CapacityGraph (Fin n) W)) (L : Finset (Finset (Fin n)))
      (H : CapacityGraph (Fin n) W),
      W ≤ 76 * n ^ 2 ∧
      (2 * L.card ≤ n ∧ (∀ S ∈ L, S.card = 2) ∧ H.toWeighted.edgeCount ≤ 2 * n ∧
        ∀ G ∈ 𝒢, G.toWeighted.support.Connected ∧
          (∀ S, IsMinCut G.toWeighted S → S ∈ L ∨ Sᶜ ∈ L) ∧
          ∀ X, 99 * H.cut X ≤ 100 * G.cut X ∧ G.cut X ≤ H.cut X) ∧
      ∀ (q : ℕ) (T : RTree (Finset (Fin n)) (Fin n → ℕ) ℕ q),
        T.SolvesWithError (fun (G : 𝒢) (x : Finset (Fin n)) (v : Fin n) => ∑ u ∈ x, (G.1.w u v : ℕ))
          (fun G o => (o : ℝ) = mincutValue G.1.toWeighted) (1 / 3) →
        ∃ G ∈ 𝒢, κ * (n : ℝ) ≤
          (∑' p, T.run (fun x v => ∑ u ∈ x, (G.w u v : ℕ)) p * (p.2 : ENNReal)).toReal * Real.log n :=
  targetExpected_iff_unfolded.mp matVec_lower_bound_expected

/-- The expected-cost form is the stronger statement: it implies `Target`. -/
example : TargetExpected → Target := target_of_targetExpected

/-- The hypothesis of `Target` can be met on every family, with `n` queries and error `0`. -/
example {n W : ℕ} (𝒢 : Set (CapacityGraph (Fin n) W)) :
    ∃ T : MVTree n n, T.SolvesWithError (fun G : 𝒢 => matVecRead G.1)
      (fun G o => (o : ℝ) = mincutValue G.1.toWeighted) 0 :=
  exists_exact_solver 𝒢

/-- The singleton solver makes exactly `n` queries. -/
example {n W : ℕ} (G : CapacityGraph (Fin n) W) :
    (singletonSolver n).run (matVecRead G) = (rowsMinCut fun u v => (G.w u v : ℕ), n) :=
  singletonSolver_run G

/-- The hard family is nonempty: it contains the gadget of `P = 0`, which is `H`. -/
example (m e : ℕ) : finH m e ∈ disjFamily m e := by
  refine ⟨fun _ _ => false, fun _ _ => false, ?_⟩
  unfold finH
  congr 1
  funext i j
  simp [prodMat]

/-- Disjointness of `x, y ⊆ [m] × [m]` is a zero diagonal of `(matOf x) (matOf y)ᵀ`. -/
example (m : ℕ) (x y : Finset (Fin (m * m))) :
    Disjoint x y ↔ ∀ i, prodMat (matOf x) (matOf y) i i = 0 :=
  disjoint_iff_diag x y

/--
info: 'CutQueryComplexity.MatVecLowerBound.matVec_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms matVec_lower_bound

/--
info: 'CutQueryComplexity.MatVecLowerBound.exists_exact_solver' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_exact_solver

/--
info: 'CutQueryComplexity.MatVecLowerBound.matVec_lower_bound_expected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms matVec_lower_bound_expected

open CutQueryComplexityChecks.AxiomAudit

#audit_cut_axioms [
    CutQueryComplexity.MatVecLowerBound.Spec,
    CutQueryComplexity.MatVecLowerBound.Averaging,
    CutQueryComplexity.MatVecLowerBound.Relabel,
    CutQueryComplexity.MatVecLowerBound.Gadget,
    CutQueryComplexity.MatVecLowerBound.FinGadget,
    CutQueryComplexity.MatVecLowerBound.Simulation,
    CutQueryComplexity.MatVecLowerBound.Reduction,
    CutQueryComplexity.MatVecLowerBound.Endpoint,
    CutQueryComplexity.MatVecLowerBound.Expected]
  pins [
    CutQueryComplexity.MatVecLowerBound.target_iff_unfolded,
    CutQueryComplexity.RTree.exists_dtree_err,
    CutQueryComplexity.MatVecLowerBound.familyFacts_admissible,
    CutQueryComplexity.MatVecLowerBound.mincutValue_finGadget,
    CutQueryComplexity.MatVecLowerBound.exists_simulation,
    CutQueryComplexity.MatVecLowerBound.disjoint_iff_diag,
    CutQueryComplexity.MatVecLowerBound.exists_cost_publicCoin,
    CutQueryComplexity.MatVecLowerBound.exists_exact_solver,
    CutQueryComplexity.MatVecLowerBound.disjFamily_lower,
    CutQueryComplexity.MatVecLowerBound.matVec_lower_bound,
    CutQueryComplexity.MatVecLowerBound.exists_cost_publicCoin_of_error,
    CutQueryComplexity.MatVecLowerBound.targetExpected_iff_unfolded,
    CutQueryComplexity.MatVecLowerBound.target_of_targetExpected,
    CutQueryComplexity.MatVecLowerBound.disjFamily_lower_expected,
    CutQueryComplexity.MatVecLowerBound.matVec_lower_bound_expected]
