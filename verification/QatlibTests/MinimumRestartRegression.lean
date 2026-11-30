/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module


public import Qatlib.Papers.QMinimum99.Amplification.SourceRestart

@[expose] public section


/-!
# Original-clock minimum-search restart regressions

Actual Born probabilities, finite deadline tails, literal independent outputs,
and strict reverse comparison on the two-entry table. The tied-value and
single-entry endpoints preserve the source executor's existing semantics.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Papers.QMinimum99.Amplification
open Qatlib.Concepts.AmplitudeSearch.Amplification
open Qatlib.Concepts.AmplitudeSearch.InterruptMin
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw (event)

namespace Tests.MinimumRestartRegression

/-- The first actual BBHT stage samples only zero iterations. -/
example : Qatlib.Concepts.SearchStopping.UnknownCount.ExponentialSizes 2 0 = 1 := by
  norm_num [Qatlib.Concepts.SearchStopping.UnknownCount.ExponentialSizes,
    Qatlib.Concepts.SearchStopping.UnknownCount.ExponentialWidth]

/-- Membership verification costs a query even when the public Grover clock charges zero. -/
example : QueryCount (LiftCircuit (SearchCircuit (Fin 2) 0)) +
    QueryCount ([Step.query] : Circuit (Fin 2 × Bool)) = 1 :=
  (search_checked_attempt (by decide : 0 < Fintype.card (Fin 2)) twoMarked 0).1

/-- Every later actual stage has the two available Grover iteration counts. -/
example (k : ℕ) : Qatlib.Concepts.SearchStopping.UnknownCount.ExponentialSizes 2 (k+1) = 2 :=
  schedule_two _ (by omega)

/-- Zero and one actual Grover iteration each have half marked Born mass. -/
example : Qatlib.Foundations.PureStateMath.MeasureProb
      (Qatlib.Concepts.QueryComplexity.AdaptiveQuery.SearchState twoMarked 0) twoMarked = 1/2 ∧
    Qatlib.Foundations.PureStateMath.MeasureProb
      (Qatlib.Concepts.QueryComplexity.AdaptiveQuery.SearchState twoMarked 1) twoMarked = 1/2 :=
  ⟨born_half 0, born_half 1⟩

/-- The final one-query prefix observation retains half mass at each actual address. -/
example : partialObsMass twoMarked 1 1 0 = 1/2 ∧ partialObsMass twoMarked 1 1 1 = 1/2 :=
  ⟨partial_good, partial_bad⟩

/-- At the unit nominal deadline the exact actual bad-output probability is one twelfth. -/
example : (event (sourceInitialPMF twoTable (by decide) 1) (fun i => i = 1)).toReal = 1/12 := by
  rw [source_failure 1 le_rfl]
  norm_num

/-- Fractional source-clock time keeps the same exact query-boundary tail. -/
example : (event (sourceInitialPMF twoTable (by decide) (3/2)) (fun i => i = 1)).toReal = 1/12 := by
  rw [source_failure (3/2) (by norm_num)]
  have hf : Nat.floor (3/2:ℝ) = 1 :=
    (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  rw [hf]
  norm_num

/-- The printed and doubled source deadlines cross exactly 33 and 66 integer boundaries. -/
example : Nat.floor (sourceTimeout 2) = 33 ∧ Nat.floor (2*sourceTimeout 2) = 66 := timeout_floors

/-- Two literal independent runs have the exact source-model failure mass. -/
example : (event
    (Qatlib.Papers.QMinimum99.Amplification.sourceIndependentRuns twoTable (by decide) 2 (by decide))
    (fun i => i = 1)).toReal = (1/16:ℝ)*(1/3:ℝ)^66 := repeat_failure

/-- A single doubled-timeout actual execution has four times that failure mass. -/
example : (event (sourceInitialPMF twoTable (by decide) (2*sourceTimeout 2)) (fun i => i = 1)).toReal =
    4*(event
      (Qatlib.Papers.QMinimum99.Amplification.sourceIndependentRuns twoTable (by decide) 2 (by decide))
      (fun i => i = 1)).toReal := by
  rw [longer_failure, repeat_failure]
  ring

/-- The exact actual success comparison is strictly reversed on this source input. -/
example : sourceSuccess twoTable (by decide) (2*sourceTimeout 2) <
    (event
      (Qatlib.Papers.QMinimum99.Amplification.sourceIndependentRuns twoTable (by decide) 2 (by decide))
      (fun i => ∀ j, twoTable i ≤ twoTable j)).toReal := longer_worse

/-- The valid original half-success guarantee continues to hold on the same actual table. -/
example : (1/2:ℝ) ≤ sourceSuccess twoTable (by decide) (sourceTimeout 2) := source_timeout_half _ _

/-- The valid independent-repetition guarantee continues to hold for two genuine outputs. -/
example : ENNReal.ofReal (1-(1/2:ℝ)^2) ≤
    event
      (Qatlib.Papers.QMinimum99.Amplification.sourceIndependentRuns twoTable (by decide) 2 (by decide))
      (fun i => ∀ j, twoTable i ≤ twoTable j) :=
  Qatlib.Papers.QMinimum99.Amplification.sourceIndependent_success _ _ _ _

/-- A tied table has certain actual success at every source-clock deadline. -/
example (d : ℝ) : sourceSuccess (fun _ : Fin 2 => (7:ℕ)) (by decide) d = 1 := by
  unfold sourceSuccess
  have he : (fun _ : Fin 2 => if ∀ _ : Fin 2, (7:ℕ) ≤ 7 then (1:ℝ≥0∞) else 0) = fun _ => 1 := by
    funext i
    simp
  rw [he, sourceInitialEval_eq_expectation]
  simp only [expectation, mul_one, PMF.tsum_coe, ENNReal.toReal_one]

/-- The single-entry actual executor also returns its minimum with certainty. -/
example (T : Fin 1 → ℕ) (d : ℝ) : sourceSuccess T (by decide) d = 1 := by
  unfold sourceSuccess
  have he : (fun i : Fin 1 => if ∀ j, T i ≤ T j then (1:ℝ≥0∞) else 0) = fun _ => 1 := by
    funext i
    have hm : ∀ j, T i ≤ T j := by intro j; rw [Subsingleton.elim i j]
    simp [hm]
  rw [he, sourceInitialEval_eq_expectation]
  simp only [expectation, mul_one, PMF.tsum_coe, ENNReal.toReal_one]

#print axioms source_failure
#print axioms longer_worse
#print axioms repeat_failure
#print axioms partial_good

end Tests.MinimumRestartRegression
