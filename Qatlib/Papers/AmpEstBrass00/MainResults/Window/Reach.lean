/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpEstBrass00.MainResults.Window.Counterexample
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The bad window is actually reached in the source algorithm
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Window

open scoped Classical
open Real (sqrt pi)

open Finset hiding pi
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open BHMTQSearch
open scoped ENNReal

open Real (sin cos)

variable {θ : ℝ}

open Qatlib.Concepts.ProbabilityCore.Concentration.FiniteDecisionTree
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.AmplitudeCore.PayoffMedian.SignedMean
open Qatlib.Concepts.WalkSearch.QuantumAccess
open Qatlib.Foundations.BornMetrics.EventProbability
open RandomizedExecution

def fails := sourceFailMass (QFTMatrix 8) (qftMatrix_unitary (by decide)) 0 chosen

theorem fails_two (l : ℕ) (hl : qSearchWindow l = 2) :
    (fails l).toReal = 333/2048 := by
  let p := sourceQSearchRound (QFTMatrix 8) (qftMatrix_unitary (by decide)) 0 chosen l
  have ha : roundSuccessMass p = 5/8 + (1-5/8)*(145/256) := by
    rw [show p = sourceQSearchRound (QFTMatrix 8) (qftMatrix_unitary (by decide))
      0 chosen l from rfl,sourceRound_successMass,prepared,hl,pilot_window]
  let E := fun out : Option (Fin 8) × ℕ × ℕ => ∃ i, out.1 = some i
  have hc : event p (fun out => ¬ E out) = fails l := by
    apply Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_congr
    intro x
    rcases x with ⟨a,b⟩
    cases a <;> simp [E]
  have hh : event p E + fails l = 1 := by rw [← hc]; exact event_compl p E
  have h₁ : event p E ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      (Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_le_one _ _)
  have h₂ : fails l ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      (Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw.event_le_one _ _)
  change (event p E).toReal = _ at ha
  have ht := congrArg ENNReal.toReal hh
  rw [ENNReal.toReal_add h₁ h₂,ha,ENNReal.toReal_one] at ht
  linarith only [ht]

theorem reachable :
    (sourceSurvival (QFTMatrix 8) (qftMatrix_unitary (by decide)) 0 chosen 3).toReal =
      (333/2048:ℝ)^3 := by
  rw [sourceSurvival_eq_reachMass]
  change (fails 1 * (fails 2 * (fails 3 * 1))).toReal = _
  rw [mul_one,ENNReal.toReal_mul,ENNReal.toReal_mul,
    fails_two 1 (by decide),fails_two 2 (by decide),fails_two 3 (by decide)]
  ring

/-- Round 4 is reached with positive probability. Its direct test fails
with probability 3/8. The subsequent depth distribution violates (9). -/
theorem equation9 :
    let a := MeasureProb (preparedAAState (QFTMatrix 8) 0) chosen
    let M := qSearchWindow 4
    0 < a ∧ a < 3/4 ∧ M = 3 ∧
    0 < (sourceSurvival (QFTMatrix 8) (qftMatrix_unitary (by decide)) 0 chosen 3).toReal *
      (1-a) ∧
    sourceWindowAverage (QFTMatrix 8) 0 chosen M < 1/2 * (1-1/(2*(M:ℝ)*sqrt a)) := by
  dsimp only
  rw [prepared,reachable]
  exact ⟨by norm_num,by norm_num,by decide,by norm_num,violates⟩

end Qatlib.Papers.AmpEstBrass00.MainResults.Window
