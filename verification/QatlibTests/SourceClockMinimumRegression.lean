/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.AmplitudeSearch.InterruptMin.ClockMinimumExecutor

@[expose] public section

open Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BosonFock.PermAnalysis Qatlib.Concepts.NativeNumerics.NlfftPipeline Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.QftPreparation.LocalQFTImplementation Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.WalkSearch.TwoLevelLower Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.BlockEncoding.StateBlockEncoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.FairRandomBits.FiniteCoinExecution Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT Qatlib.Concepts.LaurentPolys.CircleComplement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Concepts.ProbabilityCore.DistributionAA Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.SearchStopping.UnknownCount
open Qatlib.Concepts.AmplitudeSearch.Amplification
open Qatlib.Concepts.AmplitudeSearch.InterruptMin

/-! Source-clock regression: the boundary-crossing rule, zero successes, the real-valued initialization charge, the N=1 case, and non-lexicographic ties on the minimum. -/
set_option autoImplicit false
noncomputable section
namespace Tests.SourceClockMinimumRegression
open scoped Classical ENNReal BigOperators

example : queryBoundary 0 = 1 ∧ queryBoundary (1/2) = 1 ∧ queryBoundary 1 = 2 := by
  norm_num [queryBoundary]

/-- A charge exactly equal to the real-valued cutoff has not yet crossed the boundary; only the next query triggers the observation. -/
example : (1:ℕ) < queryBoundary 1 ∧ ¬ (2:ℕ) < queryBoundary 1 := by
  norm_num [queryBoundary]

lemma log_three_interval : 1 < binaryLog 3 ∧ binaryLog 3 < 2 := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · unfold binaryLog
    apply (lt_div_iff₀ hp).mpr
    simpa only [one_mul] using Real.log_lt_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) < 3)
  · unfold binaryLog
    apply (div_lt_iff₀ hp).mpr
    have h := Real.log_lt_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) < 4)
    have h4 : Real.log (4:ℝ) = 2*Real.log 2 := by
      convert Real.log_pow (2:ℝ) (2:ℕ) using 1
      norm_num
    linarith

/-- For N=3 the source initialization is strictly smaller than the native ceiling, so the two cannot be interchanged. -/
example : initCharge 3 = 2 ∧ binaryLog 3 < (initCharge 3 : ℝ) := by
  have hlo : 1 < Nat.ceil (binaryLog 3) := Nat.lt_ceil.mpr (by simpa using log_three_interval.1)
  have hhi : Nat.ceil (binaryLog 3) ≤ 2 := Nat.ceil_le.mpr log_three_interval.2.le
  have he : initCharge 3 = 2 := by
    unfold initCharge
    norm_num only [Nat.cast_ofNat]
    omega
  rw [he]
  exact ⟨rfl,log_three_interval.2⟩

def zeroSuccess : Fin (ExponentialSizes 2 0) × Option (Fin 2) :=
  (⟨0,(search_exponential_schedule 2 (by decide)).2.1 0⟩,some 0)

lemma zero_born_mass : AttemptMass ({0} : Finset (Fin 2)) (ExponentialSizes 2 0) zeroSuccess = (1/2:ℝ) := by
  change CheckedOutputMass ({0} : Finset (Fin 2)) 0 0 / (ExponentialSizes 2 0 : ℝ) = 1/2
  rw [(search_checked_attempt (by decide : 0 < Fintype.card (Fin 2)) ({0} : Finset (Fin 2)) 0).2.1 0]
  have hz : SearchState ({0} : Finset (Fin 2)) 0 = Qatlib.Foundations.PureStateMath.Uniform (Fin 2) := rfl
  rw [hz,search_uniform_born]
  norm_num [ExponentialSizes,ExponentialWidth]

/-- An actual zero-success Grover attempt carries 1/2 Born mass and is not deleted on account of the zero query charge. -/
def immediateToken : SourceToken 2 (by decide) 0 :=
  ⟨0,⟨zeroSuccess,by intro h; have he := congrArg Prod.snd h; cases he⟩⟩

example : (sourceEscapePMF 2 (by decide) ({0} : Finset (Fin 2)) 0 immediateToken).toReal = (1/2:ℝ) := by
  rw [sourceEscapePMF_toReal]
  change reach _ 0 * AttemptMass ({0} : Finset (Fin 2)) (ExponentialSizes 2 0) zeroSuccess = 1/2
  simp only [reach,Finset.range_zero,Finset.prod_empty,one_mul]
  exact zero_born_mass

example : rawAttemptReward 2 (by decide) ({0} : Finset (Fin 2)) 0 1
    (fun x => if x.2 = some 1 then 1 else 0) zeroSuccess = 1 := by
  norm_num [rawAttemptReward,zeroSuccess]

/-- With cutoff 0, the atomic initialization crosses the boundary yet the initialization state is still observed and the final comparison is executed. -/
example (T : Fin 2 → ℕ) (current : Fin 2) :
    sourceMinimumPMF T (by decide) 0 current =
      (partialObsPMF (by decide) (strictMarked T current) 0 0).bind
        (fun i => PMF.pure (checkedUpdate T current i)) := by
  simp [sourceMinimumPMF,outerPMF,binaryLog,(Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']

/-- Equal values do not descend lexicographically: the initial index 1 stays 1 even though index 0 also attains the minimum. -/
example : sourceMinimumPMF (fun _ : Fin 3 => (7:ℕ)) (by decide) (sourceTimeout 3) 1 = PMF.pure 1 := by
  apply sourceMinimumPMF_preserves_minimum
  intro j
  exact le_rfl

/-- For N=1 the consumer's explicit direct-return extension applies, so no infinite zero-charge retry loop is entered. -/
example (T : Fin 1 → ℕ) (budget : ℝ) : sourceSuccess T (by decide) budget = 1 := by
  unfold sourceSuccess
  have hmin (i : Fin 1) : ∀ j, T i ≤ T j := by
    intro j
    rw [show j = i from Subsingleton.elim _ _]
  have he : (fun i : Fin 1 => if ∀ j, T i ≤ T j then (1:ℝ≥0∞) else 0) = fun _ => 1 := by
    funext i
    rw [ite_eq_left (hmin i)]
  rw [he,sourceInitialEval_eq_expectation]
  simp only [expectation,mul_one,PMF.tsum_coe,ENNReal.toReal_one]

example : (1/2:ℝ) ≤ sourceSuccess (![7,7,2] : Fin 3 → ℕ) (by decide) (sourceTimeout 3) :=
  source_timeout_half _ _

#print axioms sourceCallEval_bellman
#print axioms sourceCall_completion_le
#print axioms source_completion_le_outer
#print axioms source_timeout_half
#print axioms Qatlib.Concepts.AmplitudeSearch.InterruptMin.source_timeout_success_and_expected_payoff
end Tests.SourceClockMinimumRegression
