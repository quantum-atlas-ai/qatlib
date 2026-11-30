/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.AEMeanReadout.LocalAEBackend.ActualRestartExpectation

@[expose] public section


namespace QatlibTests.ActualRestartExpectationCoreRegression
open Qatlib.Concepts.FairRandomBits.GeometricRetry
open Qatlib.Concepts.StoppingCore.BranchCostCore
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open Qatlib.Concepts.StoppingCore.BranchCostCore.GeneralExecution

/-! Regressions for actual first-stop records, zero fees, zero/unity success rates, and the
source fee unit. -/
set_option autoImplicit false
namespace ActualRestartExpectationRegression
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.RandomizedExecution
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend.ActualRestartExpectation
open Qatlib.Foundations.PureStateMath
open scoped ENNReal Topology

/-- Verifies the `angle_pos` regression under its original hypotheses. -/
private theorem angle_pos : (0 : ℝ) < Real.pi/6 := by positivity

/-- Verifies the `angle_lt` regression under its original hypotheses. -/
private theorem angle_lt : Real.pi/6 < Real.pi/2 := by linarith [Real.pi_pos]

/-- Verifies the `success_zero` regression under its original hypotheses. -/
private theorem success_zero : restartSuccessMass (Real.pi/6) 0=1/4 := by
  norm_num [restartSuccessMass,Real.sin_pi_div_six]

/-- Verifies the `success_one` regression under its original hypotheses. -/
private theorem success_one : restartSuccessMass (Real.pi/6) 1=1 := by
  have he : (2*((1 : ℕ) : ℝ)+1)*(Real.pi/6)=Real.pi/2 := by ring
  rw [restartSuccessMass,he,Real.sin_pi_div_two]
  norm_num

/-- With zero iterations failure is still possible, and each restart pays the initialization
and verification fees again. -/
example : expectedFee (Real.pi/6) 0 0=0 ∧ expectedFee (Real.pi/6) 0 2=8 := by
  constructor
  · rw [expectedFee_eq _ _ _ angle_pos angle_lt (by rw [success_zero]; norm_num),success_zero]
    norm_num
  · rw [expectedFee_eq _ _ _ angle_pos angle_lt (by rw [success_zero]; norm_num),success_zero]
    norm_num

/-- A real rotation preparation with one iteration succeeds with probability 1; two lookups
plus one verification are charged as 3. -/
example : expectedFee (Real.pi/6) 1 1=1 ∧ expectedFee (Real.pi/6) 1 3=3 := by
  constructor
  · rw [expectedFee_eq _ _ _ angle_pos angle_lt (by rw [success_one]; norm_num),success_one]
    norm_num
  · rw [expectedFee_eq _ _ _ angle_pos angle_lt (by rw [success_one]; norm_num),success_one]
    norm_num

example : BornRestartSpec (Qatlib.Concepts.AEMeanReadout.LocalAEBackend.smallRotation (Real.pi/6)) (Qatlib.Concepts.AEMeanReadout.LocalAEBackend.smallRotation_unitary _)
    0 {1} (Real.pi/6) 1 2 0 1 :=
  born_restart _ _ _ _ _ _ _ _ _ angle_pos angle_lt (Qatlib.Concepts.AEMeanReadout.LocalAEBackend.smallRotation_success _)
    (by rw [success_one]; norm_num)

/-- When all fees are zero the round records are still kept: the actual first-stop atom of
round 3 does not merge with the first two rounds. -/
example (coin : PMF Bool) (hp : 0 < coin true) :
    records coin hp 0 0 0 0 (3,0,0)=coin false^2*coin true := by
  have h := records_actual_mass coin hp 0 0 0 0 2
  have hg := branch_cost_geometric_retry_exact_receipt coin 1 1 (by omega) (by omega) 2
  exact h.trans hg

example (coin : PMF Bool) (hp : 0 < coin true) :
    CostedLaw.expectation (records coin hp 0 0 0 0) (fun r => (r.2.2 : ℝ≥0∞))=0 := by
  simpa using (records_expectations coin hp 0 0 0 0).2

/-- With no success event there is no fabricated first-stop PMF: the actual never-mass is 1
and the expected number of rounds is ∞. -/
example : generalNeverMass (branchClockNext (branchRetryNext (PMF.pure false) 1 1))
    (branchClockEmbed (.inr ()))=1 ∧ meanRounds (PMF.pure false)=⊤ := by
  exact ⟨zero_success_never _ (by simp),zero_success_infinite_rounds _ (by simp)⟩

example : Filter.Tendsto (fun s : ℝ => s*expectedFee (Real.arcsin s) (selectedDepth (Real.arcsin s))
    (2*selectedDepth (Real.arcsin s)+0+1))
    (𝓝[>] 0) (𝓝 (2*restartScaledExpectation)) := expected_fee_source_tendsto 2 0 1

example (θ : ℝ) (h0 : 0 < θ) (h1 : θ ≤ Real.pi/4) : 1 ≤ selectedDepth θ := by
  have hw := restartWindowDepth_spec θ h0 h1
  exact (restartIntegerOptimum_spec θ (restartWindowDepth θ) (by omega)).1

end ActualRestartExpectationRegression

end QatlibTests.ActualRestartExpectationCoreRegression
