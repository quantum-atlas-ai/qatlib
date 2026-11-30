/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Order.Floor.Semifield
public import Qatlib.Foundations.InstrumentCore.Measurement.Basic
public import Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument
public import Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
public import Qatlib.Foundations.PureStateMath.MixedState
public import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedCircuit
public import Qatlib.Concepts.SdpDuality.ConeSeparation.DualMixtureDensityInput
public meta import Mathlib.Data.Fin.VecNotation
public meta import Qatlib.Concepts.MpsAdaptation.MpsTransfer.DualMixtureMassApproximation

@[expose] public section

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.FairRandomBits.FiniteCoinExecution
open Qatlib.Foundations.InstrumentCore.Measurement

namespace QatlibTests.DualMixtureDensityInputCoreRegression
open Qatlib.Concepts.AdaptiveCP.BranchTrace.CompletelyPositive
open Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridProgram
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.AdversaryBounds.AdvDuality.BranchTrace
open Qatlib.Concepts.AdaptiveCP.BranchTrace.QuantumChannel
open Qatlib.Concepts.FairRandomBits.RationalReject
open Qatlib.Concepts.SdpDuality.ConeSeparation
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.AdversaryBounds.AdvDuality.HybridCounts
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.QueryComplexity.DegreeMethod.HasDiscard
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw

/-! # Strict consumer for genuinely mixed states, computed masses, and the timeout accounting -/
set_option autoImplicit false
noncomputable section
namespace Qatlib.CertifiedStage.DualMixtureDensityInput.Regression
open Qatlib.Foundations.PureStateMath
open scoped Classical ENNReal ComplexOrder

def measured : HybridProgram 2 (Fin 2) :=
  .step .query (.step (.gate 1) (.measure 2 id fun i => .ret i))

def mixedFamily : Family 1 2 2 where
  program := fun _ => measured
  legal := fun _ => ⟨one_mem _, fun _ => trivial⟩
  oracle := 1
  oracle_unitary := one_mem _
  state := mixedFeedbackInput
  density := mixed_feedback_consumer_data.1

/-- Verifies the `genuinely_mixed` regression under its original hypotheses. -/
theorem genuinely_mixed : ¬ Qatlib.Foundations.PureStateMath.IsPureDensityOperator mixedFamily.state :=
  mixed_feedback_consumer_data.2.1

/-- The identity query and the identity gate still execute and are billed; each Born branch has weight one half. -/
theorem mixed_output (i : Fin 2) : mixedFamily.realOutput 0 i = 1/2 := by
  rw [Family.realOutput, mixedFamily.output_density_eval]
  simp only [mixedFamily, measured, HybridProgram.evalDensity]
  simp only [Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch_apply, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  fin_cases i <;>
    norm_num [Matrix.trace, Matrix.mul_apply, Qatlib.Foundations.InstrumentCore.Measurement.Projector, mixedFeedbackInput,
      Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply, Matrix.conjTranspose_apply]

def oneWeight : Fin 1 → ℕ := fun _ => 1

/-- Verifies the `positive` regression under its original hypotheses. -/
theorem positive : 0 < weightTotal oneWeight := by norm_num [oneWeight, weightTotal]

/-- Verifies the `capacity` regression under its original hypotheses. -/
theorem capacity : weightTotal oneWeight ≤ 2^1 := by norm_num [oneWeight, weightTotal]

/-- Verifies the `mixed_capped_output` regression under its original hypotheses. -/
theorem mixed_capped_output (i : Fin 2) :
    (mixedFamily.cappedProgram oneWeight 1 1).evalDensity mixedFamily.oracle mixedFamily.state
      (fun j σ => (Matrix.trace σ).re * if j = some i then 1 else 0) = 1/4 := by
  rw [mixedFamily.cappedProgram_density_receipt, mixedFamily.capped_some _ _ _ positive capacity]
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum (by
    intro u _
    exact ENNReal.mul_ne_top (ENNReal.div_ne_top (by simp) (by norm_num [weightTotal, oneWeight]))
      ((mixedFamily.output u).apply_ne_top i))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast]
  have ho : (mixedFamily.output 0 i).toReal = 1/2 := mixed_output i
  norm_num [Fin.sum_univ_one, ho, oneWeight, weightTotal,
    rationalRejectMass, Qatlib.Concepts.FairRandomBits.FiniteCoinExecution.coinRejectMass]

/-- Verifies the `mixed_timeout` regression under its original hypotheses. -/
theorem mixed_timeout :
    (mixedFamily.cappedProgram oneWeight 1 1).evalDensity mixedFamily.oracle mixedFamily.state
      (fun j σ => (Matrix.trace σ).re * if j = none then 1 else 0) = 1/2 := by
  rw [mixedFamily.cappedProgram_density_receipt, mixedFamily.capped_none _ _ _ capacity]
  norm_num [rationalRejectMass, Qatlib.Concepts.FairRandomBits.FiniteCoinExecution.coinRejectMass, oneWeight, weightTotal]

/-- The unchanged program syntax acts on a genuinely mixed state; no pure-state preparation witness needs to be provided. -/
theorem same_program_arbitrary_density (ρ : Qatlib.Foundations.PureStateMath.Operator 2) (hρ : Qatlib.Foundations.PureStateMath.IsDensityOperator ρ) :
    (mixedFamily.withDensity ρ hρ).cappedProgram oneWeight 1 1 =
      mixedFamily.cappedProgram oneWeight 1 1 := rfl

/-- Verifies the `mixed_component_cost` regression under its original hypotheses. -/
theorem mixed_component_cost (g : HybridCounts → ℕ) :
    measured.evalDensityCounts 1 mixedFeedbackInput HybridCounts.zero
      (fun _ σ c => (Matrix.trace σ).re*(g c : ℝ)) = (g ⟨1,1,1,0⟩ : ℝ) := by
  simp only [measured, HybridProgram.evalDensityCounts, HybridCounts.zero, HybridCounts.plus]
  simp only [Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch_apply, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  norm_num [Matrix.trace, Matrix.mul_apply, Qatlib.Foundations.InstrumentCore.Measurement.Projector, mixedFeedbackInput,
    Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply, Matrix.conjTranspose_apply]
  ring

/-- Verifies the `four_ledgers_receipt` regression under its original hypotheses. -/
theorem four_ledgers_receipt (g : HybridCounts → ℕ) :
    (mixedFamily.cappedProgram oneWeight 1 1).evalDensityCounts mixedFamily.oracle mixedFamily.state
      HybridCounts.zero (fun _ σ c => (Matrix.trace σ).re*(g c : ℝ)) =
      (CostedLaw.expectation (mixedFamily.capped oneWeight 1 1)
        (fun r => ENNReal.ofReal (g (mixedFamily.cappedCounts r) : ℝ))).toReal :=
  mixedFamily.cappedProgram_density_count_receipt _ _ _ _ (fun _ _ => Nat.cast_nonneg _)

/-- Zero fuel retains the full timeout, with total ℓ1 distance 2 including the timeout branch; it cannot be misreported as τ = 1. -/
theorem zero_cap_joint_l1 :
    (∑ i : Option (Fin 2), |(((mixedFamily.capped oneWeight 1 0).map mixedFamily.cappedValue) i).toReal-
      ((((mixedFamily.stopped oneWeight 1 positive capacity).map mixedFamily.value).map some) i).toReal|) = 2 := by
  simpa using mixedFamily.capped_l1 oneWeight 1 0 positive capacity

/-- Verifies the `zero_cap_success_l1` regression under its original hypotheses. -/
theorem zero_cap_success_l1 :
    (∑ i, |(((mixedFamily.capped oneWeight 1 0).map mixedFamily.cappedValue) (some i)).toReal-
      (((mixedFamily.stopped oneWeight 1 positive capacity).map mixedFamily.value) i).toReal|) = 1 := by
  simpa using mixedFamily.capped_success_l1 oneWeight 1 0 positive capacity

/-- info: [1 / 2, 3 / 4] -/
#guard_msgs in
#eval List.ofFn (gridMass (![1/3,2/3] : Fin 2 → ℚ) 3)

/-- info: [4, 6] -/
#guard_msgs in
#eval List.ofFn (gridWeights (![1/3,2/3] : Fin 2 → ℚ) 3)

/-- Both the values of the executable table and its mass error are produced by the algorithm. -/
theorem computed_grid : gridMass (![1/3,2/3] : Fin 2 → ℚ) 3 = ![1/2,3/4] := by
  funext i
  fin_cases i <;> norm_num [gridMass]

/-- Verifies the `computed_weights` regression under its original hypotheses. -/
theorem computed_weights : gridWeights (![1/3,2/3] : Fin 2 → ℚ) 3 = ![4,6] := by
  unfold gridWeights
  rw [computed_grid]
  funext i
  fin_cases i <;> norm_num [intWeights, commonDen, Fin.prod_univ_succ, Int.toNat]

/-- Verifies the `nonzero_grid_error` regression under its original hypotheses. -/
theorem nonzero_grid_error :
    (∑ i, |(gridMass (![1/3,2/3] : Fin 2 → ℚ) 3 i : ℝ)-((![1/3,2/3] : Fin 2 → ℚ) i : ℝ)|) = 1/4 := by
  rw [computed_grid]
  norm_num [Fin.sum_univ_succ]

/-- With a zero offset but positive total mass, the exact program still yields y = Lp. -/
theorem zero_offset_actual :
    let w := intWeights (selectorMasses 1 0 (fun _ => (1 : ℚ)))
    ∃ hW : 0 < weightTotal w,
      ∀ i, dualVector mixedFamily 0 0 (fun _ => 1) i =
        dualScale 1 0 (fun _ => 1) *
          ((((mixedFamily.withOffset 0).stopped w (blockWidth w) hW
            (blockWidth_capacity w)).map (mixedFamily.withOffset 0).value) i).toReal := by
  have hS : 0 < ∑ u, (selectorMasses 1 0 (fun _ => (1 : ℚ)) u : ℝ) := by
    norm_num [selectorMasses_sum]
  exact ⟨(intWeights_normalization _ (selectorMasses_nonneg _ _ (by norm_num) (by simp)) hS).1,
    by simpa only [Rat.cast_zero, Rat.cast_one] using
      (dual_actual_output_nonnegative mixedFamily 0 (by decide) 0 (fun _ => 1)
        (by norm_num) (by simp) hS).2⟩

/-- The input record carries only the data required for this construction; no unproven facts about a full MMW run are attached. -/
def history : Qatlib.Concepts.SdpDuality.ConeSeparation.History 1 2 2 1 3 1 1 1 where
  samplers := mixedFamily
  records := fun t => {
    law := fun _ => mixedFamily.realOutput t
    draws := fun _ _ _ => 0
    measA := fun _ _ _ _ => 0
    measC := fun _ _ _ => 0
    idx := fun _ _ _ => 0 }
  candidate := fun _ => 0
  massIndex := fun _ => 2
  law_eq := fun _ _ => rfl

/-- Verifies the `same_record_mass` regression under its original hypotheses. -/
theorem same_record_mass : (Qatlib.Concepts.SdpDuality.ConeSeparation.densityMasses history) (1/3) (2/3) 1 1 = ![1/3,1] := by
  funext i
  fin_cases i <;> norm_num [history, Qatlib.Concepts.SdpDuality.ConeSeparation.densityMasses, selectorMasses, Qatlib.Concepts.SdpDuality.ConeSeparation.History.masses]

/-- Verifies the `same_record_computed_weight` regression under its original hypotheses. -/
theorem same_record_computed_weight : (Qatlib.Concepts.SdpDuality.ConeSeparation.densityWeights history) (1/3) (2/3) 1 1 3 = ![4,10] := by
  unfold Qatlib.Concepts.SdpDuality.ConeSeparation.densityWeights
  rw [same_record_mass]
  have he : gridMass (![1/3,1] : Fin 2 → ℚ) 3 = ![1/2,5/4] := by
    funext i; fin_cases i <;> norm_num [gridMass]
  unfold gridWeights
  rw [he]
  funext i
  fin_cases i <;> norm_num [intWeights, commonDen, Fin.prod_univ_succ, Int.toNat]

example (n fuel : ℕ) :
    let w := (Qatlib.Concepts.SdpDuality.ConeSeparation.densityWeights history) (1/3) (2/3) 1 1 n
    let F := history.samplers.withOffset 0
    (∑ i, |(F.cappedProgram w (blockWidth w) fuel).evalDensity F.oracle F.state
      (fun j σ => (Matrix.trace σ).re * if j = some i then 1 else 0)-
        Qatlib.Concepts.SdpDuality.ConeSeparation.sdpDualSampleDist
          2 (2/3) 1 1 0 (history.rounds (1/3)) 1 i|) ≤
      (rationalRejectMass w (blockWidth w)^fuel).toReal+2*((2/(n+1 : ℝ))/(4/3)) := by
  have h := (Qatlib.Concepts.SdpDuality.ConeSeparation.density_certificate_error history) (by decide) (1/3) (2/3) 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0 n fuel
  have hs : (∑ u, ((Qatlib.Concepts.SdpDuality.ConeSeparation.densityMasses history) (1/3) (2/3) 1 1 u : ℝ)) = 4/3 := by
    rw [same_record_mass]
    norm_num [Fin.sum_univ_succ]
  dsimp only at h
  norm_num [hs] at h
  simpa [Fin.sum_univ_succ] using h

end Qatlib.CertifiedStage.DualMixtureDensityInput.Regression

end

end QatlibTests.DualMixtureDensityInputCoreRegression
