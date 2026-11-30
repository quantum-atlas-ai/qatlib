/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.SketchSpectral.EvenSVT.NumericsDefs
public import Qatlib.Concepts.SketchSpectral.SketchAnalysis.SketchArithmeticDefs
public import Qatlib.Papers.LowRankMatrix19.SQFramework.SqClosureEstimationDefs
public import Qatlib.Papers.LowRankMatrix19.SQFramework.SqClosureEstimation

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.SketchSpectral.EvenSVT
open Qatlib.Concepts.SketchSpectral.SketchAnalysis
open Qatlib.Papers.LowRankMatrix19.SQFramework
open Qatlib.Concepts.BosonFock.PermAnalysis Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Concepts.ProbabilityCore.DistributionAA Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.SchattenDiamond.DiamondNorm Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Foundations.IntervalArith.IntervalOps
open Qatlib.Concepts.AdversaryBounds.AdvDuality.CacheOp
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist
open Qatlib.Concepts.MonteCarloMean.PilotVariance
open Qatlib.Concepts.SketchArith.SketchBuild

/-!
# Strict regression for the closure-estimation layer

This file is a strict consumer of the closure-estimation construction:

1. `consumer_unbiased`: on the concrete 1×1 source, the pilot energy
   estimate is **unbiased** for the source energy — the prerequisite for using
   the pilot when the envelope/energy is unknown.
2. `consumer_over_estimate`: under the concrete pilot good event, the
   certified over-estimate `ê/(1-c)` is a strict over-estimate of the source
   energy.
3. `consumer_budget`: the main-phase sample count is determined by the
   pilot and, under the certified over-estimate, achieves the target error
   `εE/2`.
4. `consumer_alias_law`: under concrete explicit weights, the probabilities
   of the alias distribution are `w i / W`.
5. `consumer_alias_degenerate`: **the zero-weight degenerate branch** — an
   item of zero weight has probability `0`.
6. `consumer_cost`: preprocessing takes `O(n)` steps and `O(n)` space, and
   the total cost is `O(n+q)`.
7. `consumer_amortization`: the condition for preprocessing **not to
   dominate** is `q ≥ 2n+1`.
8. `consumer_bit_time`: the bit-machine time of the same SQ run is strictly
   larger than its RAM-model operation count.
9. `consumer_fair_bits`: the fair-bit consumption of the same SQ run.
10. `consumer_rational_pilot`: the rational pilot moments, cast to the
    reals, agree with the real-valued averages.
11. `consumer_fixed_point`: at fixed-point precision the rounding error is
    at most one scale unit.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace QuantumAlgorithm
namespace SampleQueryClosureEstimation

open Matrix
open scoped Classical BigOperators Matrix.Norms.Frobenius

/-! ## Shared test data -/

/-- The concrete 1×1 source matrix `[1]`. -/
def testUnit : Matrix (Fin 1) (Fin 1) ℂ := ![![1]]

/-- The source energy of `testUnit` is positive. -/
theorem testUnit_pos : 0 < sketchSquared testUnit := by
  norm_num [testUnit, sketchSquared, sketchRowSquared, Complex.normSq_apply]

/-! ## The pilot sampling strategy for unknown envelope/energy -/

/-- **Consumer**: on the concrete 1×1 source with 1 pilot record, the pilot
energy estimate is **unbiased** for the source energy. -/
theorem consumer_unbiased :
    (∑ ω : Fin 1 → Fin 1, (Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.energySamplingLaw testUnit testUnit_pos).probOf ω
        * Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.sqPilotEnergy testUnit (Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.energySamplingLaw testUnit testUnit_pos) 1 ω)
      = sketchSquared testUnit :=
  Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.sqPilotEnergy_unbiased testUnit testUnit_pos 1 (by norm_num)

/-- **Consumer**: under the concrete pilot good event, the certified
over-estimate is a strict over-estimate of the source energy. -/
theorem consumer_over_estimate :
    sketchSquared testUnit
      < Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.sqPilotUpperEstimate (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.sqPilotEnergy testUnit (Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.energySamplingLaw testUnit testUnit_pos)
        4 (fun _ => 0)) (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.sqPilotScale 1 (1 / 2) 4) := by
  refine Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.sqPilotOverEstimate testUnit testUnit_pos 4 (1 / 2) (fun _ => 0) ?_ ?_
  · have henergy : Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.sqPilotEnergy testUnit (Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.energySamplingLaw testUnit testUnit_pos) 4
        (fun _ => 0) = 1 := by
      rw [Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.sqPilotEnergy_eq]
      unfold FinDist.avg
      norm_num [Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.energySamplingLaw, sketchRowSquared, sketchSquared, testUnit,
        Complex.normSq_apply]
    have hE : sketchSquared testUnit = 1 := by
      norm_num [testUnit, sketchSquared, sketchRowSquared, Complex.normSq_apply]
    rw [henergy, hE]
    have habs : |(1 : ℝ) - 1| = 0 := by norm_num
    rw [habs]
    have hlog : 0 < Real.log (2 / (1 / 2)) := Real.log_pos (by norm_num)
    have hpos : 0 < 1 ^ 2 * Real.log (2 / (1 / 2)) / (2 * (4 : ℝ)) := by positivity
    simpa only [Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.sqPilotScale, mul_one, Nat.cast_ofNat] using Real.sqrt_pos.2 hpos
  · unfold Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.sqPilotScale
    have h1 : 1 ^ 2 * Real.log (2 / (1 / 2)) / (2 * (4 : ℝ)) < 1 ^ 2 := by
      have h4 : (2 : ℝ) / (1 / 2) = 4 := by norm_num
      rw [h4]
      have hlog : Real.log 4 ≤ 3 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
        linarith
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2 * 4)]
      nlinarith [hlog]
    exact (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).2 h1

/-- **Consumer**: the main-phase sample count is determined by the pilot and,
under the certified over-estimate, achieves the target error. -/
theorem consumer_budget :
    ∀ (δ : ℝ) (r : ℕ),
      0 < δ → δ < 1 → 0 < r →
        Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.sqPilotSampleCount 1 0 1 (1 / 2) 1 δ 1 ≤ (r : ℝ) →
          1 * Qatlib.Concepts.SketchSpectral.EvenSVT.ConstructionStageB.StageBSQNUMERICS.rankLogFactor 1 * Qatlib.Concepts.SketchSpectral.EvenSVT.ConstructionStageB.StageBSQNUMERICS.rowTailScale 1 δ r 1 ≤ (1 / 2) / 2 := by
  intro δ r hδ hδ1 hr hcount
  have hover : Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.sqPilotUpperEstimate 1 0 ≥ 1 := by
    simp [Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.sqPilotUpperEstimate]
  exact Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.sqPilotBudget (L := 1) (ε := 1 / 2) (φ := 1) (δ := δ) (E := 1) (ehat := 1)
    (cdev := 0) (rank := 1) (r := r) (by norm_num) (by norm_num) (by norm_num) hδ hδ1
    (by norm_num) hr (by norm_num) (by norm_num) hcount hover

/-! ## Fast alias preprocessing and amortized cost -/

/-- Concrete explicit weights `![2, 3]` (total `5`). -/
def testAliasWeights : Fin 2 → ℕ := fun i => 2 + i.val

/-- The total of the concrete explicit weights. -/
theorem testAliasWeights_total : Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasTotal testAliasWeights = 5 := by
  unfold Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasTotal testAliasWeights
  rw [Fin.sum_univ_two]
  norm_num

/-- Concrete explicit weights with a zero first entry (the zero-weight
degenerate branch), total `5`. -/
def testAliasWeightsZero : Fin 2 → ℕ := fun i => if i.val = 0 then 0 else 5

/-- The total of the concrete explicit weights (zero first entry). -/
theorem testAliasWeightsZero_total : Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasTotal testAliasWeightsZero = 5 := by
  unfold Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasTotal testAliasWeightsZero
  rw [Fin.sum_univ_two]
  norm_num

/-- **Consumer**: under concrete explicit weights, the probabilities of the
alias distribution are `w i / W`. -/
theorem consumer_alias_law :
    (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasLaw testAliasWeights 5 (by norm_num) testAliasWeights_total).prob 0 = (2 : ℝ) / 5 ∧
      (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasLaw testAliasWeights 5 (by norm_num) testAliasWeights_total).prob 1 = (3 : ℝ) / 5 ∧
      (∑ i, (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasLaw testAliasWeights 5 (by norm_num) testAliasWeights_total).prob i) = 1 := by
  refine ⟨Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasLaw_prob testAliasWeights 5 (by norm_num) testAliasWeights_total 0,
    Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasLaw_prob testAliasWeights 5 (by norm_num) testAliasWeights_total 1,
    Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasLaw_sum_one testAliasWeights 5 (by norm_num) testAliasWeights_total⟩

/-- **Consumer (zero-weight degenerate branch)**: an item of zero weight has
probability `0`. -/
theorem consumer_alias_degenerate :
    (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasLaw testAliasWeightsZero 5 (by norm_num) testAliasWeightsZero_total).prob 0 = 0 := by
  have h0 : testAliasWeightsZero 0 = 0 := by simp [testAliasWeightsZero]
  rw [Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasLaw_prob testAliasWeightsZero 5 (by norm_num) testAliasWeightsZero_total 0, h0]
  norm_num

/-- **Consumer**: preprocessing takes `O(n)` steps and `O(n)` space, and the
total cost is `O(n+q)`. -/
theorem consumer_cost :
    Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasPreprocessCost 10 = 21 ∧ Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasPreprocessCost 10 ≤ 3 * 10 ∧
      Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasSpaceCost 10 = 10 ∧ Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasDrawCost = 1 ∧
      Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasTotalCost 10 100 = 21 + 100 := by
  refine ⟨Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.alias_preprocess_cost 10, Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.alias_preprocess_cost_le 10 (by norm_num),
    Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.alias_space_cost 10, Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.alias_draw_cost, Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.alias_total_cost 10 100⟩

/-- **Consumer (amortization condition)**: preprocessing **does not dominate**
the subsequent SQ run iff `q ≥ 2n+1`. -/
theorem consumer_amortization :
    (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasPreprocessCost 10 ≤ 100 * Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasDrawCost) ↔ (2 * 10 + 1 ≤ 100) ∧
      Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasPreprocessCost 10 ≤ Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasTotalCost 10 100 := by
  have h1 := Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.alias_preprocess_not_dominant 10 100
  have h2 := Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.alias_preprocess_le_total 10 100
  constructor
  · intro h
    exact ⟨h1.mp h, h2⟩
  · intro h
    exact h1.mpr h.1

/-! ## The fixed-precision/fair-bit/integer bit-time bridge -/

/-- **Consumer (model separation)**: the bit-machine time of the same SQ run is
strictly larger than its RAM-model operation count — the Real-query/RAM model
must not be treated as a native bit machine. -/
theorem consumer_bit_time :
    (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.sqClosureLedger 6 4 3 2).ramOps < (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.sqClosureLedger 6 4 3 2).bitTime 8 := by
  refine Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.sqClosure_bitTime_ge_ram 6 4 3 2 8 (by norm_num) ?_
  norm_num [Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.sqClosureLedger, Qatlib.Concepts.SketchSpectral.EvenSVT.ConstructionStageB.StageBSQNUMERICS.sketchArithmeticLedger]

/-- **Consumer**: the fair-bit consumption of the same SQ run agrees with the
number of sampling decisions. -/
theorem consumer_fair_bits :
    Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.sqClosureFairBits 7 = 7 ∧ Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.sqClosureFixedPrecision 12 = 12 := by
  exact ⟨Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.sqClosure_fairBits_eq 7, rfl⟩

/-- **Consumer (rational pilot moments)**: the rational pilot moments, cast to
the reals, agree with the real-valued sample averages. -/
theorem consumer_rational_pilot :
    ((pilotMoments 2 (fun _ => (1 : ℚ)) (fun t => t)).1 : ℝ) = 1 ∧
      ((pilotMoments 2 (fun _ => (1 : ℚ)) (fun t => t)).2.1 : ℝ) = 1 := by
  have h := Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.sqPilotMoments_cast 2 (fun _ => (1 : ℚ)) (fun t => t)
  rw [pilotMoments_eq] at h
  norm_num [FinDist.avg] at h
  simp only [pilotMoments_eq]
  norm_num [FinDist.avg]

/-- **Consumer (fixed-point precision)**: the fixed-point rounding error is at
most one scale unit. -/
theorem consumer_fixed_point :
    ∀ (x : ℝ) (p : ℕ), |Qatlib.Concepts.SketchSpectral.EvenSVT.ConstructionStageB.StageBSQNUMERICS.fixedRound p x - x| ≤ (Qatlib.Concepts.SketchSpectral.EvenSVT.ConstructionStageB.StageBSQNUMERICS.pow2 p)⁻¹ := by
  intro x p
  exact Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.sqClosure_fixedRound_error p

/-- **Consumer (fixed-point degenerate branch)**: the fixed-point rounding of
zero is still zero. -/
theorem consumer_fixed_zero (p : ℕ) : |Qatlib.Concepts.SketchSpectral.EvenSVT.ConstructionStageB.StageBSQNUMERICS.fixedRound p 0 - 0| = 0 := by
  simp [Qatlib.Concepts.SketchSpectral.EvenSVT.ConstructionStageB.StageBSQNUMERICS.fixedRound, Qatlib.Concepts.SketchSpectral.EvenSVT.ConstructionStageB.StageBSQNUMERICS.pow2]


/-! ## Endpoint consumers -/

/-- **Endpoint consumer**: for concrete weights and a concrete reuse count, the
four legs hold simultaneously — the alias distribution is legal, preprocessing
is `O(n)`, the total cost is `O(n+q)`, and the amortization condition holds. -/
theorem alias_law_and_preprocessing_cost :
    (∑ i, (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasLaw (![1, 1] : Fin 2 → ℕ) 2 (by norm_num) (by simp [Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasTotal])).prob i) = 1 ∧
      Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasPreprocessCost 2 = 2 * 2 + 1 ∧
      Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasSpaceCost 2 = 2 ∧
      Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasTotalCost 2 3 = Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasPreprocessCost 2 + 3 ∧
      ((Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasPreprocessCost 2 ≤ 3 * Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasDrawCost) ↔ (2 * 2 + 1 ≤ 3)) := by
  exact Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.clause19_endpoint
    (n := 2) (![1, 1] : Fin 2 → ℕ) 2 (by norm_num) (by simp [Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.aliasTotal]) 3

/-- **Endpoint consumer**: for concrete ledger parameters, the four legs hold
simultaneously — the integer bit ledger of the same SQ run, the bit-machine/RAM
model separation, the fair-bit consumption, and the fixed-point rounding error. -/
theorem closure_estimation_ledger :
    Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.sqClosureLedger 6 4 3 2 = Qatlib.Concepts.SketchSpectral.EvenSVT.ConstructionStageB.StageBSQNUMERICS.sketchArithmeticLedger 6 4 3 2 ∧
      (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.sqClosureLedger 6 4 3 2).ramOps < (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.sqClosureLedger 6 4 3 2).bitTime 8 ∧
      Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.sqClosureFairBits 5 = 5 ∧
      |Qatlib.Concepts.SketchSpectral.EvenSVT.ConstructionStageB.StageBSQNUMERICS.fixedRound 4 (1 / 3) - 1 / 3| ≤ (Qatlib.Concepts.SketchSpectral.EvenSVT.ConstructionStageB.StageBSQNUMERICS.pow2 4)⁻¹ := by
  exact Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.clause20_endpoint
    6 4 3 2 8 (by norm_num) (by
      have h1 : (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.sqClosureLedger 6 4 3 2).reads = 48 := rfl
      have h2 : (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQCLOSUREESTIMATION.sqClosureLedger 6 4 3 2).multiplies = 96 := rfl
      omega) 5 (1 / 3) 4

end SampleQueryClosureEstimation
end QuantumAlgorithm
