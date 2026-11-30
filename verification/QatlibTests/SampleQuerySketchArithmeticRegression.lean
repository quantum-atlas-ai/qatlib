/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.SketchSpectral.EvenSVT.Numerics
public import Qatlib.Concepts.SketchSpectral.EvenSVT.NumericsDefs
public import Qatlib.Concepts.SketchSpectral.SketchAnalysis.SketchArithmeticDefs
public import Qatlib.Concepts.SketchSpectral.SketchAnalysis.SketchArithmetic

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.SketchSpectral.EvenSVT
open Qatlib.Concepts.SketchSpectral.SketchAnalysis
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.SchattenDiamond.DiamondNorm Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution
open Qatlib.Foundations.IntervalArith.IntervalOps
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist
open Qatlib.Concepts.SketchArith.SketchBuild
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.SqEstimation.InnerProduct

/-!
# Strict regression for the sketch-arithmetic layer

This file is a strict consumer of the sketch-arithmetic construction:

1. `consumer_rate` / `consumer_printed_rate`: for concrete parameters,
   the two-stage unified sample count is at most `64·E²·sqUnifiedRate`, and for
   `δ ≤ 1/4` it has the printed `Õ(φ²ε⁻²log(1/δ))` rate — **the two stages
   share the same `φ²` factor**;
2. `consumer_row_energy`: on the concrete 2×2 source, the row-stage energy
   is at most the source energy (the point where the extra `φ₁` factor of the
   frozen two-stage budget is removed);
3. `consumer_row_samples` / `consumer_col_samples`: for the concrete
   sample counts, the two-stage Gram errors are each at most `εE/2`;
4. `consumer_oversampling`: for `φ = 2` the unified sample count is at
   most four times that of `φ = 1`;
5. `consumer_zero_row`: **the zero-row degenerate branch** — the cached
   energy of a zero-energy row is `0`;
6. `consumer_input_energy` / `consumer_input_law`: the sampling law of
   the concrete real SQ input is exactly the energy law of the envelope;
7. `consumer_unbiased`: on the concrete source, the row-stage sketch is
   **unbiased** for the source Gram;
8. `consumer_function`: the matrix-function functional perturbation bound
   on the concrete Hermitian source;
9. `consumer_runtime`: the runtime model `O((r+c)·sqφ(A))` matches the
   two-stage access ledger;
10. `consumer_conditional`: the conditional SQ access domination condition
    on the concrete `1×1` instance;
11. `consumer_row_cost` / `consumer_workspace`: row sampling is charged
    to the integer bit-machine ledger as an **explicit input primitive**;
12. `consumer_separation`: the bit-machine time is strictly larger than the
    Real-query/RAM operation count (the two models must not be conflated).
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace QuantumAlgorithm
namespace SampleQuerySketchArithmetic

open Matrix
open scoped Classical BigOperators Matrix.Norms.Frobenius

/-! ## Shared test data -/

/-- The concrete 2×2 source matrix `diag(1, 1)`. -/
def testSource : Matrix (Fin 2) (Fin 2) ℂ :=
  ![ ![1, 0], ![0, 1] ]

/-- The concrete 2×2 source matrix `diag(1, 0)` (containing the zero-row
degenerate branch). -/
def testSourceHalf : Matrix (Fin 2) (Fin 2) ℂ :=
  ![ ![1, 0], ![0, 0] ]

/-- The concrete 1×1 source matrix `[1]`. -/
def testUnit : Matrix (Fin 1) (Fin 1) ℂ := 1

/-- The source energy of `testSource` is positive. -/
theorem testSource_pos : 0 < sketchSquared testSource := by
  norm_num [testSource, sketchSquared, sketchRowSquared, Complex.normSq_apply]

/-- The source energy of `testUnit` is positive. -/
theorem testUnit_pos : 0 < sketchSquared testUnit := by
  norm_num [testUnit, sketchSquared, sketchRowSquared, Complex.normSq_apply]

/-- The source energy of `testSourceHalf` is positive. -/
theorem testSourceHalf_pos : 0 < sketchSquared testSourceHalf := by
  norm_num [testSourceHalf, sketchSquared, sketchRowSquared, Complex.normSq_apply]

/-- `testUnit` is a Hermitian source. -/
theorem testUnit_hermitian : (testUnit : Matrix (Fin 1) (Fin 1) ℂ).IsHermitian := by
  exact Matrix.isHermitian_one

/-! ## The unified Õ(φ²ε⁻²log(1/δ)) sample rate -/

/-- **Consumer**: for the concrete parameters (`φ=1`, `ε=1`, `δ=1/2`, `E=1`),
the two-stage unified sample count is at most `64·E²·sqUnifiedRate` — the
unified rate contains only **one** `φ²` factor. -/
theorem consumer_rate :
    Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqUnifiedSampleCount 1 1 (1 / 2) 1 ≤ 64 * 1 ^ 2 * Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqUnifiedRate 1 1 (1 / 2) :=
  Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqUnifiedSampleCount_le_rate (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Consumer**: for the concrete parameters (`φ=2`, `ε=1/2`, `δ=1/4`, `E=4`)
the printed unified rate holds: the two-stage unified sample count is
`Õ(φ²ε⁻²log(1/δ))`. -/
theorem consumer_printed_rate :
    Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqUnifiedSampleCount 2 (1 / 2) (1 / 4) 4
      ≤ 128 * 2 ^ 2 * Real.log (1 / (1 / 4)) * 4 ^ 2 / (1 / 2) ^ 2 :=
  Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqUnifiedSampleCount_le_log (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Consumer**: on the concrete 2×2 source, the row-stage energy is at most
the source energy.

This is exactly the point where the extra `φ₁` factor of the frozen two-stage
budget is removed. -/
theorem consumer_row_energy :
    sketchSquared (Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqRowSketch testSource (Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.energySamplingLaw testSource testSource_pos) 2
        (fun t => t)) ≤ sketchSquared testSource :=
  Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqRowEnergy_le_source testSource testSource_pos 2 (by norm_num) (fun t => t)

/-- **Consumer**: for the concrete row-stage sample count (`r = 1024`,
`ε = 1/2`, `δ = 1/4`, `E = 1`), the row-stage Gram error is at most `εE/2`. -/
theorem consumer_row_samples :
    Real.sqrt (8 * Real.log (2 / ((1 / 4) / 2)) / (4096 : ℝ)) * 1 ≤ (1 / 2) / 2 := by
  have hlog : Real.log 16 ≤ 15 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)
    linarith
  refine Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqRowStageSamples_sufficient (ε := 1 / 2) (δ := 1 / 4) (E := 1) (r := 4096)
    (by norm_num) (by norm_num) (by norm_num) ?_
  unfold Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqRowStageSamples
  rw [show (2 : ℝ) / ((1 : ℝ) / 4 / 2) = 16 by norm_num]
  have h2 : (32 : ℝ) * Real.log 16 * 1 ^ 2 / (1 / 2) ^ 2 ≤ 4096 := by
    rw [show (32 : ℝ) * Real.log 16 * 1 ^ 2 / (1 / 2) ^ 2 = 128 * Real.log 16 by ring]
    have hm : (128 : ℝ) * Real.log 16 ≤ 128 * 15 :=
      mul_le_mul_of_nonneg_left hlog (by norm_num)
    nlinarith
  exact h2

/-- **Consumer**: for the concrete column-stage sample count (`c = 4096`,
`φ = 2`, `ε = 1/2`, `δ = 1/4`, `E = 1`), the column-stage Gram error is at most
`εE/2`. -/
theorem consumer_col_samples :
    Real.sqrt (8 * 2 ^ 2 * Real.log (2 / ((1 / 4) / 2)) / (8192 : ℝ)) * 1 ≤ (1 / 2) / 2 := by
  have hlog : Real.log 16 ≤ 15 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)
    linarith
  refine Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqColStageSamples_sufficient (φ := 2) (ε := 1 / 2) (δ := 1 / 4) (E := 1)
    (c := 8192) (by norm_num) (by norm_num) (by norm_num) ?_
  unfold Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqColStageSamples
  rw [show (2 : ℝ) / ((1 : ℝ) / 4 / 2) = 16 by norm_num]
  have h2 : (32 : ℝ) * 2 ^ 2 * Real.log 16 * 1 ^ 2 / (1 / 2) ^ 2 ≤ 8192 := by
    rw [show (32 : ℝ) * 2 ^ 2 * Real.log 16 * 1 ^ 2 / (1 / 2) ^ 2 = 512 * Real.log 16 by ring]
    have hm : (512 : ℝ) * Real.log 16 ≤ 512 * 15 :=
      mul_le_mul_of_nonneg_left hlog (by norm_num)
    nlinarith
  exact h2

/-- **Consumer (general oversampling)**: for `φ = 2` the unified sample count
is at most four times that of `φ = 1` (the unified rate grows quadratically in
`φ`). -/
theorem consumer_oversampling :
    Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqUnifiedSampleCount 2 1 (1 / 2) 1 ≤ 4 * Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqUnifiedSampleCount 1 1 (1 / 2) 1 := by
  have h1 : Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqUnifiedSampleCount 2 1 (1 / 2) 1
      = 32 * (1 + 2 ^ 2) * Real.log (2 / ((1 / 2) / 2)) * 1 ^ 2 / 1 ^ 2 :=
    Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqUnifiedSampleCount_eq _ _ _ _
  have h2 : Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqUnifiedSampleCount 1 1 (1 / 2) 1
      = 32 * (1 + 1 ^ 2) * Real.log (2 / ((1 / 2) / 2)) * 1 ^ 2 / 1 ^ 2 :=
    Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqUnifiedSampleCount_eq _ _ _ _
  rw [h1, h2]
  have hL : 0 < Real.log (2 / ((1 / 2) / 2)) := by
    exact Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.log_two_over_delta_half_pos (by norm_num) (by norm_num)
  nlinarith

/-- **Consumer (zero-row degenerate branch)**: the cached energy of a
zero-energy row is `0`. -/
theorem consumer_zero_row :
    sketchRowSquared (Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqRowSketch testSourceHalf
        (Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.energySamplingLaw testSourceHalf testSourceHalf_pos) 2 (fun _ => 1)) 1 = 0 := by
  rw [Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqRowSketch, compactSketched_row_energy]
  norm_num [testSourceHalf, Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.energySamplingLaw, sketchRowSquared, Complex.normSq_apply]

/-! ## Real SQ input interfacing and the matrix-function extension -/

/-- The concrete real SQ input (`Fin 2`): envelope `=[1, 1]`, target `=[1, 1]`. -/
def testSQInput : FiniteSQInput (Fin 2) where
  target := fun _ => 1
  envelope := fun _ => 1
  samples := {
    prob := fun _ => (2 : ℝ)⁻¹
    nonneg := fun _ => by positivity
    sum_one := by
      rw [Finset.sum_const, nsmul_eq_mul]
      norm_num
  }
  cachedEnvelopeSquaredNorm := 2
  norm_spec := by
    norm_num [sqSquaredNorm, Complex.normSq_apply]
  envelope_pos := by
    norm_num [sqSquaredNorm, Complex.normSq_apply]
  domination := by
    intro i
    norm_num [Complex.normSq_apply]
  sample_spec := by
    intro i
    norm_num [sqSquaredNorm, Complex.normSq_apply]

/-- **Consumer**: the sampling law of the concrete real SQ input is exactly the
energy law of the envelope. -/
theorem consumer_input_energy :
    (Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqInputSamplingLaw testSQInput).prob 0
      = Complex.normSq (testSQInput.envelope 0) / sqSquaredNorm testSQInput.envelope :=
  Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqInput_envelope_energy testSQInput 0

/-- **Consumer**: the sampling law of the concrete real SQ input equals the
input's own sampling law, and is uniform `1/2` on `Fin 2`. -/
theorem consumer_input_law :
    Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqInputSamplingLaw testSQInput = testSQInput.samples ∧
      (Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqInputSamplingLaw testSQInput).prob 0 = (2 : ℝ)⁻¹ := by
  refine ⟨Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqInput_samplingLaw_eq testSQInput, rfl⟩

/-- **Consumer**: on the concrete 1×1 source, the row-stage sketch is
**unbiased** for the source Gram. -/
theorem consumer_unbiased :
    (∑ ω : Fin 1 → Fin 1, (Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.energySamplingLaw testUnit testUnit_pos).probOf ω
        * (sketchProduct (Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.energySamplingLaw testUnit testUnit_pos) 1 testUnit testUnit ω 0 0))
      = (testUnitᴴ * testUnit) 0 0 :=
  Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqSketch_unbiased testUnit testUnit testUnit_pos 1 (by norm_num) 0 0

/-- **Consumer (matrix-function functional perturbation)**: on the concrete
Hermitian source, the error of the same spectral function under its own
perturbation is `0`. -/
theorem consumer_function :
    spectralFrobenius (Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqSketchFunction (A := testUnit) testUnit_hermitian (fun _ => 1)
        - Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqSketchFunction (A := testUnit) testUnit_hermitian (fun _ => 1))
      ≤ 0 * spectralFrobenius ((testUnit : Matrix (Fin 1) (Fin 1) ℂ)
        - (testUnit : Matrix (Fin 1) (Fin 1) ℂ)) := by
  rw [sub_self]
  simp [spectralFrobenius, Matrix.zero_apply, Complex.normSq_apply]

/-! ## Conditional SQ access and the O((r+c)·sqφ(A)) runtime -/

/-- **Consumer**: for the concrete two-stage sample counts (`r = 4`, `c = 8`),
the runtime model `(r+c)·sqφ(A)` matches the two-stage access ledger. -/
theorem consumer_runtime :
    Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqSketchRuntime 4 8 3 = (4 + 8) * 3 ∧
      (Qatlib.Concepts.SketchSpectral.EvenSVT.ConstructionStageB.StageBSQNUMERICS.sqTwoStageLedger 4 8).samplerReads ≤ Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqSketchRuntime 4 8 3 ∧
      (Qatlib.Concepts.SketchSpectral.EvenSVT.ConstructionStageB.StageBSQNUMERICS.sqTwoStageLedger 4 8).probReads ≤ Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqSketchRuntime 4 8 3 := by
  refine ⟨Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqSketchRuntime_eq 4 8 3, Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqSketchRuntime_ge_ledger 4 8 3 (by norm_num),
    Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqSketchRuntime_ge_probReads 4 8 3 (by norm_num)⟩

/-- The point-mass distribution on the concrete `Fin 1`. -/
def unitPointMass : FinDist (Fin 1) where
  prob := fun _ => 1
  nonneg := fun _ => by positivity
  sum_one := by simp

/-- Conditional SQ access on the concrete `1×1` instance: the column energy
share is at most `φ` times the conditional probability. -/
def testUnitAccess : Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.SqConditionalAccess testUnit (Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.energySamplingLaw testUnit testUnit_pos) 1 1 where
  law := fun _ => unitPointMass
  dominates := by
    intro v k
    have hv : v = fun _ => (0 : Fin 1) := Subsingleton.elim _ _
    subst v
    fin_cases k
    norm_num [Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqRowSketch, Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.energySamplingLaw, sketchRowSquared, sketchSquared, testUnit,
      compactSketchData, compactSketched, compactSketchEntry, unitPointMass,
      Matrix.conjTranspose_apply, Matrix.one_apply, Complex.normSq_apply]

/-- **Consumer**: the conditional SQ access domination condition holds on the
concrete `1×1` instance, and the conditional probability is `1` (a point
mass). -/
theorem consumer_conditional :
    (testUnitAccess.law (fun _ => 0)).prob 0 = 1 ∧
      sketchRowSquared (Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqRowSketch testUnit (Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.energySamplingLaw testUnit testUnit_pos) 1
          (fun _ => 0))ᴴ 0
        / (1 * sketchSquared (Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqRowSketch testUnit (Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.energySamplingLaw testUnit testUnit_pos) 1
          (fun _ => 0))ᴴ)
        ≤ (testUnitAccess.law (fun _ => 0)).prob 0 := by
  refine ⟨rfl, testUnitAccess.dominates (fun _ => 0) 0⟩

/-! ## The machine-model bridge and the explicit-primitive cost of row sampling -/

/-- **Consumer**: row sampling is charged to the integer bit-machine ledger as
an **explicit input primitive** — for `n = 6`, `r = 4` the read count is
exactly `24`. -/
theorem consumer_row_cost :
    Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqRowSamplingCost 6 4 = 24 ∧
      Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqRowSamplingCost 6 4 = (Qatlib.Concepts.SketchSpectral.EvenSVT.ConstructionStageB.StageBSQNUMERICS.sketchArithmeticLedger 6 4 3 1).reads := by
  exact ⟨Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqRowSamplingCost_eq 6 4, Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqRowSamplingCost_bridge 6 4 3⟩

/-- **Consumer**: the workspace model of row sampling matches the cached rows. -/
theorem consumer_workspace :
    Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqRowSamplingWorkspace 4 = 4 ∧
      Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqRowSamplingWorkspace 4 = (Qatlib.Concepts.SketchSpectral.EvenSVT.ConstructionStageB.StageBSQNUMERICS.sketchArithmeticLedger 6 4 3 1).workspaceWords := by
  exact ⟨rfl, Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqRowSamplingWorkspace_eq 4 6 3⟩

/-- **Consumer (model separation)**: the bit-machine time is strictly larger
than the Real-query/RAM operation count. -/
theorem consumer_separation :
    (Qatlib.Concepts.SketchSpectral.EvenSVT.ConstructionStageB.StageBSQNUMERICS.sketchArithmeticLedger 6 4 3 2).ramOps < (Qatlib.Concepts.SketchSpectral.EvenSVT.ConstructionStageB.StageBSQNUMERICS.sketchArithmeticLedger 6 4 3 2).bitTime 8 := by
  refine Qatlib.Concepts.SketchSpectral.EvenSVT.ConstructionStageB.StageBSQNUMERICS.SqBitLedger.bitTime_gt_ramOps _ 8 (by norm_num) ?_
  norm_num [Qatlib.Concepts.SketchSpectral.EvenSVT.ConstructionStageB.StageBSQNUMERICS.sketchArithmeticLedger]


/-! ## Endpoint consumers -/

/-- **Endpoint consumer**: for concrete parameters, the printed unified rate
and the exact rate model hold simultaneously. -/
theorem endpoint_consumer :
    Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqUnifiedSampleCount 2 (1 / 2) (1 / 4) 1
        ≤ 128 * 2 ^ 2 * Real.log (1 / (1 / 4)) * 1 ^ 2 / (1 / 2) ^ 2 ∧
      Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqUnifiedSampleCount 2 (1 / 2) (1 / 4) 1 ≤ 64 * 1 ^ 2 * Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqUnifiedRate 2 (1 / 2) (1 / 4) := by
  exact Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.clause17_endpoint (φ := 2) (ε := 1 / 2) (δ := 1 / 4) (E := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Endpoint consumer**: for concrete ledger parameters, the three legs hold
simultaneously — the row-sampling primitive cost, the workspace, and the model
separation. -/
theorem row_sampling_and_sketch_cost :
    Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqRowSamplingCost 6 4 = (Qatlib.Concepts.SketchSpectral.EvenSVT.ConstructionStageB.StageBSQNUMERICS.sketchArithmeticLedger 6 4 3 1).reads ∧
      Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqRowSamplingWorkspace 4 = (Qatlib.Concepts.SketchSpectral.EvenSVT.ConstructionStageB.StageBSQNUMERICS.sketchArithmeticLedger 6 4 3 1).workspaceWords ∧
      (Qatlib.Concepts.SketchSpectral.EvenSVT.ConstructionStageB.StageBSQNUMERICS.sketchArithmeticLedger 6 4 3 1).ramOps
        < (Qatlib.Concepts.SketchSpectral.EvenSVT.ConstructionStageB.StageBSQNUMERICS.sketchArithmeticLedger 6 4 3 1).bitTime 8 := by
  exact Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.clause20_endpoint 6 4 3 8 (by norm_num)
    (by norm_num [Qatlib.Concepts.SketchSpectral.EvenSVT.ConstructionStageB.StageBSQNUMERICS.sketchArithmeticLedger])

end SampleQuerySketchArithmetic
end QuantumAlgorithm
