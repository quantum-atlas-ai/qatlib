/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.SketchSpectral.EvenSVT.NumericsDefs
public import Qatlib.Concepts.SketchSpectral.SketchAnalysis.SketchArithmeticDefs
public import Qatlib.Papers.LowRankMatrix19.SQFramework.GeneralSvtDefs
public import Qatlib.Papers.LowRankMatrix19.SQFramework.GeneralSvt
import Mathlib.Tactic.NormNum.RealSqrt

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.SketchSpectral.EvenSVT
open Qatlib.Concepts.SketchSpectral.SketchAnalysis
open Qatlib.Papers.LowRankMatrix19.SQFramework
open Qatlib.Concepts.BosonFock.PermAnalysis Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Concepts.ProbabilityCore.DistributionAA Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.SchattenDiamond.DiamondNorm Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution

/-!
# Strict regression for the general singular-value-transform layer

This file is a strict consumer of the **completed** part of the general-SVT
construction:

1. `consumer_rate`: for the concrete parameters (`φ=2`, `ε=1/2`, `δ=1/4`,
   `E=4`), the two-sketch unified sample count has the printed
   `Õ(φ²ε⁻²log(1/δ))` rate — the two stages share the same `φ²` factor.
2. `consumer_two_stage_budget`: for the concrete sample counts
   (`r=4096`, `c=8192`), the row-stage and column-stage Gram errors are each at
   most `εE/2`.
3. `consumer_access_runtime`: the access ledger of the same SQ run matches
   the `O((r+c)·sqφ(A))` runtime model.
4. `consumer_bit_time`: the integer bit-machine model is strictly larger
   than the Real-query/RAM operation count.

The upper half consumes the **completed** two-sketch endpoint.

The concrete consumers exercise the remaining
endpoints of the layer: QV spectra and quotients, threshold singular-value
transforms, the runtime and sample-budget algebra of the §6 application batch,
worst-case saving factors, `100×` relative-error bounds, the dimension-free
setting, even/odd scalar identities, the Lemma 6.27 reduction, and the three
pieces of `fsqrt`/`finv`.

The remaining proof obligations (Lemma 5.5/5.6/6.26, the general odd/even
asymmetric SVT endpoint, the Lemma 4.14 source cutoff, and others) are **not**
anchored by this regression.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace QuantumAlgorithm
namespace SampleQuerySingularValueTransform

open Matrix
open scoped Classical BigOperators Matrix.Norms.Frobenius

/-- **Consumer**: the printed form of the two-sketch unified sample rate. -/
theorem consumer_rate :
    Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqUnifiedSampleCount 2 (1 / 2) (1 / 4) 4
      ≤ 128 * 2 ^ 2 * Real.log (1 / (1 / 4)) * 4 ^ 2 / (1 / 2) ^ 2 ∧
      Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqUnifiedSampleCount 2 (1 / 2) (1 / 4) 4
        ≤ 64 * 4 ^ 2 * Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqUnifiedRate 2 (1 / 2) (1 / 4) :=
  Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.clause16_endpoint (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Consumer**: for the concrete sample counts, the two-stage Gram errors are
each at most `εE/2`. -/
theorem consumer_two_stage_budget :
    Real.sqrt (8 * Real.log (2 / ((1 / 4) / 2)) / (4096 : ℝ)) * 1 ≤ (1 / 2) / 2 ∧
      Real.sqrt (8 * 2 ^ 2 * Real.log (2 / ((1 / 4) / 2)) / (8192 : ℝ)) * 1
        ≤ (1 / 2) / 2 := by
  have hlog : Real.log 16 ≤ 15 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)
    linarith
  have hrow : Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqRowStageSamples (1 / 2) (1 / 4) 1 ≤ (4096 : ℝ) := by
    unfold Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqRowStageSamples
    rw [show (2 : ℝ) / ((1 : ℝ) / 4 / 2) = 16 by norm_num]
    have hm : (128 : ℝ) * Real.log 16 ≤ 128 * 15 :=
      mul_le_mul_of_nonneg_left hlog (by norm_num)
    have h2 : (32 : ℝ) * Real.log 16 * 1 ^ 2 / (1 / 2) ^ 2 ≤ 4096 := by
      rw [show (32 : ℝ) * Real.log 16 * 1 ^ 2 / (1 / 2) ^ 2 = 128 * Real.log 16 by ring]
      nlinarith
    exact h2
  have hcol : Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqColStageSamples 2 (1 / 2) (1 / 4) 1 ≤ (8192 : ℝ) := by
    unfold Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqColStageSamples
    rw [show (2 : ℝ) / ((1 : ℝ) / 4 / 2) = 16 by norm_num]
    have hm : (512 : ℝ) * Real.log 16 ≤ 512 * 15 :=
      mul_le_mul_of_nonneg_left hlog (by norm_num)
    have h2 : (32 : ℝ) * 2 ^ 2 * Real.log 16 * 1 ^ 2 / (1 / 2) ^ 2 ≤ 8192 := by
      rw [show (32 : ℝ) * 2 ^ 2 * Real.log 16 * 1 ^ 2 / (1 / 2) ^ 2
        = 512 * Real.log 16 by ring]
      nlinarith
    exact h2
  exact Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.clause16_two_stage_budget (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hrow hcol

/-- **Consumer**: the access ledger matches the `O((r+c)·sqφ(A))` runtime
model. -/
theorem consumer_access_runtime :
    (Qatlib.Concepts.SketchSpectral.EvenSVT.ConstructionStageB.StageBSQNUMERICS.sqTwoStageLedger 4 8).samplerReads ≤ Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqSketchRuntime 4 8 3 ∧
      (Qatlib.Concepts.SketchSpectral.EvenSVT.ConstructionStageB.StageBSQNUMERICS.sqTwoStageLedger 4 8).probReads ≤ Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqSketchRuntime 4 8 3 ∧
        Qatlib.Concepts.SketchSpectral.SketchAnalysis.ConstructionStageB.StageBSQSKETCHARITHMETIC.sqSketchRuntime 4 8 3 = (4 + 8) * 3 :=
  Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.clause16_access_runtime 4 8 3 (by norm_num)

/-- **Consumer**: the integer bit-machine model is strictly larger than the
Real-query/RAM operation count. -/
theorem consumer_bit_time :
    (Qatlib.Concepts.SketchSpectral.EvenSVT.ConstructionStageB.StageBSQNUMERICS.sketchArithmeticLedger 6 4 3 2).ramOps < (Qatlib.Concepts.SketchSpectral.EvenSVT.ConstructionStageB.StageBSQNUMERICS.sketchArithmeticLedger 6 4 3 2).bitTime 8 := by
  refine Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.clause16_bit_time_separation 6 4 3 2 8 (by norm_num) ?_
  norm_num [Qatlib.Concepts.SketchSpectral.EvenSVT.ConstructionStageB.StageBSQNUMERICS.sketchArithmeticLedger]

/-! ## Consumers for the remaining endpoints of the general singular-value-transform layer -/

/-- **Consumer**: the even quotient at a squared singular value equals `p(σ)`
(concrete `p(x)=x²`, `σ=3`). -/
theorem consumer_even_quotient :
    Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.qvQuotientEven (fun x : ℝ => x ^ 2) (3 ^ 2) = 9 := by
  rw [Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.qvQuotientEven]
  norm_num

/-- **Consumer**: the function side of the density-operator dequantization
(concrete `p(x)=x²`). -/
theorem consumer_density_quotient :
    Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.qvQuotientEven (fun y : ℝ => (y ^ 2) ^ 2) 4 = 16 := by
  rw [Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.qvQuotientEven]
  norm_num

/-- **Consumer**: the threshold ratio takes values in `[0,1]` (concrete
values). -/
theorem consumer_threshold_ratio :
    0 ≤ Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.thresholdRatio 1 (1 / 2) (4 : ℝ) ∧ Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.thresholdRatio 1 (1 / 2) (4 : ℝ) ≤ 1 :=
  Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.clause18_thresholdRatio_bounds 1 (1 / 2) 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Consumer**: `K ≥ κ` (concrete parameters). -/
theorem consumer_K_ge_kappa :
    Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.cor67Kappa 3 2 ≤ Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.cor67K 4 2 :=
  Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.clause18_K_ge_kappa 4 3 2 (by norm_num)

/-- **Consumer**: the sample count from the tensor norms (concrete
parameters). -/
theorem consumer_samples :
    Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.cor610Runtime 2 3 (1 / 2) (1 / 4) = (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.cor610TensorNorms 2 3) ^ 2 / (1 / 2) ^ 2
      * Real.log (1/4)⁻¹ :=
  Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.clause19_samples_from_tensor_norms 2 3 (1 / 2) (1 / 4)

/-- **Consumer**: the classical cost is the quantum counterpart squared times
a logarithmic factor (concrete parameters). -/
theorem consumer_quantum_square :
    Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.cor610Runtime 2 3 (1 / 2) (1 / 4)
      = (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.cor610QuantumRuntime 2 3 (1 / 2)) ^ 2 * Real.log (1/4)⁻¹ :=
  Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.clause19_classical_is_quantum_square 2 3 (1 / 2) (1 / 4)

/-- **Consumer**: an instance with `‖M‖_F² = 2` (concrete parameters). -/
theorem consumer_instance :
    Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.cor610Runtime (Real.sqrt 2) 3 (1 / 2) (1 / 4)
      = 4 * 3 ^ 4 / (1 / 2) ^ 2 * Real.log (1/4)⁻¹ :=
  Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.clause19_instance_norm_two 3 (1 / 2) (1 / 4)

/-- **Consumer**: `K = Tr(X†X)/λ_k ≥ κ = ‖X‖²/λ_k` (concrete parameters). -/
theorem spectral_filter_K_ge_kappa :
    Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.cor612Kappa 3 2 ≤ Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.cor612K 10 2 :=
  Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.clause20_K_ge_kappa 10 3 2 (by norm_num) (by norm_num)

/-- **Consumer**: the three-piece spectral filter takes values in `[0,1]`
(concrete parameters). -/
theorem consumer_filter :
    0 ≤ Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.cor612SpectralFilter 2 4 2 ∧ Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.cor612SpectralFilter 2 4 2 ≤ 1 :=
  Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.clause20_spectralFilter_bounds 2 4 2

/-- **Consumer**: the worst-case variant saves a factor of `κ³` (concrete
parameters). -/
theorem consumer_saves_kappa_cubed :
    Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.cor615WorstRuntime 1 2 3 (1 / 2) (1 / 2) (1 / 4) * 3 ^ 3
      = Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.cor615Runtime 1 2 3 (1 / 2) (1 / 2) (1 / 4) :=
  Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.clause21_worst_case_saves_kappa_cubed 1 2 3 (1 / 2) (1 / 2) (1 / 4)

/-- **Consumer**: the worst-case variant saves a factor of `κ` (concrete
parameters). -/
theorem consumer_saves_kappa :
    Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.cor615WorstSamples 1 2 3 (1 / 2) (1 / 2) (1 / 4) * 3
      = Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.cor615Samples 1 2 3 (1 / 2) (1 / 2) (1 / 4) 1 1 :=
  Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.clause21_worst_case_saves_kappa 1 2 3 (1 / 2) (1 / 2) (1 / 4)

/-- **Consumer**: the natural-error variant differs from the general form by a
factor of `‖H‖⁶` (concrete parameters). -/
theorem consumer_natural_error :
    Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.cor620Runtime 2 3 1 (1 / 2) (1 / 4)
      = Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.cor620NaturalRuntime 2 3 1 (1 / 2) (1 / 4) * 3 ^ 6 :=
  Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.clause24_natural_error_ratio 2 3 1 (1 / 2) (1 / 4) (by norm_num) (by norm_num)

/-- **Consumer**: the natural-error variant is dimension-free (concrete
parameters). -/
theorem consumer_dimension_free :
    Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.cor620NaturalRuntime 2 3 1 (1 / 2) (1 / 4)
      = 2 ^ 6 * 3 ^ 10 / (1 ^ 16 * (1 / 2) ^ 6) * (Real.log (1/4)⁻¹) ^ 3 :=
  Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.clause24_natural_error_dimension_free 2 3 1 (1 / 2) (1 / 4)

/-- **Consumer**: the precision-reduction coefficient is `θ/3` (concrete
parameters). -/
theorem consumer_precision :
    Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.lemma626Precision (1 / 2 : ℝ) = (1 / 2 : ℝ) / 3 :=
  Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.clause27_precision_reduction (1 / 2)

/-- **Consumer**: the column budget is the square of the row budget times
`ε²` (concrete parameters). -/
theorem sqrt_filter_samples_vs_row_budget :
    Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.cor631Samples 2 (1 / 2) 1 (1 / 4)
      = (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.cor631RowBudget 2 (1 / 2) 1 (1 / 4)) ^ 2 * (1 / 2) ^ 2 :=
  Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.clause28_samples_vs_row_budget 2 (1 / 2) 1 (1 / 4) (by norm_num) (by norm_num)


/-! ## Endpoint consumers -/

/-- **Endpoint consumer**: for concrete parameters, the four legs of the
even/odd headlines hold simultaneously (the separation between the classical
and quantum sides is a fixed-degree polynomial, so there is no exponential
speedup). -/
theorem endpoint_consumer :
    Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.qvEvenRuntime 8 1 1 (1 / 4) (1 / 4) 2
        ≤ 3 * (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.qvEvenScale 8 1 1 (1 / 4) (1 / 4) 2) ^ 35 ∧
      Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.qvQuantumTotal 8 1 (1 / 4) (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.qvPolylog 2 (1 / 4))
        ≤ 2 * (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.qvEvenScale 8 1 1 (1 / 4) (1 / 4) 2) ^ 3 ∧
      Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.qvOddRuntime 8 1 1 (1 / 4) (1 / 4) 2
        ≤ 3 * (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.qvOddScale 8 1 1 (1 / 4) (1 / 4) 2) ^ 44 ∧
      Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.qvQuantumTotalOdd 8 1 (1 / 4) (1 / 4) 2
        ≤ (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.qvOddScale 8 1 1 (1 / 4) (1 / 4) 2) ^ 4 := by
  exact Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.clause17_endpoint
    (d := 8) (normA := 1) (normPv := 1) (eps := 1 / 4) (delta := 1 / 4) (logMN := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Endpoint consumer**: for concrete parameters, the two runtime identities
of Cor 6.10 hold simultaneously. -/
theorem tensor_norm_runtime :
    Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.cor610Runtime 4 2 (1 / 2) (1 / 4)
        = (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.cor610TensorNorms 4 2) ^ 2 / (1 / 2) ^ 2 * Real.log (1 / 4)⁻¹ ∧
      Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.cor610Runtime 4 2 (1 / 2) (1 / 4)
        = (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.cor610QuantumRuntime 4 2 (1 / 2)) ^ 2 * Real.log (1 / 4)⁻¹ := by
  exact Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.clause19_endpoint 4 2 (1 / 2) (1 / 4)

/-- **Endpoint consumer**: for concrete parameters, `K ≥ κ` and the value
bounds of the three-piece spectral filter hold simultaneously. -/
theorem spectral_filter_bounds :
    Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.cor612Kappa 1 2 ≤ Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.cor612K 8 2 ∧
      0 ≤ Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.cor612SpectralFilter 1 (1 / 2) (1 / 4) ∧
      Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.cor612SpectralFilter 1 (1 / 2) (1 / 4) ≤ 1 := by
  exact Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.clause20_endpoint
    8 1 2 (by norm_num) (by norm_num) 1 (1 / 2) (1 / 4)

/-- **Endpoint consumer**: for concrete parameters, the squared Frobenius norm
bound for the normalized matrix holds. -/
theorem norm_bound_for_sketch_matrix : Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.cor617MNorm 4 2 ≤ 4 ^ 2 / 4 := by
  exact Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.clause22_endpoint
    4 2 4 (by norm_num) (by norm_num)

/-- **Endpoint consumer**: for concrete parameters, the ratio of the
natural-error variant to the general form and the dimension-free form hold
simultaneously. -/
theorem condition_scaled_runtime :
    Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.cor620Runtime 4 1 1 (1 / 2) (1 / 4)
        = Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.cor620NaturalRuntime 4 1 1 (1 / 2) (1 / 4) * 1 ^ 6 ∧
      Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.cor620NaturalRuntime 4 1 1 (1 / 2) (1 / 4)
        = 4 ^ 6 * 1 ^ 10 / (1 ^ 16 * (1 / 2) ^ 6) * (Real.log (1 / 4)⁻¹) ^ 3 := by
  exact Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.clause24_endpoint
    4 1 1 (1 / 2) (1 / 4) (by norm_num) (by norm_num)

/-- **Endpoint consumer**: the scalar identity of the even/odd decomposition
holds at the concrete parameter. -/
theorem cos_sinc_decomposition :
    Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.fCos ((1 : ℝ) ^ 2) + 1 * Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.fSinc ((1 : ℝ) ^ 2) = Real.cos 1 + Real.sin 1 := by
  exact Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.clause25_endpoint 1

/-- **Endpoint consumer**: the number of rounds and the step size of the MMW
main loop hold at the concrete parameters. -/
theorem logarithmic_rounds_and_step_size :
    Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.cor625Rounds 16 (1 / 2) = 16 * Real.log 16 / (1 / 2) ^ 2 ∧
      Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.cor625Step (1 / 2) = (1 / 2) / 4 := by
  exact Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.clause26_endpoint 16 (1 / 2)

/-- **Endpoint consumer**: the six branches of `fsqrt`/`finv` and the
column-budget relation hold at the concrete parameters. -/
theorem sqrt_filter_piecewise_formula :

    (((1 : ℝ) / 2) < (1 : ℝ) ^ 2 / 2 → Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.fSqrt (1 : ℝ) ((1 : ℝ) / 2) = 0) ∧
        ((1 : ℝ) ^ 2 / 2 ≤ ((1 : ℝ) / 2) → ((1 : ℝ) / 2) < (1 : ℝ) ^ 2 → Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.fSqrt (1 : ℝ) ((1 : ℝ) / 2) = 2 * ((1 : ℝ) / 2) / (1 : ℝ) - (1 : ℝ)) ∧
        ((1 : ℝ) ^ 2 ≤ ((1 : ℝ) / 2) → Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.fSqrt (1 : ℝ) ((1 : ℝ) / 2) = Real.sqrt ((1 : ℝ) / 2)) ∧
      (((1 : ℝ) / 2) < (1 : ℝ) ^ 2 / 2 → Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.fInv (1 : ℝ) ((1 : ℝ) / 2) = 0) ∧
        ((1 : ℝ) ^ 2 / 2 ≤ ((1 : ℝ) / 2) → ((1 : ℝ) / 2) < (1 : ℝ) ^ 2 →
          Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.fInv (1 : ℝ) ((1 : ℝ) / 2) = 2 * ((1 : ℝ) / 2) / (1 : ℝ) ^ 4 - 1 / (1 : ℝ) ^ 2) ∧
        ((1 : ℝ) ^ 2 ≤ ((1 : ℝ) / 2) → Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.fInv (1 : ℝ) ((1 : ℝ) / 2) = 1 / ((1 : ℝ) / 2)) ∧
      Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.cor631Samples (4 : ℝ) ((1 : ℝ) / 2) (1 : ℝ) ((1 : ℝ) / 4)
        = (Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.cor631RowBudget (4 : ℝ) ((1 : ℝ) / 2) (1 : ℝ) ((1 : ℝ) / 4)) ^ 2 * ((1 : ℝ) / 2) ^ 2  := by
  exact Qatlib.Papers.LowRankMatrix19.SQFramework.ConstructionStageB.StageBSQGENERALSVT.clause28_endpoint
    1 (1 / 2) (by norm_num) 4 (1 / 2) (1 / 4) (by norm_num) (by norm_num)

end SampleQuerySingularValueTransform
end QuantumAlgorithm
