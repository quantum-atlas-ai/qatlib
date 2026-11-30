/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.QsvtLinearSolve.Angles.CountedHhlDefs
public import Qatlib.Concepts.QsvtLinearSolve.Angles.CountedHhlBounds
public import Qatlib.Papers.LinearSystems09.InputModel.QlsHhl
public import Qatlib.Concepts.LinearLearning.ConcisePipeline.DataFitSourceContinuation
public import Qatlib.Papers.LinearSystems09.InputModel.QlsHhlRefined
public import Qatlib.Papers.QDataFit12.SparseHHL.DataFitting

@[expose] public section

open scoped Matrix
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.QsvtLinearSolve.AnglesCore
open Qatlib.Papers.LinearSystems09.InputModel.QlsHhl
open Qatlib.Concepts.NativeNumerics.NlfftPipeline Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.FairRandomBits.FiniteCoinExecution Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT Qatlib.Concepts.LaurentPolys.CircleComplement Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MbqcFlow.FlowDecision Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.NativeNumerics.LayeredMean
open Qatlib.Concepts.SpectralReadout.PhaseReadout Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.HhlAlgorithms.Postselection.HHLUnknown.Probe
open Qatlib.Concepts.HhlAlgorithms.SinEnvFilter
open Qatlib.Concepts.HhlAlgorithms.SinEnvProgram
open Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open Qatlib.Concepts.QsvtCore.QsVtStability Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Papers.LinearSystems09.InputModel
open Qatlib.Papers.LinearSystems09.InputModel.QlsHhlRefined
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Papers.QDataFit12.SparseHHL

/-!
# Strict regression consumer for the HHL data-fitting construction

This module is the **actual consumer** of the HHL data-fitting construction.
It does not restate the endpoint propositions: it *uses* them on concrete
instances, so that the construction is exercised by the strict `QatlibTests`
suite.

The instances are deliberately small and fully explicit:

* the counted HHL word at the grid size `M = 8`,
* the scaled Hermitian dilation of the `1×1`
  matrix `(1)`,
* the sine-envelope emitter ledger at
  `M = 1024` and `k = 10`,
* the fresh-copy ledger at `k = 3` and
  post-selection probability `p = 1/2`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace QatlibTests.HhlLinearSolveRegression
open Matrix
open scoped Classical BigOperators

/-! ## §1 The counted HHL access ledger on a concrete grid -/

/-- On the grid `M = 8` the counted word makes `7` forward and `7` backward
oracle calls and the controlled preparation is one further access. -/
theorem regression_q03_counted_split :
    fwdCount (countedHHLWord (D := 1) 8 (0 : ℝ) (1 : Operator 1)) = 7 ∧
      bwdCount (countedHHLWord (D := 1) 8 (0 : ℝ) (1 : Operator 1)) = 7 := by
  exact Qatlib.Concepts.QsvtLinearSolve.AnglesCore.countedHHLWord_forward_backward_split 8 (0 : ℝ) (1 : Operator 1) (by omega)

/-- On the grid `M = 8` with a preparation cost of `5` basic gates the
ledger charges `39` basic gates and `21` oracle calls. -/
theorem regression_q03_ledger_numbers :
    (Qatlib.Concepts.QsvtLinearSolve.AnglesCore.countedLedger 1 8 5).totalGates = 39 ∧
      (Qatlib.Concepts.QsvtLinearSolve.AnglesCore.countedLedger 1 8 5).totalQueries = 21 := by
  constructor
  · simp [Qatlib.Concepts.QsvtLinearSolve.AnglesCore.countedLedger, Qatlib.Concepts.QsvtLinearSolve.AnglesCore.AccessLedger.totalGates]
  · simp [Qatlib.Concepts.QsvtLinearSolve.AnglesCore.countedLedger, Qatlib.Concepts.QsvtLinearSolve.AnglesCore.AccessLedger.totalQueries, Qatlib.Concepts.QsvtLinearSolve.AnglesCore.AccessLedger.runQueries]

/-- The grid resolution `1/M` is charged: at `M = 8` the oracle cost of the
counted word is at least `2/ε - 2` for every accuracy the grid resolves. -/
theorem regression_q03_grid_cost :
    ∀ (ε : ℝ), 0 < ε → (1 : ℝ) / 8 ≤ ε → ((2 * (8 - 1) : ℕ) : ℝ) ≥ 2 / ε - 2 := by
  intro ε hε hres
  exact Qatlib.Concepts.QsvtLinearSolve.AnglesCore.countedHHLWord_queryCount_ge_accuracy_resolution 8 (by omega) hε hres

/-! ## §2 The scaled dilation on a concrete matrix -/

/-- For the `1×1` matrix `(1)` the scaled dilation is
`[[0, 1/4], [1/4, 0]]`: the register transport between the right-hand side
block and the solution block is the factor `1/4`. -/
theorem regression_s2_dilation_block :
    qlsScaledDilation (1 : Matrix (Fin 1) (Fin 1) ℂ) (Sum.inl 0) (Sum.inr 0)
      = (1 / 4 : ℂ) := by
  simp [qlsScaledDilation, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply,
    smul_eq_mul]

/-- The scaled dilation is Hermitian for the same instance. -/
theorem regression_s2_dilation_hermitian :
    (qlsScaledDilation (1 : Matrix (Fin 1) (Fin 1) ℂ)).IsHermitian := by
  exact qlsScaledDilation_isHermitian (1 : Matrix (Fin 1) (Fin 1) ℂ)

/-- The scaled dilation is one quarter of the unscaled Hermitian dilation. -/
theorem regression_s2_dilation_scaling :
    qlsScaledDilation (1 : Matrix (Fin 1) (Fin 1) ℂ)
      = (1 / 4 : ℂ) • Qatlib.Concepts.QlsReadoutSpec.RectDilation.hermitianDilation (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  exact qlsScaledDilation_eq_quarter_hermitianDilation (1 : Matrix (Fin 1) (Fin 1) ℂ)

/-! ## §3 The sine-envelope emitter ledger -/

/-- At `M = 1024` and `k = 10` the emitter's angle budget is at most
`11 · 22 = 242` bits: polynomial in `log(M/ε)`. -/
theorem regression_s2_emitter_budget :
    totalAngleBits 1024 10 ≤ 242 := by
  have hlog : Nat.log2 1024 = 10 := by
    have h2 : 1024 = 2 ^ 10 := by norm_num
    rw [h2, Nat.log2_two_pow]
  simp [totalAngleBits, stageAngleBits, bisectionStages, hlog]

/-- The emitter issues `⌈log₂ M⌉` controlled rotation stages. -/
theorem regression_s2_emitter_stages : bisectionStages 1024 = 11 := by
  unfold bisectionStages
  have h2 : 1024 = 2 ^ 10 := by norm_num
  rw [h2, Nat.log2_two_pow]

/-! ## §4 The signed kernel -/

/-- The sign-consistent filter's kernel mass is an even function of the
eigenvalue: the signed extension inherits the non-negative first-order
budget unchanged. -/
theorem regression_s2_signed_kernel_even :
    ∀ (d θ : ℝ), 0 < d →
      signedKernelMass canonicalSignedFilter d θ
        = signedKernelMass canonicalSignedFilter d (-θ) := by
  intro d θ hd
  exact signedKernelMass_even canonicalSignedFilter canonicalSignedFilter_consistent
    d θ hd

/-- The canonical signed filter normalises its three-flag vector at every
eigenvalue, including the zero mode. -/
theorem regression_s2_signed_normalized :
    ∀ (d θ : ℝ), 0 < d →
      ∑ s : Fin 3, ‖canonicalSignedFilter.hVector d θ s‖ ^ 2 = 1 := by
  intro d θ hd
  exact signed_hVector_normalized canonicalSignedFilter canonicalSignedFilter_consistent
    d θ hd

/-! ## §5 The fresh-copy and data-loading ledgers -/

/-- At `k = 3` and post-selection probability `p = 1/2` the route needs `6`
fresh copies in expectation, i.e. twice the number of usable copies. -/
theorem regression_s3_fresh_copies :
    expectedFreshCopies 3 (1 / 2 : ℝ) = 6 ∧
      (3 : ℝ) ≤ expectedFreshCopies 3 (1 / 2 : ℝ) := by
  constructor
  · simp [expectedFreshCopies]
    norm_num
  · exact expectedFreshCopies_ge_k 3 (by norm_num) (by norm_num)

/-- The data-loading ledger of a sparse input with `s = 12` non-zero
entries of `b = 20` bits costs `240` elementary gates. -/
theorem regression_s3_data_loading :
    dataLoadingGates 12 20 = 240 ∧
      dataLoadingGates 12 20 ≤ dataLoadingGates 13 21 := by
  constructor
  · simp [dataLoadingGates]
  · simp [dataLoadingGates]

/-! ## §6 The whole construction, instantiated -/

/-- **The whole construction, instantiated.**  The three parts are
consumed together: the counted HHL access ledger, the scaled dilation and the
sine-envelope emitter ledger, and the fresh-copy ledger of the data fitting
construction. -/
theorem infrastructure_s2_qls_hhl_regression :
    (Qatlib.Concepts.QsvtLinearSolve.AnglesCore.countedLedger 1 8 5).totalGates = 39 ∧
      (Qatlib.Concepts.QsvtLinearSolve.AnglesCore.countedLedger 1 8 5).totalQueries = 21 ∧
      qlsScaledDilation (1 : Matrix (Fin 1) (Fin 1) ℂ) (Sum.inl 0) (Sum.inr 0)
        = (1 / 4 : ℂ) ∧
      totalAngleBits 1024 10 ≤ 242 ∧
      expectedFreshCopies 3 (1 / 2 : ℝ) = 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Qatlib.Concepts.QsvtLinearSolve.AnglesCore.countedLedger, Qatlib.Concepts.QsvtLinearSolve.AnglesCore.AccessLedger.totalGates]
  · simp [Qatlib.Concepts.QsvtLinearSolve.AnglesCore.countedLedger, Qatlib.Concepts.QsvtLinearSolve.AnglesCore.AccessLedger.totalQueries, Qatlib.Concepts.QsvtLinearSolve.AnglesCore.AccessLedger.runQueries]
  · simp [qlsScaledDilation, Matrix.fromBlocks_apply₁₂, Matrix.smul_apply,
      smul_eq_mul]
  · have hlog : Nat.log2 1024 = 10 := by
      have h2 : 1024 = 2 ^ 10 := by norm_num
      rw [h2, Nat.log2_two_pow]
    simp [totalAngleBits, stageAngleBits, bisectionStages, hlog]
  · simp [expectedFreshCopies]
    norm_num

end QatlibTests.HhlLinearSolveRegression
/-! # Further consumers of the HHL and data-fitting constructions. -/

namespace QatlibTests.HhlExecutionRegression


/-- The access ledger of one HHL run charges `m·d` oracle calls. -/
example : ∀ m d bitTime workspace : ℕ,
    (hhlAccessLedger m d bitTime workspace).oracleCalls = m * d :=
  fun m d bitTime workspace => (Qatlib.Papers.LinearSystems09.InputModel.QlsHhlRefined.thresholdGoal_access_ledger_counts m d bitTime workspace).1

/-- The Simon reduction exponent of the source Theorem 5. -/
example : simonReductionExponent 1 1 = 7 := by
  simp only [simonReductionExponent]
  ring

/-- The logarithmic runtime of the source Simon reduction. -/
example : ∀ α β : ℝ, ∀ n : ℕ, 0 < n →
    Real.log (simonReductionRuntime α β n)
      = α * Real.log (36 * (n : ℝ)) + (3 * α + 4 * β) * (n : ℝ) * Real.log 2 :=
  clause11_simon_runtime_exponent

/-- The cumulative quantization budget of a signed-quantization pipeline. -/
example : ∀ n n' : ℕ, ∀ ε : ℝ, 0 ≤ ε → n ≤ n' →
    cumulativeQuantizationError n ε ≤ cumulativeQuantizationError n' ε :=
  Qatlib.Papers.LinearSystems09.InputModel.QlsHhlRefined.walkGoal_cumulative_quantization_error

/-- The concise parameter readout of the source is monotone in `M'` and `f`. -/
example : ∀ M M' f f' : ℕ, M ≤ M' → f ≤ f' →
    conciseTomographySettings M ≤ conciseTomographySettings M' ∧
      conciseTomographyTotal M f ≤ conciseTomographyTotal M' f' :=
  Qatlib.Papers.QDataFit12.SparseHHL.clause22_concise_tomography_budget

/-- The sparse headline cost of the source fit. -/
example : sparseFitHeadline 2 3 = 2 ^ 3 * 3 ^ 6 := rfl

/-- The unconditional fresh-copy preparation cost dominates `k·c`. -/
example : ∀ k : ℕ, ∀ p c : ℝ, 0 < p → p ≤ 1 → 0 ≤ c →
    k * c ≤ freshCopyTotalCost k p c :=
  Qatlib.Papers.QDataFit12.SparseHHL.clause26_fresh_copy_total_cost

/-- The headline query cost of the source fit phase is monotone in the
dimension, the sparsity and the condition number, at a fixed precision. -/
example : ∀ N N' s s' κ κ' : ℕ, ∀ (ε : ℝ), 0 < ε → N ≤ N' → s ≤ s' → κ ≤ κ' →
    fitHeadlineCost N s κ ε ≤ fitHeadlineCost N' s' κ' ε :=
  Qatlib.Papers.QDataFit12.SparseHHL.clause23_fit_headline_mono

/-- The headline query cost of the source simulation phase is monotone in the
dimension, the sparsity and the condition number, at a fixed precision. -/
example : ∀ N N' s s' κ κ' : ℕ, ∀ (ε : ℝ), 0 < ε → N ≤ N' → s ≤ s' → κ ≤ κ' →
    simulationHeadlineCost N s κ ε ≤ simulationHeadlineCost N' s' κ' ε :=
  Qatlib.Papers.QDataFit12.SparseHHL.clause23_simulation_headline_mono

/-- The headline query cost of the source parameter readout is monotone in the
dimension, the sparsity, the condition number and the number of significant
terms, at fixed precisions. -/
example : ∀ N N' s s' κ κ' M M' : ℕ, ∀ (ε δ : ℝ), 0 < ε → 0 < δ → N ≤ N' → s ≤ s' →
    κ ≤ κ' → M ≤ M' →
    readoutHeadlineCost N s κ M ε δ ≤ readoutHeadlineCost N' s' κ' M' ε δ :=
  Qatlib.Papers.QDataFit12.SparseHHL.clause23_readout_headline_mono

/-- The actual query count of the fit program is the measurement ledger
charged once per sparse simulation call. -/
example : ∀ M r k s κ : ℕ,
    sparseFitQueryCost M r k s κ = dataFitQueryLedger M r k * sparseFitHeadline s κ :=
  Qatlib.Papers.QDataFit12.SparseHHL.clause23_sparse_fit_query_cost_eq

/-- The actual query count of the fit program dominates the bare sparse
headline cost. -/
example : ∀ M r k s κ : ℕ, 1 ≤ M → 1 ≤ r →
    sparseFitHeadline s κ ≤ sparseFitQueryCost M r k s κ :=
  Qatlib.Papers.QDataFit12.SparseHHL.clause23_sparse_fit_query_cost_dominates

/-- The complete unconditional fresh-copy preparation cost charges the gate
and bit cost of every draw of the rejection loop. -/
example : ∀ k : ℕ, ∀ p g b c : ℝ, 0 < p → 0 ≤ g → 0 ≤ b →
    freshCopyTotalCost k p c ≤ freshCopyTotalCostFull k p g b c :=
  Qatlib.Papers.QDataFit12.SparseHHL.clause26_full_cost_dominates_ledger

/-- The unconditional lower bound of the complete fresh-copy preparation
cost. -/
example : ∀ k : ℕ, ∀ p g b c : ℝ, 0 < p → p ≤ 1 → 0 ≤ g → 0 ≤ b → 0 ≤ c →
    k * (g + b + c) ≤ freshCopyTotalCostFull k p g b c :=
  Qatlib.Papers.QDataFit12.SparseHHL.clause26_full_cost_unconditional

/-! ## The accuracy-direction monotonicity of the
headline costs of the source fit -/

/-- The headline cost of the source fit phase is non-increasing in the target
precision `ε`. -/
example : ∀ N s κ : ℕ, ∀ ε ε' : ℝ, 0 < ε → ε ≤ ε' →
    fitHeadlineCost N s κ ε' ≤ fitHeadlineCost N s κ ε :=
  fun N s κ ε ε' hε hle => Qatlib.Papers.QDataFit12.SparseHHL.clause23_fit_headline_anti_mono_eps N s κ ε ε' hε hle

/-- The headline cost of the source simulation phase is non-increasing in the
target precision `ε`. -/
example : ∀ N s κ : ℕ, ∀ ε ε' : ℝ, 0 < ε → ε ≤ ε' →
    simulationHeadlineCost N s κ ε' ≤ simulationHeadlineCost N s κ ε :=
  fun N s κ ε ε' hε hle => Qatlib.Papers.QDataFit12.SparseHHL.clause23_simulation_headline_anti_mono_eps N s κ ε ε' hε hle

/-- The headline cost of the source parameter readout is non-increasing in the
target precision `ε`. -/
example : ∀ N s κ M' : ℕ, ∀ ε ε' δ : ℝ, 0 < ε → 0 < δ → ε ≤ ε' →
    readoutHeadlineCost N s κ M' ε' δ ≤ readoutHeadlineCost N s κ M' ε δ :=
  fun N s κ M' ε ε' δ hε hδ hle =>
    Qatlib.Papers.QDataFit12.SparseHHL.clause23_readout_headline_anti_mono_eps N s κ M' ε ε' δ hε hδ hle

/-- The headline cost of the source parameter readout is non-increasing in the
readout tolerance `δ`. -/
example : ∀ N s κ M' : ℕ, ∀ ε δ δ' : ℝ, 0 < ε → 0 < δ → δ ≤ δ' →
    readoutHeadlineCost N s κ M' ε δ' ≤ readoutHeadlineCost N s κ M' ε δ :=
  fun N s κ M' ε δ δ' hε hδ hle =>
    Qatlib.Papers.QDataFit12.SparseHHL.clause23_readout_headline_anti_mono_delta N s κ M' ε δ δ' hε hδ (lt_of_lt_of_le hδ hle) hle


/-! ## The elementary sin-envelope preparation, the non-Hermitian
least-squares reduction consumer and the signed first-order budget. -/

/-! ### The elementary preparation of the half-grid sine envelope -/

/-- The ledgers of the uniform elementary preparation. -/
example : prepGateCount 8 10 = 24 ∧ prepWorkspace 8 = 8 ∧ prepParamBits 8 10 = 80 := by
  simp [prepGateCount, prepWorkspace, prepParamBits]

/-- The binary parameter of the ramp is within `π/2^k` of the exact
half-grid angle. -/
example : ∀ (M k : ℕ) (τ : Fin M), 0 < M →
    |halfGridAngleDyadic M k τ - halfGridAngle M τ| ≤ Real.pi / 2 ^ k := by
  intro M k τ hM
  exact Qatlib.Papers.LinearSystems09.InputModel.QlsHhlRefined.clause12_halfGridAngle_dyadic_bound M k hM τ

/-- The L2 error of the realized preparation against the exact-angle chirp. -/
example : ∀ M k : ℕ, 0 < M →
    (∑ τ : Fin M,
      ((Real.cos (halfGridAngleDyadic M k τ) - Real.cos (halfGridAngle M τ)) ^ 2 +
        (Real.sin (halfGridAngleDyadic M k τ) - Real.sin (halfGridAngle M τ)) ^ 2)) / (M : ℝ)
      ≤ (2 * Real.pi / 2 ^ k) ^ 2 := by
  intro M k hM
  exact Qatlib.Papers.LinearSystems09.InputModel.QlsHhlRefined.clause12_prep_l2_error M k hM

/-- The half-grid mirror identity, on a concrete grid. -/
example : ∀ (M : ℕ) (τ : Fin M), 0 < M →
    halfGridAngle M (halfGridMirrorIndex M τ) = Real.pi - halfGridAngle M τ := by
  intro M τ hM
  exact Qatlib.Papers.LinearSystems09.InputModel.QlsHhlRefined.clause12_halfGridAngle_mirror M hM τ

/-- The elementary construction targets the published sine-envelope state. -/
example : ∀ (M : ℕ) (τ : Fin M), 0 < M →
    halfGridSymmetrized M τ
      = (Complex.I / (Real.sqrt 2 : ℂ)) * Qatlib.Concepts.HhlAlgorithms.SinEnvFilter.SinEnvelopeHHL.sinEnvelopeState M τ := by
  intro M τ hM
  exact Qatlib.Papers.LinearSystems09.InputModel.QlsHhlRefined.clause12_symmetrized_eq_sinEnvelope M hM τ

/-! ### The non-Hermitian / rectangular least-squares reduction -/

/-- The gate ledger of the dilation route on a concrete `2 × 3` system. -/
example : (dilationRouteLedger 2 3 5).hamiltonianLevels = 5 ∧
    (dilationRouteLedger 2 3 5).extractionLevels = 3 ∧
    (dilationRouteLedger 2 3 5).totalGates = 13 := by
  simp [dilationRouteLedger, dilationSize]

/-- The register transport of the dilation route, on the `1 × 1` matrix
`(1)`: the solution block of the dilation's pseudoinverse action on the
dilated right-hand side is the canonical least-squares vector. -/
example : dilationSolutionBlock
      (matrixPseudoinverse
          (Qatlib.Concepts.QlsReadoutSpec.RectDilation.hermitianDilation
            (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ
        (Qatlib.Concepts.QlsReadoutSpec.RectDilation.dilationInput
          ((1 : Operator 1) *ᵥ Ket 0)))
    = leastSquaresVector (1 : Matrix (Fin 1) (Fin 1) ℂ) ((1 : Operator 1) *ᵥ Ket 0) := by
  exact Qatlib.Papers.LinearSystems09.InputModel.QlsHhlRefined.clause14_solution_block_roundtrip _ _

/-- The residual budget of the route on the `1 × 1` matrix `(1)`. -/
example : ‖stateVector ((1 : Operator 1) *ᵥ Ket 0)‖ ^ 2
      = (leastSquaresOverlap (1 : Matrix (Fin 1) (Fin 1) ℂ) ((1 : Operator 1) *ᵥ Ket 0)) ^ 2
        + ‖stateVector ((1 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ
            leastSquaresVector (1 : Matrix (Fin 1) (Fin 1) ℂ) ((1 : Operator 1) *ᵥ Ket 0)
            - (1 : Operator 1) *ᵥ Ket 0)‖ ^ 2 := by
  exact Qatlib.Papers.LinearSystems09.InputModel.QlsHhlRefined.clause14_residual_budget _ _

/-- The zero-overlap case is preserved: the overlap vanishes exactly when
the canonical least-squares vector vanishes. -/
example : ∀ (O I : Type) [Fintype O] [DecidableEq O] [Fintype I] [DecidableEq I]
    (A : Matrix O I ℂ) (b : QState O),
    leastSquaresOverlap A b = 0 ↔ leastSquaresVector A b = 0 := by
  intro O I _ _ _ _ A b
  exact Qatlib.Papers.LinearSystems09.InputModel.QlsHhlRefined.clause14_zero_overlap_iff A b

/-! ### The signed / low-rank first-order budget -/

/-- The sign-consistent filter inherits the unsigned flag mass at the
mirrored label. -/
example : ∀ d θ : ℝ,
    canonicalSignedFilter.filterF d θ ^ 2 + canonicalSignedFilter.filterG d θ ^ 2
      = Qatlib.Concepts.HhlErrorBridge.FilterStability.sinEnvelopeFilterF d |θ| ^ 2 + Qatlib.Concepts.HhlErrorBridge.FilterStability.sinEnvelopeFilterG d |θ| ^ 2 := by
  intro d θ
  exact Qatlib.Papers.LinearSystems09.InputModel.QlsHhlRefined.clause16_signed_flag_mass_eq_unsigned d θ

/-- The sign extension is a phase: the signed well-phase gate has unit
columns. -/
example : ∀ θ : ℝ, ∀ i : Fin 3, ‖signedWellPhase θ i i‖ = 1 := by
  intro θ i
  exact Qatlib.Papers.LinearSystems09.InputModel.QlsHhlRefined.clause16_sign_phase_columns θ i

/-- The `O(1/(dM))` first-order budget improves with the spectral gap. -/
example : ∀ C d d' M : ℝ, 0 < C → 0 < d → 0 < d' → d ≤ d' → 0 < M →
    signedFirstOrderBudget C d' M ≤ signedFirstOrderBudget C d M := by
  intro C d d' M hC hd hd' h hM
  exact Qatlib.Papers.LinearSystems09.InputModel.QlsHhlRefined.clause16_first_order_budget_mono C d d' M hC hd hd' h hM

/-- The three-part error ledger of the signed route. -/
example : ∀ C d M : ℝ, ∀ k : ℕ, ∀ δ : ℝ,
    signedErrorBudget C d M k δ
      = signedFirstOrderBudget C d M + 32 / 2 ^ k + 2 * (M - 1) * δ := by
  intro C d M k δ
  exact Qatlib.Papers.LinearSystems09.InputModel.QlsHhlRefined.clause16_error_budget_sum C d M k δ

/-- The zero-overlap case blocks the success branch of the signed route. -/
example : ∀ (O I : Type) [Fintype O] [DecidableEq O] [Fintype I] [DecidableEq I]
    (A : Matrix O I ℂ) (b : QState O) (C d M : ℝ) (k : ℕ) (δ : ℝ),
    leastSquaresOverlap A b = 0 → 0 ≤ signedErrorBudget C d M k δ →
      ¬ (signedErrorBudget C d M k δ < d * leastSquaresOverlap A b) := by
  intro O I _ _ _ _ A b C d M k δ hτ hE
  exact Qatlib.Papers.LinearSystems09.InputModel.QlsHhlRefined.clause16_zero_overlap_blocks_success A b C d M k δ hτ hE

/-- The well target is read as a conditional (normalised) vector. -/
example : ∀ (I : Type) [Fintype I] [DecidableEq I] (ψ : QState I) (S : Finset I),
    0 < MeasureProb ψ S → Normalized (PostMeasure ψ S) := by
  intro I _ _ ψ S h
  exact Qatlib.Papers.LinearSystems09.InputModel.QlsHhlRefined.clause16_normalized_well_target ψ S h

-- The endpoints of the construction above are axiom-clean.
#print axioms thresholdGoal_endpoint
#print axioms clause11_endpoint
#print axioms clause13_endpoint
#print axioms Qatlib.Papers.LinearSystems09.InputModel.QlsHhlRefined.walkGoal_endpoint
#print axioms clause22_endpoint
#print axioms clause23_endpoint
#print axioms Qatlib.Papers.QDataFit12.SparseHHL.clause23_fit_headline_anti_mono_eps
#print axioms Qatlib.Papers.QDataFit12.SparseHHL.clause23_simulation_headline_anti_mono_eps
#print axioms Qatlib.Papers.QDataFit12.SparseHHL.clause23_readout_headline_anti_mono_eps
#print axioms Qatlib.Papers.QDataFit12.SparseHHL.clause23_readout_headline_anti_mono_delta
#print axioms clause24_endpoint
#print axioms clause25_endpoint
#print axioms clause26_endpoint
#print axioms clause27_endpoint
#print axioms clause53_endpoint
#print axioms clause55_endpoint
#print axioms clause60_endpoint

end QatlibTests.HhlExecutionRegression
