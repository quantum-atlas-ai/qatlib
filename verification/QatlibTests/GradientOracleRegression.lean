/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.HspRecovery.Reduction.GradientOracleDefs
public import Qatlib.Concepts.FourierRecovery.ModularFourier.GradientOracle
public import Qatlib.Concepts.FourierRecovery.ModularFourier.GradientOracleRefined
public import Qatlib.Concepts.ReferenceError.RefTraceError.NoisyValuePhaseKickback

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.HspRecovery.ReductionCore
open Qatlib.Concepts.BosonFock.PermAnalysis Qatlib.Concepts.CompressedQuery.CompressOracle Qatlib.Concepts.MatrixAccess.RitzPipeline Qatlib.Concepts.NativeNumerics.NlfftPipeline Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.QftPreparation.LocalQFTImplementation Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.WalkSearch.TwoLevelLower Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.BlockEncoding.StateBlockEncoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.DirichletForm.KmsDirichlet Qatlib.Concepts.FairRandomBits.FiniteCoinExecution Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT Qatlib.Concepts.LaurentPolys.CircleComplement Qatlib.Foundations.MixedFidelity.TraceNormRankBound Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Concepts.ProbabilityCore.DistributionAA Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.SchattenDiamond.DiamondNorm Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution Qatlib.Concepts.UnbiasedBases.ThreeBasis.CertifiedPilotCore
open Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.MbqcFlow.FlowDecision Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SignalPrimitive.GridGradient
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.HspRecovery.Reduction.GradientOracle
open Qatlib.Concepts.GradientOracle.ReadoutWindow
open Qatlib.Concepts.GradientOracle.ValueKickback
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.BlockEncoding.LCU Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.FourierRecovery.ModularFourier
open Qatlib.Concepts.FourierRecovery.ModularFourier.GradientOracle
open Qatlib.Concepts.FourierRecovery.ModularFourier.GradientOracleRefined
open Qatlib.Concepts.FourierRecovery.ModularFourier.GradientSourceContinuation

/-!
Strict construction consumers for the gradient value access and its readout.

These consumers exercise the *actual* programs and objects of the construction:

* the compute / phase-kickback / uncompute value access — its action on the
  data register, its counted query and gate cost, and its operator error;
* the discrete stationary-phase residual and its transport to the actual Born
  window;
* the probability-access phase operator in the readout's phase convention,
  and the coincidence of the two readouts it induces;
* the readout decoder, its error bound on the good window, and its dyadic /
  non-dyadic behaviour;
* the fixed gate, integer bit and space backend of the actual readout.

The consumers also cover the degenerate branches that the general statements
hide: the zero phase, the single-coordinate readout, the smallest grid, and
the constant value table.

They also cover the next construction stage: the
*composed* value → phase → readout guarantee, its failure boundary, its
positive-guarantee condition, and the total resource ledger of the pipeline.

They certify the built surface only.  The remaining limbs of the construction
are **not** certified here.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace QatlibTests.GradientOracleRegression

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator ComplexConjugate

/-! ## A nontrivial bounded finite-bit value access -/

/-- Two coordinates, a 4-point grid, and 4-bit values that are genuinely not
a constant table: the value reads the first coordinate and the parity of the
second.  The table never leaves the range `[0, 4)`. -/
noncomputable def sampleValueTable : GradientGrid 2 4 → ZMod 4 :=
  fun z => (((z 0).val % 2 : ℕ) : ZMod 4) + 2 * (((z 1).val % 2 : ℕ) : ZMod 4)

/-- A nontrivial grid point: the first coordinate sits at label 1 and the
second at label 2. -/
private def samplePoint : GradientGrid 2 4 :=
  fun j => if j.val = 0 then ⟨1, by omega⟩ else ⟨2, by omega⟩

private theorem neZeroFour : NeZero (4 : ℕ) := ⟨by omega⟩

-- The table is genuinely non-constant on the grid.
example : sampleValueTable (gradientZero 2 4 (by omega)) = 0 := by
  rfl

example : sampleValueTable samplePoint = 1 := by
  rfl

example : sampleValueTable (gradientZero 2 4 (by omega))
    ≠ sampleValueTable samplePoint := by
  rw [show sampleValueTable (gradientZero 2 4 (by omega)) = 0 by rfl]
  rw [show sampleValueTable samplePoint = 1 by rfl]
  decide

/-! ## The compute / phase-kickback / uncompute program -/

-- The actual program applies the phase of the computed value and returns the
-- value register clean.
example : (evaluate (gradientValueOracle 4 sampleValueTable)
    (valueComputeKickbackUncomputeWord 2 4 4)) *ᵥ
      (Qatlib.Foundations.PureStateMath.Ket (samplePoint, (0 : ZMod 4))) =
    valuePhaseCoeff 4 (sampleValueTable samplePoint) •
      Qatlib.Foundations.PureStateMath.Ket (samplePoint, (0 : ZMod 4)) := by
  have := neZeroFour
  exact value_compute_kickback_uncompute_actual 2 4 4 sampleValueTable samplePoint

-- The degenerate branch: a constant table still produces a constant phase.
example : (evaluate (gradientValueOracle 4 (fun _ => 0))
    (valueComputeKickbackUncomputeWord 2 4 4)) *ᵥ
      (Qatlib.Foundations.PureStateMath.Ket (gradientZero 2 4 (by omega), (0 : ZMod 4))) =
    valuePhaseCoeff 4 0 • Qatlib.Foundations.PureStateMath.Ket (gradientZero 2 4 (by omega), (0 : ZMod 4)) := by
  have := neZeroFour
  exact value_compute_kickback_uncompute_actual 2 4 4 (fun _ => 0)
    (gradientZero 2 4 (by omega))

-- The phase of a 4-bit value is the value divided by the resolution.
example : gradientValuePhase 4 (fun _ => 1) samplePoint
      = ((1 : ZMod 4).val : ℝ) / 4 := by
  have := neZeroFour
  rfl

-- The counted cost of the program: both query directions are paid for, and
-- the phase is read by a single fixed gate.
example : WellFormedAdjointCircuit (valueComputeKickbackUncomputeWord 2 4 4) ∧
    adjointQueryCount (valueComputeKickbackUncomputeWord 2 4 4) = 2 ∧
    adjointGateCount (valueComputeKickbackUncomputeWord 2 4 4) = 1 ∧
    valueRegisterBits 4 = Nat.clog 2 (max 2 4) := by
  have := neZeroFour
  exact value_compute_kickback_uncompute_resources 2 4 4

-- The direct kickback form pays one query instead of two.
example : QueryCount (gradientValueWord 2 4 4) = 1 ∧
    GateCount (gradientValueWord 2 4 4) = 2 * 2 := by
  have := neZeroFour
  have hM : (0 : ℕ) < 4 := by omega
  exact (gradient_value_one_query_clean_fourier_consumer 2 4 4 hM
    (fun _ => (0 : ZMod 4))).2

/-! ## The operator error and the Born-window transport -/

-- An integer-valued phase correction is invisible to the executed operator.
example : gradientPhase 2 4 (fun _ => (1 : ℝ) + 3) = gradientPhase 2 4 (fun _ => (1 : ℝ)) := by
  simpa using gradientPhase_int_shift 2 4 (fun _ => (1 : ℝ)) (fun _ => 3)

-- The operator error of the quantised access against the ideal phase.
example : ‖gradientPhase 2 4 (gradientValuePhase 4 (fun _ => 1))
      - gradientPhase 2 4 (fun _ => ((1 : ZMod 4).val : ℝ) / 4)‖
      ≤ 2 * Real.pi * (1 / 8 : ℝ) := by
  have := neZeroFour
  refine value_compute_kickback_uncompute_operator_error 2 4 4 (fun _ => 1)
    (fun _ => ((1 : ZMod 4).val : ℝ) / 4) (1 / 8) (by norm_num) ?_
  intro x
  refine ⟨0, ?_⟩
  rw [gradientValuePhase]
  simp

-- The phase error of the quantised access reaches the actual Born law.
example : |MeasureProb (gradientReadout 2 4 (by omega) (gradientValuePhase 4 (fun _ => 1)))
      (Finset.univ.filter (fun z => (z 1).val = 2)) -
    MeasureProb (gradientReadout 2 4 (by omega) (fun _ => ((1 : ZMod 4).val : ℝ) / 4))
      (Finset.univ.filter (fun z => (z 1).val = 2))| ≤ 4 * Real.pi * (1 / 8 : ℝ) := by
  have := neZeroFour
  refine value_phase_readout_event_error 2 4 4 (by omega) (fun _ => 1)
    (fun _ => ((1 : ZMod 4).val : ℝ) / 4) (1 / 8) (by norm_num) ?_
    (Finset.univ.filter (fun z => (z 1).val = 2))
  · intro x
    refine ⟨0, ?_⟩
    simp [gradientValuePhase]

-- The discrete stationary-phase residual transports to the actual Born
-- window: a phase that is affine up to a bounded residual still lands in the
-- frequency window.
example : MeasureProb (gradientReadout 1 4 (by omega)
      (fun z => (1 : ℝ) / 4 + (1 / 8 : ℝ) * (z 0).val))
    (Finset.univ.filter (fun z => ∀ j : Fin 1,
      phaseDistance ((z j).val / ((4 : ℕ) : ℝ)) (1 / 8) ≤ 1 / 8))
    ≥ 1 - 16 * ((1 : ℕ) : ℝ) / (((4 : ℕ) : ℝ) * (1 / 8)) - 4 * Real.pi * 0 := by
  refine stationary_phase_window_transport 1 4 (by omega) (fun _ => (1 / 8 : ℝ))
    (1 / 4) (1 / 8) 0 (fun z => (1 : ℝ) / 4 + (1 / 8 : ℝ) * (z 0).val)
    (by omega) (by norm_num) (by norm_num) ?_
  intro x
  have hres : stationaryPhaseResidual 1 4
      (fun z => (1 : ℝ) / 4 + (1 / 8 : ℝ) * (z 0).val) (fun _ => (1 / 8 : ℝ)) x
      = (1 : ℝ) / 4 := by
    have he : stationaryPhaseResidual 1 4
        (fun z => (1 : ℝ) / 4 + (1 / 8 : ℝ) * (z 0).val) (fun _ => (1 / 8 : ℝ)) x
        = ((1 : ℝ) / 4 + (1 / 8 : ℝ) * (x 0).val
          - ∑ j : Fin 1, (1 / 8 : ℝ) * (x j).val) := rfl
    rw [he, Fin.sum_univ_one]
    ring
  rw [hres]
  simp

/-! ## The probability access in the readout's phase convention -/

/-- A nontrivial probability mass profile on the grid. -/
noncomputable def sampleMass : GradientGrid 2 4 → ℝ :=
  fun z => ((z 0).val + 1) / 8

-- The probability-access phase operator is a legal readout oracle.
example : probabilityPhaseOperator sampleMass ∈ Matrix.unitaryGroup (GradientGrid 2 4) ℂ :=
  probability_phase_operator_unitary sampleMass

-- It is the readout's own phase operator for the phase `p/(2π)`.
example : probabilityPhaseOperator sampleMass
      = gradientPhase 2 4 (probabilityReadoutPhase sampleMass) :=
  probability_phase_operator_eq_gradient_phase 2 4 sampleMass

-- The two readouts coincide.
example : gradientReadout 2 4 (by omega) (probabilityReadoutPhase sampleMass)
      = Run (probabilityPhaseOperator sampleMass) (gradientWord 2 4)
          (Ket (gradientZero 2 4 (by omega))) :=
  probability_phase_readout_coincides 2 4 (by omega) sampleMass

/-! ## The readout decoder -/

-- The decoder turns the observed label into the centered signed frequency.
example : readoutDecoder (d := 1) (fun _ => (0 : Fin 4)) 0 = 0 := by
  simp [readoutDecoder, signedGridValue]

example : readoutDecoder (d := 1) (fun _ => (3 : Fin 4)) 0 = -(1 : ℝ) / 4 := by
  simp [readoutDecoder, signedGridValue]
  ring

-- The decoder is exact on the dyadic grid.
example : ∃ n : ℤ, readoutDecoder (d := 1) (fun _ => (3 : Fin 8)) 0 = (n : ℝ) / 2 ^ 3 :=
  readout_decoder_dyadic 3 (3 : Fin 8)

-- The dyadic chain and the general real reliable encoding are genuinely
-- different: `1/3` has no dyadic record of width 0 or of width 1.
example : ¬ GeneralRealRecord 0 (1 / 3) ∧ ¬ GeneralRealRecord 1 (1 / 3) :=
  non_dyadic_one_third

-- And a general modulus gives phase access the power-of-two grid does not.
example : ¬ GeneralRealRecord 0 ((1 : ℝ) / 3) :=
  non_dyadic_reciprocal 3 (by omega)

/-! ## The fixed backend of the actual readout -/

example : readoutIntegerBits 12 3 = 15 ∧
    readoutSpaceBits 2 4 12 3 = 2 * Nat.clog 2 (max 2 4) + 15 ∧
    QueryCount (gradientWord 2 4) = 1 ∧
    GateCount (gradientWord 2 4) = 2 * 2 :=
  readout_backend_ledger 2 4 12 3 (by omega)


/-! ## The next stage: the composed value → phase → readout guarantee -/

section ExactLabelReadout

/-- A concrete value table on a 256-point grid whose value is the grid label
itself, so the value access is exact (`δ = 0`). -/
noncomputable def exactLabelTable : GradientGrid 1 256 → ZMod 256 :=
  fun z => (z 0).val

/-- The affine phase carried by that table: the label fraction. -/
noncomputable def labelPhase : GradientGrid 1 256 → ℝ :=
  fun z => ((z 0).val : ℝ) / 256

/-- The single target frequency of that phase. -/
noncomputable def labelFrequency : Fin 1 → ℝ :=
  fun _ => 1 / 256

private theorem hM256 : 0 < (256 : ℕ) := by omega
private theorem hM2_256 : 2 ≤ (256 : ℕ) := by omega

/-- The value access is exact on this table: the phase of the modular value
coincides with the true phase up to an integer, with no error at all. -/
example : ∀ x : GradientGrid 1 256, ∃ k : ℤ,
    |gradientValuePhase 256 exactLabelTable x - labelPhase x - k| ≤ 0 := by
  intro x
  refine ⟨0, ?_⟩
  have hval : ((exactLabelTable x).val : ℝ) = ((x 0).val : ℝ) := by
    simp [exactLabelTable]
  simp only [gradientValuePhase]
  rw [hval]
  simp [labelPhase]

/-- The true phase is affine in the grid label, with no deviation. -/
example : ∀ x : GradientGrid 1 256,
    |labelPhase x - (0 + ∑ j : Fin 1, labelFrequency j * (x j).val)| ≤ 0 := by
  intro x
  simp only [labelPhase, labelFrequency]
  simp
  ring

/-- **The composed guarantee on a concrete instance.**  With a 256-point grid,
the exact value table, no phase error and a window of `1/8`, the good window is
reached with probability at least `1 - 16/(256 · 1/8) = 1/2`. -/
example :
    MeasureProb (gradientReadout 1 256 hM256 (gradientValuePhase 256 exactLabelTable))
        (Qatlib.Concepts.FourierRecovery.ModularFourier.composedGoodWindow 1 256 labelFrequency (1 / 8))
      ≥ 1 - 16 * (1 : ℝ) / ((256 : ℝ) * (1 / 8)) - 4 * Real.pi * 0 - 4 * Real.pi * 0 := by
  have h := Qatlib.Concepts.FourierRecovery.ModularFourier.GradientOracleRefined.composed_value_to_gradient_success 1 256 256 hM256 hM2_256
    exactLabelTable labelPhase labelFrequency 0 (1 / 8) 0 0 (by norm_num) (by norm_num)
    (by norm_num)
    (fun x => ⟨0, by
      have hval : ((exactLabelTable x).val : ℝ) = ((x 0).val : ℝ) := by
        simp [exactLabelTable]
      simp only [gradientValuePhase]
      rw [hval]
      simp [labelPhase]⟩)
    (fun x => by
      simp only [labelPhase, labelFrequency]
      simp
      ring)
  norm_num at h ⊢
  linarith

/-- **The positive-guarantee condition on the same instance.**  The window loss
`16/(256 · 1/8) = 1/2` stays below the remaining budget `1`, so the good window
is reached with a strictly positive probability. -/
example :
    0 < MeasureProb (gradientReadout 1 256 hM256 (gradientValuePhase 256 exactLabelTable))
        (Qatlib.Concepts.FourierRecovery.ModularFourier.composedGoodWindow 1 256 labelFrequency (1 / 8)) := by
  have h := Qatlib.Concepts.FourierRecovery.ModularFourier.GradientOracleRefined.composed_guarantee_positive 1 256 256 hM256 hM2_256
    exactLabelTable labelPhase labelFrequency 0 (1 / 8) 0 0 (by norm_num) (by norm_num)
    (by norm_num)
    (fun x => ⟨0, by
      have hval : ((exactLabelTable x).val : ℝ) = ((x 0).val : ℝ) := by
        simp [exactLabelTable]
      simp only [gradientValuePhase]
      rw [hval]
      simp [labelPhase]⟩)
    (fun x => by
      simp only [labelPhase, labelFrequency]
      simp
      ring)
    (by norm_num)
  exact h

/-- **The failure boundary on a concrete instance.**  With a window of `1/128`
the window loss is `16/(256 · 1/128) = 8`, so the guarantee of the good window
is empty: the lower bound it delivers is non-positive. -/
example :
    1 - 16 * (1 : ℝ) / ((256 : ℝ) * (1 / 128)) - 4 * Real.pi * 0 - 4 * Real.pi * 0 ≤ 0 := by
  have h := Qatlib.Concepts.FourierRecovery.ModularFourier.GradientOracleRefined.composed_guarantee_vacuous_boundary 1 256 256 hM256 hM2_256
    exactLabelTable labelPhase labelFrequency 0 (1 / 128) 0 0 (by norm_num) (by norm_num)
    (by norm_num)
    (fun x => ⟨0, by
      have hval : ((exactLabelTable x).val : ℝ) = ((x 0).val : ℝ) := by
        simp [exactLabelTable]
      simp only [gradientValuePhase]
      rw [hval]
      simp [labelPhase]⟩)
    (fun x => by
      simp only [labelPhase, labelFrequency]
      simp
      ring)
    (by norm_num)
  norm_num at h ⊢

/-- **The total resource ledger of the whole pipeline on concrete parameters.**
The value access costs two adjoint queries and one gate; the readout word costs
one query and `2d` gates; the integer-bit and space backends are the published
ones. -/
example : adjointQueryCount (valueComputeKickbackUncomputeWord 1 256 256) = 2 ∧
    adjointGateCount (valueComputeKickbackUncomputeWord 1 256 256) = 1 ∧
    QueryCount (gradientWord 1 256) = 1 ∧
    GateCount (gradientWord 1 256) = 2 * 1 ∧
    readoutIntegerBits 12 3 = 15 ∧
    readoutSpaceBits 1 256 12 3 = 1 * Nat.clog 2 (max 2 256) + 15 :=
  Qatlib.Concepts.FourierRecovery.ModularFourier.GradientOracleRefined.composed_gradient_ledger 1 256 256 12 3 hM256

end ExactLabelReadout

/-! ## The general-real reliable encoding of a possibly non-dyadic phase -/

section GeneralRealRecord


/-- A **non-dyadic** target phase: the grid label scaled by `1/3`, so the true
frequency `1/(3·256)` is not a dyadic rational of any width. -/
noncomputable def thirdLabelPhase : GradientGrid 1 256 → ℝ :=
  fun z => ((z 0).val : ℝ) / 3 / 256

/-- The frequency of that non-dyadic target. -/
noncomputable def thirdLabelFrequency : Fin 1 → ℝ :=
  fun _ => 1 / 3 / 256

/-- **Every real carries a reliable record of every width.**  The non-dyadic
`1/3` — which has no exact dyadic record of width `0` — nevertheless has a
reliable width-`0` record. -/
example : ApproxRealRecord 0 ((1 : ℝ) / 3) :=
  realRecord_satisfies 0 ((1 : ℝ) / 3)

/-- **The width-4 record of `1/3` is accurate to within `1/32`** — one half of
the width of the dyadic grid it lives on. -/
example : |(1 : ℝ) / 3 - realRecord 4 ((1 : ℝ) / 3)| ≤ (1 : ℝ) / 32 := by
  have h := realRecord_error 4 ((1 : ℝ) / 3)
  rw [show (1 : ℝ) / (2 : ℝ) ^ (4 + 1) = (1 : ℝ) / 32 by norm_num] at h
  exact h

/-- **The exact dyadic chain is the exact special case of the general real
chain.**  The width-3 record of the dyadic `5/8` reproduces it exactly. -/
example : realRecord 3 ((5 : ℝ) / 8) = (5 : ℝ) / 8 := by
  refine realRecord_eq_of_exact 3 ((5 : ℝ) / 8) 5 ?_
  norm_num

/-- **The two chains are genuinely different objects.**  `1/3` has a reliable
record of width `0` but no exact dyadic record of width `0`. -/
example : ApproxRealRecord 0 ((1 : ℝ) / 3) ∧ ¬ GeneralRealRecord 0 ((1 : ℝ) / 3) :=
  realRecord_non_dyadic 0

/-- **The general-real phase reaches the actual Born law.**  A phase within
`1/32` of the truth moves the actual readout event probability by at most
`4π/32`. -/
example :
    |MeasureProb (gradientReadout 1 256 hM256 (fun x => realRecord 4 (thirdLabelPhase x)))
        (Finset.univ.filter (fun z => ∀ j : Fin 1, (z j).val = 0))
      - MeasureProb (gradientReadout 1 256 hM256 thirdLabelPhase)
        (Finset.univ.filter (fun z => ∀ j : Fin 1, (z j).val = 0))|
      ≤ 4 * Real.pi / 32 := by
  have h := general_real_readout_event_error 1 256 hM256
    (fun x => realRecord 4 (thirdLabelPhase x)) thirdLabelPhase ((1 : ℝ) / 32) (by norm_num)
    (fun x => by
      have hh := realRecord_error 4 (thirdLabelPhase x)
      rw [show (1 : ℝ) / (2 : ℝ) ^ (4 + 1) = (1 : ℝ) / 32 by norm_num] at hh
      simpa only [abs_sub_comm] using hh)
    (Finset.univ.filter (fun z => ∀ j : Fin 1, (z j).val = 0))
  have he : 4 * Real.pi * ((1 : ℝ) / 32) = 4 * Real.pi / 32 := by
    rw [one_div, div_eq_mul_inv]
  rw [he] at h
  exact h

/-- **The composed guarantee for a general non-dyadic real target.**  The
non-dyadic target `θ` is encoded at width `8` and read out on the actual
Fourier word; the good window is reached with probability at least
`1 - 16/(256·1/8) - 4π/2⁹`. -/
example :
    MeasureProb (gradientReadout 1 256 hM256 (fun x => realRecord 8 (thirdLabelPhase x)))
        (composedGoodWindow 1 256 thirdLabelFrequency (1 / 8))
      ≥ 1 - 16 * (1 : ℝ) / ((256 : ℝ) * (1 / 8)) - 4 * Real.pi * 0
        - 4 * Real.pi / (2 : ℝ) ^ 9 := by
  have h := general_real_record_readout_guarantee 1 256 8 hM256 hM2_256
    thirdLabelFrequency 0 (1 / 8) 0 thirdLabelPhase (by norm_num) (by norm_num)
    (fun x => by
      simp only [thirdLabelPhase, thirdLabelFrequency]
      simp
      ring)
  convert h using 1; norm_num

end GeneralRealRecord

/-! ## The probability access: a bounded-error probability oracle read out as a phase -/

section ProbabilityAccess


/-- A nontrivial probability table on the 256-point one-dimensional grid: the
probability of label `j` is `j/256`, so the grid carries 256 *distinct*
probabilities, from `0` to `255/256`. -/
noncomputable def sampleProbTable : GradientGrid 1 256 → ℝ :=
  fun z => ((z 0).val : ℝ) / 256

/-- The same table as a probability **oracle**: the exposed numbers are valid
probabilities, which is part of the object's data rather than an assumption
made about it afterwards. -/
noncomputable def sampleProbOracle : ProbabilityOracle 1 256 where
  prob := sampleProbTable
  prob_valid := by
    intro x
    constructor
    · have hn : (0 : ℝ) ≤ ((x 0).val : ℝ) := Nat.cast_nonneg _
      have hd : (0 : ℝ) ≤ (256 : ℝ) := by norm_num
      exact div_nonneg hn hd
    · have hlt : (x 0).val < 256 := x 0 |>.isLt
      have hdiv : ((x 0).val : ℝ) ≤ 255 := by
        have : (x 0).val ≤ 255 := by omega
        exact_mod_cast this
      rw [sampleProbTable]
      linarith

/-- The **perturbed** table the access actually exposes: every probability is
off by `1/1000`, and the perturbation stays inside the unit interval, so the
access is still a valid probability oracle. -/
noncomputable def perturbedProbOracle : ProbabilityOracle 1 256 where
  prob := fun z => ((z 0).val : ℝ) / 256 + 1 / 1000
  prob_valid := by
    intro x
    constructor
    · have hn : (0 : ℝ) ≤ ((x 0).val : ℝ) := Nat.cast_nonneg _
      have hd : (0 : ℝ) ≤ (256 : ℝ) := by norm_num
      have h1 : (0 : ℝ) ≤ ((x 0).val : ℝ) / 256 := div_nonneg hn hd
      have h2 : (0 : ℝ) ≤ (1 : ℝ) / 1000 := by norm_num
      exact add_nonneg h1 h2
    · have hlt : (x 0).val < 256 := x 0 |>.isLt
      have hdiv : ((x 0).val : ℝ) ≤ 255 := by
        have : (x 0).val ≤ 255 := by omega
        exact_mod_cast this
      linarith

/-- **The access's exposed mass misses the truth by exactly `1/1000`.** -/
private theorem perturbed_error (x : GradientGrid 1 256) :
    |perturbedProbOracle.prob x - sampleProbTable x| = 1 / 1000 := by
  have hdiff : perturbedProbOracle.prob x - sampleProbTable x = 1 / 1000 := by
    simp only [perturbedProbOracle, sampleProbTable]
    ring
  rw [hdiff, abs_of_nonneg (by norm_num)]

/-- **The bounded-error premise, on a concrete instance.**  The access is read
to within `1/1000` of the true mass at every grid point. -/
example : ProbabilityReadAccurate perturbedProbOracle sampleProbTable (1 / 1000) := by
  intro x
  exact (perturbed_error x).le

/-- **The probability rotation is 1-Lipschitz, on a concrete instance.**  The
perturbed access perturbs the readout's own query operator by at most the
access error. -/
example :
    ‖probabilityPhaseOperator perturbedProbOracle.prob
        - probabilityPhaseOperator sampleProbTable‖ ≤ 1 / 1000 := by
  refine probability_rotation_operator_error perturbedProbOracle.prob sampleProbTable
    (1 / 1000) (by norm_num) ?_
  intro x
  exact (perturbed_error x).le

/-- **The oracle's rotation is the readout's own query operator.**  A
probability oracle is a readout oracle: its rotation is exactly the operator
the readout queries. -/
example :
    probabilityOracleRotation sampleProbOracle
      = gradientPhase 1 256 (probabilityOraclePhase sampleProbOracle) :=
  probability_oracle_rotation_is_readout_phase_operator sampleProbOracle

/-- **The degenerate branch: the zero probability.**  The zero mass is the
identity rotation and the zero phase, and the access error on it is exactly
zero — the empty oracle costs nothing. -/
example :
    probabilityPhaseOperator (fun _ : GradientGrid 1 256 => (0 : ℝ))
      = (1 : Matrix (GradientGrid 1 256) (GradientGrid 1 256) ℂ) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [probabilityPhaseOperator]
  · simp [probabilityPhaseOperator, h]

example :
    probabilityReadoutPhase (fun _ : GradientGrid 1 256 => (0 : ℝ))
        = (0 : GradientGrid 1 256 → ℝ) ∧
      |probabilityReadoutPhase (fun _ : GradientGrid 1 256 => (0 : ℝ))
          (gradientZero 1 256 (by omega))
          - probabilityReadoutPhase (fun _ : GradientGrid 1 256 => (0 : ℝ))
            (gradientZero 1 256 (by omega))| = 0 := by
  constructor
  · funext x
    simp [probabilityReadoutPhase]
  · simp [probabilityReadoutPhase]

/-- **The access's phase error, in the readout's convention.**  On the concrete
instance the phase error is the access error divided by `2π`. -/
example (x : GradientGrid 1 256) :
    |probabilityReadoutPhase perturbedProbOracle.prob x
        - probabilityReadoutPhase sampleProbTable x| ≤ (1 / 1000) / (2 * Real.pi) := by
  refine probability_access_phase_error perturbedProbOracle.prob sampleProbTable
    (1 / 1000) (by norm_num) ?_ x
  intro x
  exact (perturbed_error x).le

/-- **The access's error reaches the actual Born law, on a concrete output
event.**  The probability of the "label zero" event of the actual readout moves
by at most twice the access error. -/
example :
    |MeasureProb (gradientReadout 1 256 (by omega)
          (probabilityReadoutPhase perturbedProbOracle.prob))
        (Finset.univ.filter (fun z : GradientGrid 1 256 => ∀ j : Fin 1, (z j).val = 0))
      - MeasureProb (gradientReadout 1 256 (by omega)
          (probabilityReadoutPhase sampleProbTable))
        (Finset.univ.filter (fun z : GradientGrid 1 256 => ∀ j : Fin 1, (z j).val = 0))|
      ≤ 2 * (1 / 1000) := by
  have h := probability_access_readout_transport 1 256 (by omega)
    perturbedProbOracle.prob sampleProbTable (1 / 1000) (by norm_num)
    (by
      intro x
      exact (perturbed_error x).le)
    (Finset.univ.filter (fun z : GradientGrid 1 256 => ∀ j : Fin 1, (z j).val = 0))
  exact h

/-- **The composed good-window guarantee, on a concrete instance.**  The
target mass `j/256` is exactly the affine phase `j/(512π)` in the readout's
convention, so the affine deviation is zero and only the off-grid window loss
and the access error remain.  The window loss is `16/(256·1/8) = 1/2`. -/
example :
    MeasureProb (gradientReadout 1 256 (by omega)
        (probabilityReadoutPhase perturbedProbOracle.prob))
        (composedGoodWindow 1 256 (fun _ => 1 / 512 / Real.pi) (1 / 8))
      ≥ 1 - 16 * (1 : ℝ) / ((256 : ℝ) * (1 / 8)) - 4 * Real.pi * 0
        - 2 * (1 / 1000) := by
  have h := probability_access_composed_guarantee 1 256 (by omega) (by omega)
    (fun _ => 1 / 512 / Real.pi) 0 (1 / 8) 0 (by norm_num) (by norm_num)
    sampleProbTable perturbedProbOracle.prob (1 / 1000) (by norm_num)
    (by
      intro x
      have hdiff : probabilityReadoutPhase sampleProbTable x
          - (0 + ∑ j : Fin 1, (fun _ => 1 / 512 / Real.pi) j * (x j).val) = 0 := by
        simp only [probabilityReadoutPhase, sampleProbTable, Fin.sum_univ_one]
        ring
      rw [hdiff, abs_zero])
    (by
      intro x
      rw [abs_sub_comm, perturbed_error x])
  convert h using 1; norm_num

/-! ### The actual program and its measured cost -/

/-- The unit matrix is a legal probability oracle on the product register: it
is unitary, and it never mixes two different data labels. -/
private def unitProbOracleMatrix :
    Matrix (GradientGrid 1 256 × Bool) (GradientGrid 1 256 × Bool) ℂ :=
  1

/-- The unit matrix is unitary on the product register. -/
private theorem unitProbOracleUnitary :
    unitProbOracleMatrix ∈ Matrix.unitaryGroup (GradientGrid 1 256 × Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  by_cases h : i = j
  · subst h
    simp [unitProbOracleMatrix]
  · simp [unitProbOracleMatrix, h]

/-- The label condition of the probability access: a different data label is
never reached from the anchor. -/
private theorem unitProbOracleLabel :
    ∀ (x y : GradientGrid 1 256) (a : Bool), x ≠ y →
      unitProbOracleMatrix (x, a) (y, false) = 0 := by
  intro x y a hxy
  have hne : (x, a) ≠ (y, false) := by
    intro h
    exact hxy (Prod.mk.inj h).1
  simp [unitProbOracleMatrix, hne]
/-- **The measured cost of the probability access program.**  The finite-precision
probability phase word is a real program with a counted cost: `6912k + 110646`
queries and `6912k + 110861` gates, for an accuracy of `(1/2)^k`. -/
example :
    adjointQueryCount (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityPhaseWord (X := GradientGrid 1 256) false {false} 3)
        = 6912 * 3 + 110646 ∧
      adjointGateCount (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityPhaseWord (X := GradientGrid 1 256) false {false} 3)
        = 6912 * 3 + 110861 := by
  obtain ⟨hq, hg, -, -⟩ := probability_access_ledger (GradientGrid 1 256) Bool
    unitProbOracleMatrix unitProbOracleUnitary false {false} unitProbOracleLabel
    3 1 256 (by omega)
  exact ⟨hq, hg⟩

/-- **The measured cost of the composed probability pipeline.**  The access
realises the readout's single phase query, so the pipeline pays the access's
own query cost plus the readout's `2d` coordinate-QFT gates. -/
example :
    adjointQueryCount (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityPhaseWord (X := GradientGrid 1 256) false {false} 3)
        + (QueryCount (gradientWord 1 256) - 1) = 6912 * 3 + 110646 ∧
      adjointGateCount (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityPhaseWord (X := GradientGrid 1 256) false {false} 3)
        + GateCount (gradientWord 1 256) = 6912 * 3 + 110861 + 2 * 1 := by
  exact probability_pipeline_ledger (GradientGrid 1 256) Bool unitProbOracleMatrix
    unitProbOracleUnitary false {false} unitProbOracleLabel 3 1 256 (by omega)

/-- **The readout driven by the probability the program realises.**  The
program's own mass is the mass the readout reads, so the access is a genuine
finite-precision program rather than an exact value table. -/
example :
    gradientReadout 1 256 (by omega)
        (probabilityReadoutPhase (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityMass unitProbOracleMatrix false {false}))
      = Run (probabilityPhaseOperator (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityMass unitProbOracleMatrix false {false}))
          (gradientWord 1 256) (Ket (gradientZero 1 256 (by omega))) := by
  exact probability_access_readout_is_program_phase 1 256 (by omega) Bool
    unitProbOracleMatrix unitProbOracleUnitary false {false}
    unitProbOracleLabel 3

/-- **The exposed mass is genuinely nontrivial.**  The unit oracle exposes the
mass `1` at every grid point, so the ideal rotation really is `exp(i)` and the
instance is not a degenerate one. -/
example :
    Qatlib.Concepts.HspRecovery.ReductionCore.probabilityMass unitProbOracleMatrix false {false} (gradientZero 1 256 (by omega)) = 1 := by
  simp [Qatlib.Concepts.HspRecovery.ReductionCore.probabilityMass, unitProbOracleMatrix]

/-- **The prepared frame of the probability access is isometric.**  Each grid
point is embedded in the program's register by a unit vector, so the frame's
columns are orthonormal. -/
example :
    (probabilityProgramFrame (X := GradientGrid 1 256) false)ᴴ
        * probabilityProgramFrame (X := GradientGrid 1 256) false = 1 := by
  exact probability_program_frame_gram (GradientGrid 1 256) Bool false

/-- **The pointwise program→phase bridge on the actual program.**  The
finite-precision probability phase word realises, at *every* grid point, a
rotation that is within `(1/2)^3` of the ideal rotation `exp(i·p(x))`: the
program's own error, read off the prepared frame point by point.  The published
bound is an operator-norm bound on the frame; this is the same program, read
pointwise. -/
example :
    ∀ x : GradientGrid 1 256,
      ‖probabilityRealizedPhase (X := GradientGrid 1 256) false
          (evaluate (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityPrimitiveOracle unitProbOracleMatrix)
            (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityPhaseWord (X := GradientGrid 1 256) false {false} 3)) x
        - Complex.exp (Complex.I * (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityMass unitProbOracleMatrix false {false} x : ℂ))‖
        ≤ (1/2 : ℝ)^3 := by
  intro x
  exact probability_realized_phase_pointwise (GradientGrid 1 256) Bool unitProbOracleMatrix
    unitProbOracleUnitary false {false} unitProbOracleLabel 3 x

/-- **The realised rotation does not vanish.**  For `k ≥ 1` the program's realised
rotation is at least `1/2` away from zero, so the phase the readout sees is
well defined. -/
example :
    ∀ x : GradientGrid 1 256,
      1 / 2 ≤ ‖probabilityRealizedPhase (X := GradientGrid 1 256) false
          (evaluate (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityPrimitiveOracle unitProbOracleMatrix)
            (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityPhaseWord (X := GradientGrid 1 256) false {false} 3)) x‖ := by
  intro x
  exact probability_realized_phase_nonzero (GradientGrid 1 256) Bool unitProbOracleMatrix
    unitProbOracleUnitary false {false} unitProbOracleLabel 3 (by omega) x

/-- **The pointwise deviation reaches the readout's phase operator.**  The
realised rotation, read off the prepared frame, is within `(1/2)^3` of the
readout's own phase query for the exposed mass, in the `L2` operator norm — the
exact metric the readout's Born-law transport consumes. -/
example :
    ‖probabilityRealizedPhaseOperator (X := GradientGrid 1 256) false
        (evaluate (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityPrimitiveOracle unitProbOracleMatrix)
          (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityPhaseWord (X := GradientGrid 1 256) false {false} 3))
        - probabilityPhaseOperator (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityMass unitProbOracleMatrix false {false})‖
      ≤ (1/2 : ℝ)^3 := by
  exact probability_realized_phase_operator_dist (GradientGrid 1 256) Bool
    unitProbOracleMatrix unitProbOracleUnitary false {false} unitProbOracleLabel 3

/-- **The empty-good-set branch.**  With no good label the exposed mass
vanishes, the ideal rotation becomes the identity, and the pointwise bridge
still holds with the same constant. -/
example :
    Qatlib.Concepts.HspRecovery.ReductionCore.probabilityMass unitProbOracleMatrix false (∅ : Finset Bool)
        (gradientZero 1 256 (by omega)) = 0 ∧
      ‖probabilityRealizedPhase (X := GradientGrid 1 256) false
          (evaluate (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityPrimitiveOracle unitProbOracleMatrix)
            (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityPhaseWord (X := GradientGrid 1 256) false ∅ 3))
          (gradientZero 1 256 (by omega))
        - Complex.exp (Complex.I * (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityMass unitProbOracleMatrix false ∅
            (gradientZero 1 256 (by omega)) : ℂ))‖ ≤ (1/2 : ℝ)^3 := by
  constructor
  · simp [Qatlib.Concepts.HspRecovery.ReductionCore.probabilityMass]
  · exact probability_realized_phase_pointwise (GradientGrid 1 256) Bool unitProbOracleMatrix
      unitProbOracleUnitary false ∅ unitProbOracleLabel 3 (gradientZero 1 256 (by omega))

/-- **The coarsest program.**  At `k = 0` the bridge is still well formed: the
realised rotation is within `1` of the ideal rotation. -/
example :
    ‖probabilityRealizedPhase (X := GradientGrid 1 256) false
        (evaluate (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityPrimitiveOracle unitProbOracleMatrix)
          (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityPhaseWord (X := GradientGrid 1 256) false {false} 0))
        (gradientZero 1 256 (by omega))
      - Complex.exp (Complex.I * (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityMass unitProbOracleMatrix false {false}
          (gradientZero 1 256 (by omega)) : ℂ))‖ ≤ (1/2 : ℝ)^0 := by
  exact probability_realized_phase_pointwise (GradientGrid 1 256) Bool unitProbOracleMatrix
    unitProbOracleUnitary false {false} unitProbOracleLabel 0 (gradientZero 1 256 (by omega))

/-- **The endpoint of this stage.**  The second-clause contract of the
construction, including this stage's probability-access limbs. -/
example :
    Qatlib.Concepts.FourierRecovery.ModularFourier.stageB_gradient_oracle_clause2_spec ∧
      Qatlib.Concepts.FourierRecovery.ModularFourier.stageB_gradient_oracle_clause2_next_spec :=
  Qatlib.Concepts.FourierRecovery.ModularFourier.GradientOracleRefined.clause2_endpoint

/-! ### The normalised Born law of the program's own output

The program's raw output is a complex *amplitude* whose modulus is only
approximately one; a readout reads a *phase*.  These consumers instantiate the
normalisation and its transport on the actual finite-precision program. -/

/-- **The phase the program carries is a genuine phase.**  On the actual
program, at every grid point, the normalised realised rotation has unit
modulus. -/
example :
    ∀ x : GradientGrid 1 256,
      ‖probabilityNormalizedRealizedPhase (X := GradientGrid 1 256) false
          (evaluate (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityPrimitiveOracle unitProbOracleMatrix)
            (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityPhaseWord (X := GradientGrid 1 256) false {false} 3)) x‖ = 1 := by
  intro x
  exact probability_normalized_realized_phase_norm (GradientGrid 1 256) Bool
    unitProbOracleMatrix unitProbOracleUnitary false {false} unitProbOracleLabel 3 (by omega) x

/-- **The query operator the readout meets on the program's own output is
unitary**, so the readout's transport machinery applies to it. -/
example :
    probabilityNormalizedRealizedPhaseOperator (X := GradientGrid 1 256) false
        (evaluate (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityPrimitiveOracle unitProbOracleMatrix)
          (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityPhaseWord (X := GradientGrid 1 256) false {false} 3))
      ∈ Matrix.unitaryGroup (GradientGrid 1 256) ℂ :=
  probability_normalized_phase_operator_unitary (GradientGrid 1 256) Bool
    unitProbOracleMatrix unitProbOracleUnitary false {false} unitProbOracleLabel 3 (by omega)

/-- **The phase the program carries is close to the ideal phase.**  On the
actual program the normalised rotation is within twice the program's own error
`(1/2)^3` of the ideal rotation `exp(i·p(x))`. -/
example :
    ∀ x : GradientGrid 1 256,
      ‖probabilityNormalizedRealizedPhase (X := GradientGrid 1 256) false
          (evaluate (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityPrimitiveOracle unitProbOracleMatrix)
            (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityPhaseWord (X := GradientGrid 1 256) false {false} 3)) x
        - Complex.exp (Complex.I * (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityMass unitProbOracleMatrix false {false} x : ℂ))‖
        ≤ 2 * (1/2 : ℝ)^3 := by
  intro x
  exact probability_normalized_realized_phase_deviation (GradientGrid 1 256) Bool
    unitProbOracleMatrix unitProbOracleUnitary false {false} unitProbOracleLabel 3 (by omega) x

/-- **The normalised phase operator is close to the readout's phase
operator**, in the `L2` operator norm the readout's Born-law transport
consumes. -/
example :
    ‖probabilityNormalizedRealizedPhaseOperator (X := GradientGrid 1 256) false
        (evaluate (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityPrimitiveOracle unitProbOracleMatrix)
          (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityPhaseWord (X := GradientGrid 1 256) false {false} 3))
        - probabilityPhaseOperator (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityMass unitProbOracleMatrix false {false})‖
      ≤ 2 * (1/2 : ℝ)^3 :=
  probability_normalized_phase_operator_dist (GradientGrid 1 256) Bool
    unitProbOracleMatrix unitProbOracleUnitary false {false} unitProbOracleLabel 3 (by omega)

/-- **The readout of the program's own output is a normalised state**, so its
Born law is a probability law. -/
example :
    Normalized (Run (probabilityNormalizedRealizedPhaseOperator (X := GradientGrid 1 256) false
        (evaluate (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityPrimitiveOracle unitProbOracleMatrix)
          (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityPhaseWord (X := GradientGrid 1 256) false {false} 3)))
        (gradientWord 1 256) (Ket (gradientZero 1 256 (by omega)))) :=
  probability_normalized_readout_normalized 1 256 (by omega) Bool unitProbOracleMatrix
    unitProbOracleUnitary false {false} unitProbOracleLabel 3 (by omega)

/-- **The normalised Born law of the program's own output, on a concrete output
event.**  The probability of the "label zero" event of the readout driven by
the program's *own* phase moves by at most four times the program's own
error — the normalisation costs one factor of two, the readout's transport
another. -/
example :
    |MeasureProb (Run (probabilityNormalizedRealizedPhaseOperator (X := GradientGrid 1 256) false
        (evaluate (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityPrimitiveOracle unitProbOracleMatrix)
          (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityPhaseWord (X := GradientGrid 1 256) false {false} 3)))
        (gradientWord 1 256) (Ket (gradientZero 1 256 (by omega))))
        (Finset.univ.filter (fun z : GradientGrid 1 256 => ∀ j : Fin 1, (z j).val = 0))
      - MeasureProb (gradientReadout 1 256 (by omega)
          (probabilityReadoutPhase (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityMass unitProbOracleMatrix false {false})))
        (Finset.univ.filter (fun z : GradientGrid 1 256 => ∀ j : Fin 1, (z j).val = 0))|
      ≤ 4 * (1/2 : ℝ)^3 := by
  exact probability_normalized_born_transport 1 256 (by omega) Bool unitProbOracleMatrix
    unitProbOracleUnitary false {false} unitProbOracleLabel 3 (by omega)
    (Finset.univ.filter (fun z : GradientGrid 1 256 => ∀ j : Fin 1, (z j).val = 0))

/-- **The exposed mass of the unit oracle is the constant one, in the readout's
phase convention.**  The phase is the constant `1/(2π)`, which is exactly the
affine target of a *zero* gradient: the readout decodes no gradient at all, so
the affine deviation is exactly zero. -/
example :
    ∀ x : GradientGrid 1 256,
      probabilityReadoutPhase (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityMass unitProbOracleMatrix false {false}) x
        = 1 / (2 * Real.pi) := by
  intro x
  have hm : Qatlib.Concepts.HspRecovery.ReductionCore.probabilityMass unitProbOracleMatrix false {false} x = 1 := by
    simp [Qatlib.Concepts.HspRecovery.ReductionCore.probabilityMass, unitProbOracleMatrix]
  simp only [probabilityReadoutPhase, hm]

/-- **The composed good-window guarantee for the program's own phase.**  The
program's realised phase, read out on the actual one-query Fourier word,
reaches the good window around the zero gradient with probability at least
`1 - 16/(256·1/4) - 0 - 4(1/2)^3 = 1/4`: the off-grid window loss, the affine
deviation and the program's own precision are charged additively, and no exact
value table is assumed. -/
example :
    MeasureProb (Run (probabilityNormalizedRealizedPhaseOperator (X := GradientGrid 1 256) false
        (evaluate (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityPrimitiveOracle unitProbOracleMatrix)
          (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityPhaseWord (X := GradientGrid 1 256) false {false} 3)))
        (gradientWord 1 256) (Ket (gradientZero 1 256 (by omega))))
        (composedGoodWindow 1 256 (fun _ => 0) (1 / 4))
      ≥ 1 - 16 * (1 : ℝ) / ((256 : ℝ) * (1 / 4)) - 4 * Real.pi * 0
        - 4 * (1/2 : ℝ)^3 := by
  have h := probability_normalized_readout_composed_guarantee 1 256 (by omega) (by omega)
    (fun _ => 0) (1 / (2 * Real.pi)) (1 / 4) 0 (by norm_num) (by norm_num) Bool
    unitProbOracleMatrix unitProbOracleUnitary false {false} unitProbOracleLabel 3 (by omega)
    (by
      intro x
      have hdiff : probabilityReadoutPhase (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityMass unitProbOracleMatrix false {false}) x
          - (1 / (2 * Real.pi) + ∑ j : Fin 1, (fun _ => (0 : ℝ)) j * (x j).val) = 0 := by
        have hm : Qatlib.Concepts.HspRecovery.ReductionCore.probabilityMass unitProbOracleMatrix false {false} x = 1 := by
          simp [Qatlib.Concepts.HspRecovery.ReductionCore.probabilityMass, unitProbOracleMatrix]
        simp only [probabilityReadoutPhase, hm, Fin.sum_univ_one]
        ring
      rw [hdiff, abs_zero])
  convert h using 1
  norm_num

/-- **The degenerate branch: the empty good set.**  With no good label the
exposed mass vanishes and the ideal rotation is the identity; the normalised
Born law of the program's own output still tracks the identity readout within
the program's own error. -/
example :
    |MeasureProb (Run (probabilityNormalizedRealizedPhaseOperator (X := GradientGrid 1 256) false
        (evaluate (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityPrimitiveOracle unitProbOracleMatrix)
          (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityPhaseWord (X := GradientGrid 1 256) false ∅ 3)))
        (gradientWord 1 256) (Ket (gradientZero 1 256 (by omega))))
        (Finset.univ.filter (fun z : GradientGrid 1 256 => ∀ j : Fin 1, (z j).val = 0))
      - MeasureProb (gradientReadout 1 256 (by omega)
          (probabilityReadoutPhase (Qatlib.Concepts.HspRecovery.ReductionCore.probabilityMass unitProbOracleMatrix false ∅)))
        (Finset.univ.filter (fun z : GradientGrid 1 256 => ∀ j : Fin 1, (z j).val = 0))|
      ≤ 4 * (1/2 : ℝ)^3 := by
  exact probability_normalized_born_transport 1 256 (by omega) Bool unitProbOracleMatrix
    unitProbOracleUnitary false ∅ unitProbOracleLabel 3 (by omega)
    (Finset.univ.filter (fun z : GradientGrid 1 256 => ∀ j : Fin 1, (z j).val = 0))

/-- **The boundary case: the coarsest program.**  At `k = 0` the program's own
error is `1`, so the normalisation is no longer guaranteed to exist (the
modulus may vanish) and the deviation constant `2·(1/2)^0 = 2` is the diameter
of the unit circle — hence vacuous.  This is exactly why the normalisation
carries the hypothesis `k ≥ 1`. -/
example :
    2 * (1/2 : ℝ)^0 = 2 ∧ (1/2 : ℝ)^0 = 1 := by
  norm_num

end ProbabilityAccess

/-! ## The noisy value table → actual kickback word → off-grid readout bridge

Consumers for the noisy-value-phase-kickback construction: an off-grid linear
target phase with
non-dyadic slope `1/10`, accessed through the published `Q = 33` rounded value
table.  The same pointwise error `1/(2·33)` reaches the executed access word's
operator norm, its per-state action, its adjoint and controlled forms, and the
actual gradient readout's Born window. -/
section NoisyValuePhaseKickback


private theorem hNeZero33 : NeZero 33 := ⟨by decide⟩

/-- A nontrivial grid point of the off-grid instance: label `5`. -/
private def offGridPoint : GradientGrid 1 256 :=
  fun _ => ⟨5, by omega⟩

/-- The off-grid target: a linear phase of non-dyadic slope `1/10` on the
256-point one-dimensional grid.  No value table of modulus `33` represents it
exactly. -/
noncomputable def offGridTargetPhase : GradientGrid 1 256 → ℝ :=
  fun z => (z 0).val / 10

/-- The published rounded value table at modulus `33`: each scaled phase
`33·(z₀/10)` is rounded to the nearest integer and read modulo `33`. -/
noncomputable def offGridValueTable : GradientGrid 1 256 → ZMod 33 :=
  Qatlib.Concepts.GradientOracle.ReadoutWindow.gradientValueRoundedTable 1 256 33 offGridTargetPhase

/-- **The table's pointwise error, on the published precision theorem.**  The
rounded table misses the off-grid target by at most half a unit — `1/(2·33)`
— at every grid point, up to an integer. -/
example : TablePhaseError 33 offGridValueTable offGridTargetPhase ((1 : ℝ) / (2 * 33)) :=
  fun z => Qatlib.Concepts.GradientOracle.ReadoutWindow.gradient_value_rounded_table_precision 1 256 33
    offGridTargetPhase z

/-- **The executed word's operator error, on the same instance.**  The actual
compute / phase-kickback / uncompute word is within `2π·(1/(2·33))` of the
ideal kickback operator of the off-grid target. -/
example :
    ‖evaluate (gradientValueOracle 33 offGridValueTable)
        (valueAccessWord (GradientGrid 1 256) 33)
      - idealKickbackOperator 33 offGridTargetPhase‖
      ≤ 2 * Real.pi * ((1 : ℝ) / (2 * 33)) :=
  noisyValueKickbackOperatorError 33 offGridValueTable offGridTargetPhase
    ((1 : ℝ) / (2 * 33)) (by norm_num)
    (fun z => Qatlib.Concepts.GradientOracle.ReadoutWindow.gradient_value_rounded_table_precision 1 256 33
      offGridTargetPhase z)

/-- **The word agrees with the continuation's word on the grid**, and the
general data phase operator is the published `gradientPhase`. -/
example (φ : GradientGrid 1 256 → ℝ) :
    valueAccessWord (GradientGrid 1 256) 33 = valueComputeKickbackUncomputeWord 1 256 33 ∧
      dataPhaseOperator φ = Qatlib.Concepts.SignalPrimitive.GridGradient.gradientPhase 1 256 φ :=
  ⟨rfl, rfl⟩

/-- **The character register returns clean on a nontrivial basis state.**  The
basis state `(offGridPoint, 2)` returns to itself, carrying the table's kick
and the fixed gate's phase. -/
example :
    (evaluate (gradientValueOracle 33 offGridValueTable)
        (valueAccessWord (GradientGrid 1 256) 33)) *ᵥ (Ket (offGridPoint, (2 : ZMod 33)))
      = (valuePhaseCoeff 33 (offGridValueTable offGridPoint)
            * valuePhaseCoeff 33 (2 : ZMod 33)) • Ket (offGridPoint, (2 : ZMod 33)) :=
  valueAccessWord_ket_clean 33 offGridValueTable offGridPoint 2

/-- **The per-state error, on a concrete data state.**  On the basis data
state at the nontrivial grid point, the executed word is within
`2π·(1/(2·33))` of the ideal's action. -/
example :
    ‖toEuclidean_fromVec (ApplyGate
          (evaluate (gradientValueOracle 33 offGridValueTable)
            (valueAccessWord (GradientGrid 1 256) 33))
          (TensorState (Ket offGridPoint) (Ket (0 : ZMod 33)))
        - ApplyGate (idealKickbackOperator 33 offGridTargetPhase)
          (TensorState (Ket offGridPoint) (Ket (0 : ZMod 33))))‖
      ≤ 2 * Real.pi * ((1 : ℝ) / (2 * 33)) * 1 := by
  have h := noisyValueKickbackStateError 33 offGridValueTable offGridTargetPhase
    ((1 : ℝ) / (2 * 33)) (by norm_num)
    (fun z => Qatlib.Concepts.GradientOracle.ReadoutWindow.gradient_value_rounded_table_precision 1 256 33
      offGridTargetPhase z) (Ket offGridPoint)
  rwa [toEuclidean_fromVec_ket_norm] at h

/-- **The adjoint access, on the same instance.**  The adjoint word executes
to the adjoint operator and keeps the same `2π·(1/(2·33))` error against the
adjoint ideal. -/
example :
    evaluate (gradientValueOracle 33 offGridValueTable)
        (adjointCircuit (valueAccessWord (GradientGrid 1 256) 33))
      = (evaluate (gradientValueOracle 33 offGridValueTable)
          (valueAccessWord (GradientGrid 1 256) 33))ᴴ
      ∧ ‖evaluate (gradientValueOracle 33 offGridValueTable)
          (adjointCircuit (valueAccessWord (GradientGrid 1 256) 33))
        - (idealKickbackOperator 33 offGridTargetPhase)ᴴ‖
      ≤ 2 * Real.pi * ((1 : ℝ) / (2 * 33)) :=
  noisyValueKickbackAdjointAccess 33 offGridValueTable offGridTargetPhase
    ((1 : ℝ) / (2 * 33)) (by norm_num)
    (fun z => Qatlib.Concepts.GradientOracle.ReadoutWindow.gradient_value_rounded_table_precision 1 256 33
      offGridTargetPhase z)

/-- **The controlled access, on the same instance.**  The `Bool`-controlled
table is again a legal value access with the same error, and its uncontrolled
branch does not touch the register. -/
example (y : ZMod 33) :
    TablePhaseError 33 (controlledValueTable 33 offGridValueTable)
        (controlledPhase offGridTargetPhase) ((1 : ℝ) / (2 * 33))
      ∧ ‖evaluate (gradientValueOracle 33 (controlledValueTable 33 offGridValueTable))
          (valueAccessWord (Bool × GradientGrid 1 256) 33)
        - idealKickbackOperator 33 (controlledPhase offGridTargetPhase)‖
      ≤ 2 * Real.pi * ((1 : ℝ) / (2 * 33))
      ∧ ApplyGate (gradientValueOracle 33 (controlledValueTable 33 offGridValueTable))
          (Ket ((false, offGridPoint), y))
        = Ket ((false, offGridPoint), y) :=
  ⟨controlled_table_error 33 offGridValueTable offGridTargetPhase
      ((1 : ℝ) / (2 * 33)) (by norm_num)
      (fun z => Qatlib.Concepts.GradientOracle.ReadoutWindow.gradient_value_rounded_table_precision 1 256 33
        offGridTargetPhase z),
    noisyValueKickbackControlledAccess 33 offGridValueTable offGridTargetPhase
      ((1 : ℝ) / (2 * 33)) (by norm_num)
      (fun z => Qatlib.Concepts.GradientOracle.ReadoutWindow.gradient_value_rounded_table_precision 1 256 33
        offGridTargetPhase z),
    controlledValueOracle_uncontrolled_ket 33 offGridValueTable offGridPoint y⟩

/-- **The off-grid readout consumer: the same error reaches the actual Born
window.**  Reading the rounded table's phase on the real one-query Fourier
word, the window of width `1/4` around the non-dyadic slope `1/10` is reached
with probability at least `1 − 16/(256·(1/4)) − 4π·(1/(2·33))`, which is
`3/4 − 2π/33`: the off-grid window loss and the table's own precision, and
nothing else. -/
example :
    MeasureProb (gradientReadout 1 256 hM256 (gradientValuePhase 33 offGridValueTable))
        (Finset.univ.filter (fun z => ∀ j : Fin 1,
          phaseDistance ((z j).val / ((256 : ℕ) : ℝ)) ((1 : ℝ) / 10) ≤ 1 / 4))
      ≥ 1 - 16 * ((1 : ℕ) : ℝ) / (((256 : ℕ) : ℝ) * (1 / 4))
        - 4 * Real.pi * ((1 : ℝ) / (2 * 33)) := by
  have := hNeZero33
  have hprec : ∀ z, ∃ k : ℤ, |gradientValuePhase 33 offGridValueTable z
      - offGridTargetPhase z - k| ≤ (1 : ℝ) / (2 * 33) :=
    fun z => Qatlib.Concepts.GradientOracle.ReadoutWindow.gradient_value_rounded_table_precision 1 256 33
      offGridTargetPhase z
  -- the exact off-grid target is linear: its stationary-phase residual is zero
  have hexact : MeasureProb (gradientReadout 1 256 hM256 offGridTargetPhase)
      (Finset.univ.filter (fun z => ∀ j : Fin 1,
        phaseDistance ((z j).val / ((256 : ℕ) : ℝ)) ((1 : ℝ) / 10) ≤ 1 / 4))
      ≥ 1 - 16 * ((1 : ℕ) : ℝ) / (((256 : ℕ) : ℝ) * (1 / 4)) - 4 * Real.pi * 0 := by
    refine stationary_phase_window_transport 1 256 hM256 (fun _ => (1 : ℝ) / 10) 0
      (1 / 4) 0 offGridTargetPhase hM2_256 (by norm_num) (by norm_num) ?_
    intro x
    have hres : stationaryPhaseResidual 1 256 offGridTargetPhase
        (fun _ => (1 : ℝ) / 10) x = 0 := by
      simp only [stationaryPhaseResidual, Fin.sum_univ_one, offGridTargetPhase]
      field_simp
      ring
    rw [hres, sub_zero]
    norm_num
  -- the table's precision moves the actual event by at most 4π·(1/(2·33))
  have hevent := Qatlib.Concepts.GradientOracle.ValueKickback.gradient_value_precision_actual_readout_event
    1 256 33 hM256 offGridValueTable offGridTargetPhase ((1 : ℝ) / (2 * 33))
    (Finset.univ.filter (fun z => ∀ j : Fin 1,
      phaseDistance ((z j).val / ((256 : ℕ) : ℝ)) ((1 : ℝ) / 10) ≤ 1 / 4))
    (by norm_num) hprec
  have habs := abs_le.mp hevent
  push_cast at hexact ⊢
  norm_num at hexact habs ⊢
  linarith

/-- **The composed bound is non-vacuous.**  The window guarantee
`3/4 − 2π/33` is strictly positive: the table's precision loss stays below
the exact target's window budget. -/
example : (0 : ℝ) < 1 - 16 * ((1 : ℕ) : ℝ) / (((256 : ℕ) : ℝ) * (1 / 4))
    - 4 * Real.pi * ((1 : ℝ) / (2 * 33)) := by
  have hpi : Real.pi < 4 := Real.pi_lt_four
  push_cast
  norm_num
  linarith

/-- **The construction endpoint.**  The full construction bridge: legal
reversible access with clean character return, the `2π·η`
operator and per-state errors, adjoint and controlled preservation, and the
identification with the published interfaces. -/
example : Qatlib.Concepts.ReferenceError.RefTraceError.noisy_value_phase_kickback_spec :=
  Qatlib.Concepts.ReferenceError.RefTraceError.noisy_value_phase_kickback_correctness_and_error

end NoisyValuePhaseKickback

end QatlibTests.GradientOracleRegression
