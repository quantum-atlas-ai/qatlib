/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.FourierRecovery.ModularFourier.FourierGradient
import Mathlib.Tactic.NormNum.NatLog

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BosonFock.PermAnalysis Qatlib.Concepts.CompressedQuery.CompressOracle Qatlib.Concepts.MatrixAccess.RitzPipeline Qatlib.Concepts.NativeNumerics.NlfftPipeline Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.QftPreparation.LocalQFTImplementation Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.WalkSearch.TwoLevelLower Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.BlockEncoding.StateBlockEncoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Foundations.DirichletForm.KmsDirichlet Qatlib.Concepts.FairRandomBits.FiniteCoinExecution Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT Qatlib.Concepts.LaurentPolys.CircleComplement Qatlib.Foundations.MixedFidelity.TraceNormRankBound Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Concepts.ProbabilityCore.DistributionAA Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.SchattenDiamond.DiamondNorm Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution Qatlib.Concepts.UnbiasedBases.ThreeBasis.CertifiedPilotCore
open Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.MbqcFlow.FlowDecision Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SignalPrimitive.GridGradient
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.HspRecovery.Reduction.GradientOracle
open Qatlib.Concepts.GradientOracle.FullRange
open Qatlib.Concepts.CircuitImpl.ReflectionCompile Qatlib.Concepts.QftPreparation.LocalQFTImplementation
open Qatlib.Concepts.FourierRecovery.ModularFourier
open Qatlib.Concepts.FourierRecovery.ModularFourier.FourierGradient
open Qatlib.Concepts.FourierRecovery.ModularFourier.GradientOracleRefined

/-!
Strict anchor for Concepts-FOURIER-GRADIENT.

The three goals of the unit (`Concepts-FOURIER-GRADIENT/GEXT1`-`GEXT3`) are pinned
here by their contract statements, and the *actual* construction of this
package's stage is run on concrete data: the width-`k` reliable record of a
general (possibly non-dyadic) real, its error on the grid, the constant offset
it induces in the discrete stationary-phase residual, and the exactness of the
record on a dyadic target.

The previous stage's contracts are reached as well, so a change of the
implementation that weakens a goal breaks this anchor.
-/
set_option autoImplicit false
set_option warningAsError true

namespace Tests.GradientCompletionRegression

open Matrix
open scoped Classical BigOperators ComplexOrder ENNReal

/-- The concrete label phase of the 256-point one-dimensional gradient grid. -/
private noncomputable def labelPhase : GradientGrid 1 256 → ℝ :=
  fun z => ((z 0).val : ℝ) / 256

/-- The concrete frequency of that label phase. -/
private noncomputable def labelFrequency : Fin 1 → ℝ := fun _ => 1 / 256

/-- **The label phase has zero stationary-phase residual.**  The label phase is
exactly the affine part, so the discrete stationary-phase residual vanishes
identically on the grid. -/
private theorem labelPhase_residual (x : GradientGrid 1 256) :
    stationaryPhaseResidual 1 256 labelPhase labelFrequency x = 0 := by
  simp only [stationaryPhaseResidual, labelPhase, labelFrequency, Fin.sum_univ_one]
  ring

/-- **The width-4 record of the zero phase is the zero phase.** -/
example : realRecord 4 (0 : ℝ) = 0 := by
  simp [realRecord, realRecordIndex]

/-- **The width-4 record of the non-dyadic `1/3` is an exact dyadic rational of
width 4.**  The general real encoding of a phase is a finite-bit object. -/
example : ∃ n : ℤ, realRecord 4 ((1 : ℝ) / 3) = (n : ℝ) / (2 : ℝ) ^ 4 :=
  record_is_dyadic 4 ((1 : ℝ) / 3)

/-- **The record index of the non-dyadic `1/3` at width 4 is bounded by the
phase itself.** -/
example : |(realRecordIndex 4 ((1 : ℝ) / 3) : ℝ)| ≤ (1 : ℝ) / 3 * 16 + 1 / 2 := by
  have h := record_index_bound 4 ((1 : ℝ) / 3)
  norm_num [abs_of_nonneg] at h ⊢
  exact h

/-- **The width-4 record of the concrete label phase is accurate to within
`1/32` at every grid point.** -/
example (x : GradientGrid 1 256) :
    |realRecord 4 (labelPhase x) - labelPhase x| ≤ (1 : ℝ) / 32 := by
  have h := realRecord_error 4 (labelPhase x)
  rw [show (1 : ℝ) / (2 : ℝ) ^ (4 + 1) = (1 : ℝ) / 32 by norm_num] at h
  simpa only [abs_sub_comm] using h

/-- **The encoding error is a constant offset in the discrete
stationary-phase residual.**  On the concrete label phase the residual is
identically zero, so the offset *is* the residual of the recorded phase. -/
example (x : GradientGrid 1 256) :
    |stationaryPhaseResidual 1 256 (fun y => realRecord 4 (labelPhase y)) labelFrequency x
        - stationaryPhaseResidual 1 256 labelPhase labelFrequency x| ≤ (1 : ℝ) / 32 := by
  have h := record_stationary_phase_residual_error 1 256 4 labelFrequency labelPhase x
  rw [show (1 : ℝ) / (2 : ℝ) ^ (4 + 1) = (1 : ℝ) / 32 by norm_num] at h
  exact h

/-- **The record is exact on an exactly dyadic target.**  The label phase
`((x 0).val : ℝ)/256` is the dyadic rational `((x 0).val : ℤ)/2⁸` read at width
`8`, so the width-`8` record reproduces it exactly. -/
example (x : GradientGrid 1 256) : realRecord 8 (labelPhase x) = labelPhase x := by
  refine realRecord_eq_of_exact 8 (labelPhase x) ((x 0).val : ℤ) ?_
  simp [labelPhase]
  ring

/-! ### The three contracts of this stage -/

set_option linter.unusedVariables false in
/-- **GEXT1.**  The previous stage's value-access / phase-oracle / operator
error / stationary-phase transport / Born-law contract, together with the
general-real reliable encoding of the phase and its effect on the actual
window. -/
def GEXT1 : Prop :=
  Qatlib.Concepts.SignalPrimitive.GridGradient.stageB_fourier_gradient_gext1_spec ∧
    (∀ (d M k : ℕ) (hM : 0 < M) (g : Fin d → ℝ) (c w B : ℝ) (φ : GradientGrid d M → ℝ)
      (hM2 : 2 ≤ M) (hw : 0 < w) (hB : 0 ≤ B)
      (herror : ∀ x, |stationaryPhaseResidual d M φ g x - (c : ℝ)| ≤ B),
      MeasureProb (gradientReadout d M hM (fun x => realRecord k (φ x)))
        (Finset.univ.filter (fun z => ∀ j : Fin d,
          phaseDistance ((z j).val / (M : ℝ)) (g j) ≤ w))
        ≥ 1 - 16 * (d : ℝ) / ((M : ℝ) * w) - 4 * Real.pi * B
          - 4 * Real.pi / (2 : ℝ) ^ (k + 1)) ∧
    (∀ (d : ℕ) (ε : ℝ) (hε : 0 < ε) (B : ℝ) (hB : 0 ≤ B)
      (g : Fin d → ℝ) (c : ℝ)
      (φ : GradientGrid d (gradientAssemblyM d ε) → ℝ)
      (herror : ∀ x, |stationaryPhaseResidual d (gradientAssemblyM d ε) φ g x - (c : ℝ)| ≤ B)
      (hB4 : 4 * Real.pi * B ≤ ε / 4),
      MeasureProb (gradientReadout d (gradientAssemblyM d ε) (gradientAssemblyM_pos d ε)
          (fun x => realRecord (gradientAssemblyK ε hε) (φ x)))
        (Finset.univ.filter (fun z => ∀ j : Fin d,
          phaseDistance ((z j).val / ((gradientAssemblyM d ε : ℝ))) (g j)
            ≤ gradientAssemblyW ε))
        ≥ 1 - ε) ∧
    (∀ (ε : ℝ) (hε : 0 < ε) (j : ℕ), j < gradientAssemblyK ε hε →
      4 * Real.pi / (2 : ℝ) ^ (j + 1) > ε / 4) ∧
    (∀ (d : ℕ) (ε : ℝ) (hε : 0 < ε),
      2 ≤ gradientAssemblyM_minimal d ε ∧
        16 * (d : ℝ) / ((gradientAssemblyM_minimal d ε : ℝ) * gradientAssemblyW ε) ≤ ε / 2 ∧
        (∀ (M' : ℕ) (hM2 : 2 ≤ M'),
          16 * (d : ℝ) / ((M' : ℝ) * gradientAssemblyW ε) ≤ ε / 2 →
            gradientAssemblyM_minimal d ε ≤ M') ∧
        gradientAssemblyM_minimal d ε ≤ gradientAssemblyM d ε ∧
        gradientAssemblyM d ε - gradientAssemblyM_minimal d ε ≤ 2)

set_option linter.unusedVariables false in
/-- **GEXT2.**  The previous stage's centered-output / estimator / dyadic-chain
contract, together with the constant-offset statement for the encoding error,
the exactness of the record on a dyadic target and the finite-bit nature of
the record. -/
def GEXT2 : Prop :=
  Qatlib.Concepts.SignalPrimitive.GridGradient.stageB_fourier_gradient_gext2_spec ∧
    (∀ (d M k : ℕ) (g : Fin d → ℝ) (φ : GradientGrid d M → ℝ) (x : GradientGrid d M),
      |stationaryPhaseResidual d M (fun y => realRecord k (φ y)) g x
        - stationaryPhaseResidual d M φ g x| ≤ (1 : ℝ) / (2 : ℝ) ^ (k + 1)) ∧
    (∀ (d M k : ℕ) (hM : 0 < M) (g : Fin d → ℝ) (c w B : ℝ) (φ : GradientGrid d M → ℝ)
      (hM2 : 2 ≤ M) (hw : 0 < w) (hB : 0 ≤ B)
      (herror : ∀ x, |stationaryPhaseResidual d M φ g x - (c : ℝ)| ≤ B)
      (hdyadic : ∀ x, GeneralRealRecord k (φ x)),
      MeasureProb (gradientReadout d M hM (fun x => realRecord k (φ x)))
        (Finset.univ.filter (fun z => ∀ j : Fin d,
          phaseDistance ((z j).val / (M : ℝ)) (g j) ≤ w))
        ≥ 1 - 16 * (d : ℝ) / ((M : ℝ) * w) - 4 * Real.pi * B) ∧
    (∀ (k : ℕ) (θ : ℝ), ∃ n : ℤ, realRecord k θ = (n : ℝ) / (2 : ℝ) ^ k) ∧
    (∀ (d : ℕ) (ε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
      (g : Fin d → ℝ) (hg : ∀ j : Fin d, |g j| ≤ 1 / 4)
      (z : GradientGrid d (gradientAssemblyM d ε))
      (hgood : ∀ j : Fin d,
        phaseDistance ((z j).val / ((gradientAssemblyM d ε : ℝ))) (g j)
          ≤ gradientAssemblyW ε),
      ∀ j : Fin d, |gradientEstimate d (gradientAssemblyM d ε) z j - g j| ≤ ε / 4) ∧
    (∀ (k : ℕ),
      abs ((1 : ℝ) / (2 : ℝ) ^ (k + 1) - realRecord k ((1 : ℝ) / (2 : ℝ) ^ (k + 1)))
        = (1 : ℝ) / (2 : ℝ) ^ (k + 1)) ∧
    (∀ (k : ℕ) (m : ℕ),
      abs ((2 * (m : ℝ) + 1) / (2 : ℝ) ^ (k + 1)
        - realRecord k ((2 * (m : ℝ) + 1) / (2 : ℝ) ^ (k + 1)))
        = (1 : ℝ) / (2 : ℝ) ^ (k + 1)) ∧
    Qatlib.Concepts.FourierRecovery.ModularFourier.stageB_fourier_gradient_gext_next2_spec

set_option linter.unusedVariables false in
/-- **GEXT3.**  The previous stage's machine-backend contract, together with the
finite-bit budget of the general-real record. -/
def GEXT3 : Prop :=
  Qatlib.Concepts.SignalPrimitive.GridGradient.stageB_fourier_gradient_gext3_spec ∧
    (∀ (k : ℕ) (θ : ℝ), |(realRecordIndex k θ : ℝ)| ≤ |θ| * (2 : ℝ) ^ k + 1 / 2) ∧
    (∀ (d M Q : ℕ) [NeZero Q] (hM : 0 < M),
      adjointQueryCount (valueComputeKickbackUncomputeWord d M Q)
          + QueryCount (gradientWord d M) = 3 ∧
      adjointGateCount (valueComputeKickbackUncomputeWord d M Q)
          + GateCount (gradientWord d M) = 2 * d + 1) ∧
    Qatlib.Concepts.FourierRecovery.ModularFourier.stageB_fourier_gradient_gext_next3_spec

example : GEXT1 :=
  Qatlib.Concepts.FourierRecovery.ModularFourier.FourierGradient.gext1_endpoint

example : GEXT2 :=
  Qatlib.Concepts.FourierRecovery.ModularFourier.FourierGradient.gext2_endpoint

example : GEXT3 :=
  Qatlib.Concepts.FourierRecovery.ModularFourier.FourierGradient.gext3_endpoint


/-! ## The tight precision of the general-real record

The encoding error of the width-`k` record is not merely bounded: it is
*attained*, at a whole family of targets.  These consumers run the attainment
on concrete widths.

-/

/-- **At width 4, the target `1/32` is missed by exactly `1/32`.**  `1/32` sits
halfway between `0` and `1/16` on the width-4 grid, and the record rounds it up
to `1/16`; the encoding error is exactly the bound. -/
example : abs ((1 : ℝ) / 32 - realRecord 4 ((1 : ℝ) / 32)) = (1 : ℝ) / 32 := by
  have h := realRecord_error_attained 4
  rw [show (1 : ℝ) / (2 : ℝ) ^ (4 + 1) = (1 : ℝ) / 32 by norm_num [pow_succ]] at h
  exact h

/-- **At width 4, the record of `1/32` is `1/16`** — the grid point it is
rounded up to. -/
example : realRecord 4 ((1 : ℝ) / 32) = (1 : ℝ) / 16 := by
  have hidx : realRecordIndex 4 ((1 : ℝ) / 32) = 1 := by
    rw [realRecordIndex]
    rw [show (1 : ℝ) / 32 * (2 : ℝ) ^ 4 = (1 : ℝ) / 2 by ring]
    rw [round_eq_iff]
    constructor <;> norm_num
  simp only [realRecord, hidx]
  norm_num

/-- **Every odd multiple attains the error.**  At width 2, the target `7/8` is
missed by exactly `1/8`: the record rounds `7/2` up to `4`. -/
example :
    abs ((2 * (3 : ℝ) + 1) / (2 : ℝ) ^ (2 + 1)
        - realRecord 2 ((2 * (3 : ℝ) + 1) / (2 : ℝ) ^ (2 + 1))) = (1 : ℝ) / 8 := by
  have h := realRecord_error_attained_family 2 3
  convert h using 1; norm_num

/-- **At width 2, the record of `7/8` is `1`** — the grid point it is rounded
up to, and the error `1/8` is exactly the bound. -/
example : realRecord 2 ((2 * (3 : ℝ) + 1) / (2 : ℝ) ^ (2 + 1)) = 1 := by
  have hidx : realRecordIndex 2 ((2 * (3 : ℝ) + 1) / (2 : ℝ) ^ 3) = 4 := by
    rw [realRecordIndex]
    rw [show (2 * (3 : ℝ) + 1) / (2 : ℝ) ^ 3 * (2 : ℝ) ^ 2
      = (7 : ℝ) / 2 by ring]
    rw [round_eq_iff]
    constructor <;> norm_num
  simp only [realRecord, hidx]
  norm_num

/-! ## The tight parameters of the assembly -/

/-- **The assembled record width is minimal.**  For the concrete accuracy
`ε = 1/8`, the assembled width meets the encoding budget and *every* smaller
width misses it. -/
example :
    4 * Real.pi / (2 : ℝ) ^ (gradientAssemblyK (1 / 8) (by norm_num) + 1) ≤ (1 / 8) / 4 := by
  have h := gradient_parameter_assembly 3 (1 / 8) (by norm_num)
  exact h.2.2.2.2

example (j : ℕ) (hj : j < gradientAssemblyK (1 / 8) (by norm_num)) :
    4 * Real.pi / (2 : ℝ) ^ (j + 1) > (1 / 8) / 4 :=
  gradientAssemblyK_is_minimal (1 / 8) (by norm_num) j hj

/-- **The assembled grid exceeds the least grid by exactly two rows.**  For
`d = 3` and `ε = 1/8` the window budget asks for `M ≥ 128·3/(1/8)² = 24576`,
and the assembly carries two guard rows on top. -/
example : gradientAssemblyM_minimal 3 (1 / 8) = 24576 := by
  norm_num [gradientAssemblyM_minimal]

example : gradientAssemblyM 3 (1 / 8) - gradientAssemblyM_minimal 3 (1 / 8) = 2 := by
  have h := gradientAssemblyM_excess 3 (1 / 8)
  rw [show gradientAssemblyM 3 (1 / 8) = 24578 by
    norm_num [gradientAssemblyM]]
  rw [show gradientAssemblyM_minimal 3 (1 / 8) = 24576 by
    norm_num [gradientAssemblyM_minimal]]

/-- **The least grid is the least one.**  The grid `24575` already fails the
window budget, while `24576` meets it. -/
example : 16 * (3 : ℝ) / ((24576 : ℝ) * gradientAssemblyW (1 / 8)) ≤ (1 / 8) / 2 := by
  have h := gradientAssemblyM_minimal_meets_window 3 (1 / 8) (by norm_num)
  rw [show gradientAssemblyM_minimal 3 (1 / 8) = 24576 by
    norm_num [gradientAssemblyM_minimal]] at h
  exact h

example : ¬(16 * (3 : ℝ) / ((24575 : ℝ) * gradientAssemblyW (1 / 8)) ≤ (1 / 8) / 2) := by
  rw [show gradientAssemblyW (1 / 8) = (1 / 8) / 4 by rfl]
  norm_num

/-! ## The assembled parameter triple

The *assembly* stage puts the source's Theorem 23 window and Theorem 25 readout
into one `(M, w, k)` triple, and the assembled program into one query ledger.

-/

/-- **The assembled parameters meet the three budgets** on a concrete accuracy
`ε = 1/8` and a concrete dimension `d = 3`. -/
private theorem concrete_assembly_budgets :
    0 < gradientAssemblyW (1 / 8) ∧
      gradientAssemblyW (1 / 8) ≤ (1 / 8) / 4 ∧
      2 ≤ gradientAssemblyM 3 (1 / 8) ∧
      16 * (3 : ℝ) / ((gradientAssemblyM 3 (1 / 8) : ℝ) * gradientAssemblyW (1 / 8))
        ≤ (1 / 8) / 2 ∧
      4 * Real.pi / (2 : ℝ) ^ (gradientAssemblyK (1 / 8) (by norm_num) + 1) ≤ (1 / 8) / 4 :=
  gradient_parameter_assembly 3 (1 / 8) (by norm_num)

/-- **The assembled program pays three queries** — two for the bounded
finite-bit value access and one for the readout — independently of the
accuracy. -/
private theorem concrete_assembly_queries :
    adjointQueryCount (valueComputeKickbackUncomputeWord 3 16 5)
        + QueryCount (gradientWord 3 16) = 3 ∧
      adjointGateCount (valueComputeKickbackUncomputeWord 3 16 5)
        + GateCount (gradientWord 3 16) = 2 * 3 + 1 := by
  obtain ⟨h1, h2⟩ := gradient_assembly_ledger 3 16 5 (by norm_num)
  exact ⟨h1, h2⟩

/-! ## The known-basis set-up of the character register

The source's full-range program starts from the *known* computational-basis
character index; the set-up is charged here, together with the degenerate
branch in which the index coincides with the register origin.

-/

/-- **On a concrete character register the set-up is one elementary gate that
moves the register onto the known character index, and it costs no query.** -/
example :
    QueryCount (knownBasisSetUpWord 3 2) = 0 ∧
      GateCount (knownBasisSetUpWord 3 2) = 1 ∧
      Run (1 : Matrix (ZMod (2 ^ (3 + 2))) (ZMod (2 ^ (3 + 2))) ℂ)
          (knownBasisSetUpWord 3 2) (Qatlib.Foundations.PureStateMath.Ket 0)
        = Qatlib.Foundations.PureStateMath.Ket (fullRangeCharacterIndex 3 2) := by
  obtain ⟨hunit, hq, hg⟩ := knownBasisSetUpWord_isUnitary 3 2
  have hone : knownBasisSetUpGates 3 2 = 1 := by
    unfold knownBasisSetUpGates
    split <;> omega
  refine ⟨hq, ?_, ?_⟩
  · rw [hg, hone]
  · exact knownBasisSetUpWord_maps_origin 3 2 (by omega)

/-- **In the degenerate case `k = 0` the known character index *is* the
register origin, and the set-up is the empty word.** -/
example : knownBasisSetUpWord 3 0 = [] ∧
    fullRangeCharacterIndex 3 0 = 0 ∧
    knownBasisSetUpGates 3 0 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [knownBasisSetUpWord]
  · exact (fullRangeCharacterIndex_eq_zero_iff 3 0 (by omega)).2 rfl
  · simp [knownBasisSetUpGates]

/-! ## The finite gate ledger of the fixed Fourier part -/

/-- **The four-qubit Fourier transform costs four Hadamards, six controlled
phases and two swaps — twelve elementary gates in total.**  This is a *finite
gate* count, not the macro proxy of the frozen `GateCount`. -/
example : (localQFT 4).length = 12 ∧
    (localQFT 4).countP (fun g => match g with | .h _ => true | _ => false) = 4 ∧
    (localQFT 4).countP (fun g => match g with | .cp _ _ _ _ => true | _ => false) = 6 ∧
    (localQFT 4).countP (fun g => match g with | .swap _ _ => true | _ => false) = 2 := by
  obtain ⟨hH, hCp, hSwap, hlen⟩ := localQFT_elementary_gate_count 4
  refine ⟨?_, hH, hCp, hSwap⟩
  rw [hlen]
  norm_num [qftElementaryGates]

/-- **The qubit and bit ledgers decompose into the grid registers and the
character register.**  On a concrete `d = 3`, `M = 16`, `K = 4`, `k = 2` the
readout uses `3·4 + 6 = 18` qubits and `K + k = 6` label bits. -/
example : readoutSpaceBits 3 16 4 2 = 18 ∧
    readoutIntegerBits 4 2 = 6 ∧
    readoutSpaceBits 3 16 4 2
      = gridRegisterQubits 3 16 + charRegisterQubits 4 2 := by
  obtain ⟨h1, h2⟩ := readoutSpaceBits_decomposition 3 16 4 2
  refine ⟨?_, ?_, h1⟩
  · norm_num [readoutSpaceBits, gridRegisterQubits, charRegisterQubits]
  · norm_num [readoutIntegerBits, charRegisterQubits]

/-- **The centered output is a signed fixed-point value of the label's width.**
On a grid of size `2^3` the scaled centered output is at most `2^2` in
absolute value, so the integer fits in three bits plus a sign. -/
example : |(2 : ℝ) ^ 3 * centeredGridOutput 8 (⟨5, by omega⟩ : Fin 8)| ≤ (2 : ℝ) ^ (3 - 1) := by
  exact centered_output_scaled_bound 3 (⟨5, by omega⟩)

/-! ## The two consumers -/

/-- **The concrete readout label** of the one-dimensional 256-point grid: the
label `1`, whose decoded frequency is `1/256`. -/
private def concreteLabel : GradientGrid 1 256 := fun _ => ⟨1, by omega⟩

/-- **The parameter-estimation consumer certifies the true coordinate inside
the decoded interval.**  On the one-dimensional 256-point grid the readout label
`1` decodes to the frequency `1/256`, and the certified interval contains it. -/
example :
    (parameterInterval 256 (1 / 8) concreteLabel 0).1 ≤ 1 / 256 ∧
      1 / 256 ≤ (parameterInterval 256 (1 / 8) concreteLabel 0).2 := by
  have h := parameter_estimation_certified 1 256 (by omega) (fun _ => 1 / 256) (1 / 8)
    (fun _ => by norm_num) (by norm_num) concreteLabel
    (fun _ => by norm_num [phaseDistance, concreteLabel]) 0
  exact h

set_option linter.unusedVariables false in
/-- **The optimization consumer reads the certified estimate as a descent
direction.**  On the one-dimensional instance the estimate is exact, so the
correlation with the true gradient is the full norm squared. -/
private theorem concrete_descent_direction :
    (∑ j : Fin 1, ((1 : ℝ) / 8) * ((1 : ℝ) / 8)) - (∑ j : Fin 1, ((1 : ℝ) / 8) ^ 2)
    ≥ -((1 : ℝ) / 8) * ∑ j : Fin 1, |((1 : ℝ) / 8)| :=
  estimated_gradient_descent_direction 1 (fun _ => 1 / 8) (fun _ => 1 / 8) (1 / 8)
    (fun _ => by norm_num)

set_option linter.unusedVariables false in
/-- **The descent direction is strict when the window is small enough.** -/
private theorem concrete_descent_direction_strict :
    (0 : ℝ) < ∑ j : Fin 1, ((1 : ℝ) / 8) * ((1 : ℝ) / 8) :=
  estimated_gradient_descent_direction_strict 1 (fun _ => 1 / 8) (fun _ => 1 / 8)
    (1 / 16) (fun _ => by norm_num) (by norm_num)

/-! ## The probabilistic headline and the non-smooth floor -/

/-- **The headline grid is tight.**  On `d = 3`, `ε = δ = 1/8` the least grid
that certifies the window is `gradientHeadlineM 3 (1/8) (1/8)`, and it does
meet the budget. -/
example : 2 ≤ gradientHeadlineM 3 (1 / 8) (1 / 8) ∧
    16 * 3 / ((gradientHeadlineM 3 (1 / 8) (1 / 8) : ℝ) * (1 / 8)) ≤ 1 / 8 := by
  obtain ⟨h1, h2, _⟩ := gradientHeadlineM_is_least 3 (1 / 8) (1 / 8)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h1, h2⟩

/-- **The non-smooth floor is resource independent.**  Whatever grid, window and
record width are used, the certificate cannot exceed `1 - 4πB`. -/
example : 1 - gradientReadoutLoss 3 256 4 (1 / 100) (1 / 8) ≤ 1 - 4 * Real.pi * (1 / 100) := by
  exact gradient_nonsmooth_ceiling 3 256 4 (by omega) (1 / 100) (1 / 8) (by norm_num)

/-- **The confidence–accuracy trade-off is the `1/√M` floor.** -/
example : 16 * 3 / ((256 : ℝ) * (3 / 2)) ≤ 1 / 8 := by
  have h := gradient_confidence_accuracy_floor 3 256 (by omega) (1 / 8) (3 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  linarith

end Tests.GradientCompletionRegression
