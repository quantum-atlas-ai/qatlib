/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.AdaptiveCP.BranchTrace.QuantumChannel
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument
public import Qatlib.Concepts.HspRecovery.Reduction.FourierEffectiveRecoveryDefs
public import Qatlib.Concepts.HspRecovery.Reduction.PhaseReadoutSynthesisDefs
public import Qatlib.Concepts.HspRecovery.Reduction.ReductionDefs
public import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedCircuit
public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.SchattenDiamond.DiamondNorm.FiniteDiamondNorm
public import Qatlib.Concepts.CopyEvolution.Discriminate.CopyExponentialPrecision
public import Qatlib.Concepts.FourierRecovery.ModularFourier.ModularFourierBounds
public import Qatlib.Concepts.WalkSearch.FrameSpectral.SpectralExecutionContinuation
public import Qatlib.Concepts.RandCompile.ChannelBudget.InstrumentPerturbationPostselection
public import QatlibTests.ModularFourierCoreRegression
public import QatlibTests.FourierReductionCoreRegression

@[expose] public section

open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.BlockEncoding
open QatlibTests.ModularFourierCoreRegression.ConceptsP2Fourier002
open QatlibTests.ModularFourierCoreRegression
open QatlibTests.FourierReductionCoreRegression.Qatlib.Tests.SpectralEstimationAndWalkRegression
open QatlibTests.FourierReductionCoreRegression
open Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.HspRecovery.SieveLaw Qatlib.Concepts.QftPreparation.LocalQFTImplementation Qatlib.Concepts.QuantumGibbs.FormAlgebra Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.WalkSearch.TwoLevelLower Qatlib.Concepts.WalshMoment.Forrelation Qatlib.Concepts.BlockEncoding.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.BlockEncoding.StateBlockEncoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.AdversaryBounds.AdvDuality.BranchTrace
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.HspRecovery.KitaevReadout
open Qatlib.Concepts.MbqcFlow.FlowDecision Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralFilter.ZeroPhaseFilter
open Qatlib.Concepts.UniformBqp.FiniteGateWord Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.WalkSearch.FrameSpectral
open Qatlib.Concepts.WalkSearch.MnrsAmplify
open Qatlib.Concepts.WalkSearch.ProjectorCS
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.BlockEncoding.LCU Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.WalkSearch.TwoLevelLower
open Qatlib.Concepts.HspRecovery.SieveLaw
open Qatlib.Concepts.FourierRecovery.ModularFourier

/-!
# Strict construction consumers for the phase-reduction and spectral constructions

This module exercises the construction delivered by this package on *concrete*
instances: real phases off both grids, a two-resolution record, a degenerate
eigenspace, a fixed local-gate budget, an integer oracle budget, and the
payable ledger of the two-resolution word.

It also re-exports the counterexample to the local phase-word/classifier
synthesis claim, so that the refutation is checked in the strict test.
-/

set_option autoImplicit false

namespace Qatlib.Tests.SpectralEstimationAndWalk

open Matrix
open scoped Classical BigOperators ComplexOrder Matrix.Norms.L2Operator

/-! ## The public phase circle is a metric -/

/-- The period-one distance satisfies the triangle inequality on concrete
phases that straddle the branch cut. -/
theorem dev_phaseDistance_tri_concrete :
    phaseDistance (1 / 10) (9 / 10) ≤ phaseDistance (1 / 10) (0) + phaseDistance 0 (9 / 10) := by
  exact phaseDistance_tri (1 / 10) 0 (9 / 10)

/-- The period-one distance is symmetric and vanishes on the diagonal. -/
theorem dev_phaseDistance_basics :
    phaseDistance (3 / 7) (5 / 7) = phaseDistance (5 / 7) (3 / 7) ∧
      phaseDistance (3 / 7) (3 / 7) = 0 := by
  exact ⟨phaseDistance_symm _ _, phaseDistance_self _⟩

/-! ## The multi-resolution consistency test and the adaptive decoder -/

/-- On the joint window event the coarse label licenses the fine label, for a
phase that lies on neither grid. -/
theorem dev_decoder_succeeds_offgrid :
    ∀ (x : Fin 4) (y : Fin 8) (φ : ℝ),
      phaseDistance φ (Qatlib.Concepts.HspRecovery.ReductionCore.labelPosition 4 x) ≤ 1 / 4 →
        phaseDistance φ (Qatlib.Concepts.HspRecovery.ReductionCore.labelPosition 8 y) ≤ 1 / 8 →
          Qatlib.Concepts.HspRecovery.ReductionCore.recordDecode 4 8 x y = some y := by
  intro x y φ hx hy
  exact recordDecode_of_window 4 8 (by omega) (by omega) x y φ hx hy

/-- A decoder failure is a certificate: the pair is *not* jointly inside the
two windows. -/
theorem dev_decoder_failure_certifies :
    ∀ (x : Fin 4) (y : Fin 8) (φ : ℝ),
      Qatlib.Concepts.HspRecovery.ReductionCore.recordDecode 4 8 x y = none →
        ¬ (phaseDistance φ (Qatlib.Concepts.HspRecovery.ReductionCore.labelPosition 4 x) ≤ 1 / 4 ∧
            phaseDistance φ (Qatlib.Concepts.HspRecovery.ReductionCore.labelPosition 8 y) ≤ 1 / 8) := by
  intro x y φ hfail
  exact recordDecode_failure_certifies 4 8 (by omega) (by omega) x y φ hfail

/-! ## The two-resolution record: conditional tail and ledger -/

/-- The scalar eigenstate at a phase that is on neither grid. -/
noncomputable def scalarEigen (φ : ℝ) : Matrix Unit Unit ℂ :=
  Matrix.of fun _ _ => Complex.exp (2 * Real.pi * Complex.I * φ)

/-- The constant state on the one-element register. -/
def unitState : QState Unit := fun _ => 1

/-- **Conditional high-confidence tail.**  Conditioned on the coarse record
landing in its own window, the fine record lands in its own window with
probability at least `8/π²`. -/
theorem dev_conditional_tail :
    MeasureProb (Qatlib.Concepts.HspRecovery.ReductionCore.recordRun 4 8 (by omega) (by omega) (scalarEigen (1 / 3)) unitState)
        (Qatlib.Concepts.HspRecovery.ReductionCore.recordEvent 4 8 (Qatlib.Concepts.HspRecovery.ReductionCore.phaseWindow 4 (1 / 3)) Finset.univ) * (8 / Real.pi^2)
      ≤ MeasureProb (Qatlib.Concepts.HspRecovery.ReductionCore.recordRun 4 8 (by omega) (by omega) (scalarEigen (1 / 3)) unitState)
        (Qatlib.Concepts.HspRecovery.ReductionCore.recordEvent 4 8 (Qatlib.Concepts.HspRecovery.ReductionCore.phaseWindow 4 (1 / 3)) (Qatlib.Concepts.HspRecovery.ReductionCore.phaseWindow 8 (1 / 3))) := by
  refine recordRun_joint_window_conditional 4 8 (by omega) (by omega)
    (scalarEigen (1 / 3)) unitState (1 / 3) ?_ ?_
  · funext x
    simp [scalarEigen, unitState, ApplyGate, Matrix.mulVec, Matrix.of_apply]
  · simp [unitState, Normalized]

/-- The effective-parameter ledger of the two-resolution word is the word's own
ledger. -/
theorem dev_effective_ledger :
    Qatlib.Concepts.HspRecovery.ReductionCore.recordEffectiveQueries 4 8 = 3 + 7 ∧ Qatlib.Concepts.HspRecovery.ReductionCore.recordEffectiveGates 4 8 = 2 * 3 + 2 * 7 + 4 := by
  refine ⟨recordEffectiveQueries_eq (I := Unit) 4 8 (by omega) (by omega),
    recordEffectiveGates_eq (I := Unit) 4 8 (by omega) (by omega)⟩

/-- The certified radius of the pair is the finer tolerance, and the certified
confidence is the product of the two single-resolution bounds. -/
theorem dev_effective_radius_and_confidence :
    Qatlib.Concepts.HspRecovery.ReductionCore.recordEffectiveRadius (1 / 4) (1 / 8) = min (1 / 4) (1 / 8) ∧
      Qatlib.Concepts.HspRecovery.ReductionCore.recordEffectiveConfidence = (8 / Real.pi^2)^2 := by
  exact ⟨recordEffective_radius _ _, recordEffectiveConfidence_eq⟩

/-- A two-resolution readout is not a cheaper or a more confident way to
certify a radius than a single fine record. -/
theorem dev_effective_dominated :
    (8 - 1) ≤ Qatlib.Concepts.HspRecovery.ReductionCore.recordEffectiveQueries 4 8 ∧ Qatlib.Concepts.HspRecovery.ReductionCore.recordEffectiveConfidence ≤ 8 / Real.pi^2 := by
  have h := recordEffective_dominated_by_fine_record (I := Unit) 4 8 (by omega) (by omega)
  exact ⟨h.1, h.2.1⟩

/-! ## The paid oracle budget and the real quantization -/

/-- The power-two oracle word is paid: `2^j` queries of the original oracle and
no free macro gate. -/
theorem dev_paid_oracle_power :
    adjointQueryCount (Qatlib.Concepts.HspRecovery.ReductionCore.powerTwoOracleWord (H := Unit) 2) = 4 ∧
      adjointGateCount (Qatlib.Concepts.HspRecovery.ReductionCore.powerTwoOracleWord (H := Unit) 2) = 0 := by
  exact powerTwoOracleWord_costs (H := Unit) 2

/-- The paid expansion evaluates to the iterated product of the original
oracle. -/
theorem dev_paid_oracle_power_eval :
    evaluate (scalarEigen (1 / 3)) (Qatlib.Concepts.HspRecovery.ReductionCore.powerTwoOracleWord (H := Unit) 2)
      = Qatlib.Concepts.HspRecovery.ReductionCore.oraclePowerIterate (scalarEigen (1 / 3)) 4 :=
  powerTwoOracleWord_eval (scalarEigen (1 / 3)) 2

/-- A zero-query word is independent of the oracle. -/
theorem dev_zero_query_word_independent :
    ∀ (word : List (AdjointStep Unit)) (U V : Matrix Unit Unit ℂ),
      adjointQueryCount word = 0 → evaluate U word = evaluate V word :=
  zeroQueryWordOracleIndependent Unit

/-- The general real quantization: every real admits a dyadic code within the
tolerance, with the explicit integer numerator ledger. -/
theorem dev_real_quantization :
    ∀ (x : ℝ) (eps : ℝ), 0 < eps →
      ∃ (r : ℕ) (c : ℤ),
        |x - Qatlib.Concepts.HspRecovery.ReductionCore.dyadicDecode c r| ≤ eps ∧
          ((2 ^ r : ℝ) ≥ 1 / eps) ∧
          c = Qatlib.Concepts.HspRecovery.ReductionCore.dyadicCode x r ∧
          ((c.natAbs : ℝ) ≤ (|x| + 1) * (2 ^ r : ℝ)) :=
  hasGeneralRealQuantization

/-- A concrete dyadic code of `1/3` at tolerance `1/16`. -/
theorem dev_real_quantization_concrete :
    ∃ (r : ℕ) (c : ℤ),
      |1 / 3 - Qatlib.Concepts.HspRecovery.ReductionCore.dyadicDecode c r| ≤ 1 / 16 ∧
        ((2 ^ r : ℝ) ≥ 1 / (1 / 16)) ∧
        c = Qatlib.Concepts.HspRecovery.ReductionCore.dyadicCode (1 / 3) r ∧
        ((c.natAbs : ℝ) ≤ (|1 / 3| + 1) * (2 ^ r : ℝ)) := by
  obtain ⟨r, c, h1, h2, h3, h4⟩ := hasGeneralRealQuantization (1 / 3) (1 / 16) (by norm_num)
  exact ⟨r, c, h1, h2, h3, h4⟩

/-- The local phase-word/classifier synthesis claim is refuted; the fixed
counterexample exhibits the minimal empty-register witness. -/
theorem dev_local_synthesis_refuted :
    ¬ Qatlib.Concepts.HspRecovery.ReductionCore.HasLocalPhaseWordClassifierSynthesis :=
  Qatlib.Tests.SpectralEstimationAndWalkRegression.not_local_classifier_synthesis

/-! ## The propositions of the eight spectral obligations -/

/-- The busy-spectrum endpoint with the paid row access. -/
theorem dev_spectral_g6 : coreSpectralClause6Prop := coreSpectralClause6_endpoint

/-- The baseline endpoints of the remaining seven spectral obligations. -/
theorem dev_spectral_baselines :
    coreSpectralClause32Prop ∧ coreSpectralClause33Prop ∧ coreSpectralTunableQueryProp ∧
      coreSpectralOptimizedTunableProp ∧ coreSpectralClause36Prop ∧ coreSpectralClause37Prop ∧
      coreSpectralClause39Prop :=
  ⟨coreSpectralClause32_endpoint, coreSpectralClause33_endpoint, coreSpectralTunableQuery_endpoint,
    coreSpectralOptimizedTunable_endpoint, coreSpectralClause36_endpoint, coreSpectralClause37_endpoint,
    coreSpectralClause39_endpoint⟩

/-! ## The strengthened residuals, consumed by the strict anchor -/

/-- **The schedule residual.**  The realised cost ledger of the frozen phase-search
program is a function of the program parameters `(M, k, t)` alone: the schedule is
chosen without reading the true marked mass, which enters only the bound. -/
theorem dev_spectral_schedule_residual : Clause32ScheduleResidual :=
  coreSpectralClause32_endpoint.2

/-- **The boundary residual.**  At the lower edge offset of a band the classifier
decides — the phase is inside the band — and the tie case is excluded by hypothesis,
so the label of that phase is not left undetermined. -/
theorem dev_spectral_boundary_residual : TunableQueryClassifierResidual :=
  coreSpectralTunableQuery_endpoint.2


/-! ## The `k`-fold coherent filtering of the half-grid sine-envelope -/

/-- The two-level unitary of the strict consumer: the identity on the target
eigenvector and the phase `-1` on the far eigenvector. -/
noncomputable def twoLevelUnitary : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = j then (if i = 0 then (1 : ℂ) else (-1 : ℂ)) else 0

/-- The two-level phases of the strict consumer: the target phase is `0` and the
far phase is `1/2`, so the circular gap is `1/2` and the far-label condition
`M·η ≥ 1` holds with equality for the half-grid `M = 2`. -/
noncomputable def twoLevelPhase : Fin 2 → ℝ := fun j => if j = 0 then 0 else 1 / 2

/-- The two-level coefficients of the strict consumer: equal weight on the target
and on the far phase, so the target mass is `1/2`. -/
noncomputable def equalPhaseWeight : Fin 2 → ℂ := fun _ => (1 / Real.sqrt 2 : ℂ)

/-- The two-level unitary of the strict consumer is unitary. -/
theorem two_level_unitary : twoLevelUnitary ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twoLevelUnitary, Matrix.of_apply, Matrix.mul_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The two-level unitary acts on the two computational basis vectors by the
identity and by the phase `-1`. -/
theorem two_level_action :
    twoLevelUnitary *ᵥ Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2) = Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2) ∧
      twoLevelUnitary *ᵥ Qatlib.Foundations.PureStateMath.Ket (1 : Fin 2) = -Qatlib.Foundations.PureStateMath.Ket (1 : Fin 2) := by
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [twoLevelUnitary, Qatlib.Foundations.PureStateMath.Ket, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The two-level unitary acts on the computational basis by the phases of the
strict consumer. -/
theorem two_level_eigen :
    ∀ j : Fin 2,
      twoLevelUnitary *ᵥ Qatlib.Foundations.PureStateMath.Ket j =
        Complex.exp (2 * Real.pi * Complex.I * (twoLevelPhase j : ℂ)) • Qatlib.Foundations.PureStateMath.Ket j := by
  intro j
  have hj : j.val = 0 ∨ j.val = 1 := by omega
  rcases hj with h | h
  · have hj' : j = (0 : Fin 2) := Fin.ext h
    subst hj'
    rw [two_level_action.1]
    have h0 : twoLevelPhase (0 : Fin 2) = 0 := by simp [twoLevelPhase]
    rw [h0]
    simp [Complex.exp_zero]
  · have hj' : j = (1 : Fin 2) := Fin.ext h
    subst hj'
    rw [two_level_action.2]
    have h1 : twoLevelPhase (1 : Fin 2) = 1 / 2 := by simp [twoLevelPhase]
    rw [h1]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) = (-1 : ℂ) := by
      have hp : 2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I := by
        push_cast
        ring
      rw [hp, Complex.exp_pi_mul_I]
    rw [hexp]
    simp

/-- The two-level coefficients of the strict consumer are normalized. -/
theorem two_level_coeff : (∑ j : Fin 2, ‖equalPhaseWeight j‖ ^ 2) = 1 := by
  norm_num [equalPhaseWeight]

/-- The two-level eigenfamily of the strict consumer is orthonormal. -/
theorem two_level_orthonormal :
    ∀ j l : Fin 2,
      Qatlib.Foundations.PureStateMath.Inner (Qatlib.Foundations.PureStateMath.Ket j) (Qatlib.Foundations.PureStateMath.Ket l) = if j = l then 1 else 0 :=
  fun j l => inner_ket_ket j l

/-- The strict consumer of the coherent-filtering residual on the concrete two-level
spectrum:
the leakage out of the zero-phase target is bounded by the geometric factor
`(√10/(M²η²))^k` against the untouched mass `√(1−a)`, the two-sided
sign-determination error is at most twice that, the zero-phase sector is
attenuated by one common factor, and the same word carries the forward and the
inverse access ledger. -/
theorem two_level_filter :
    Clause33CoherentFilterResidual := coreSpectralClause33_endpoint.2

/-- **The concrete hypotheses of the coherent-filtering residual on the two-level
instance.**
The target phase is `0`, the far phase is `1/2`, the half-grid is `M = 2` and the
circular gap is `η = 1/2`, so the far-label condition `M·η ≥ 1` holds. -/
theorem two_level_filter_hypotheses :
    (∀ j ∈ ({0} : Finset (Fin 2)), phaseDistance (twoLevelPhase j) 0 = 0) ∧
      (∀ j, j ∉ ({0} : Finset (Fin 2)) → (1 / 2 : ℝ) ≤ phaseDistance (twoLevelPhase j) 0) := by
  refine ⟨?_, ?_⟩
  · intro j hj
    have hj' : j = (0 : Fin 2) := by simpa using hj
    subst hj'
    have h0 : twoLevelPhase (0 : Fin 2) = 0 := by simp [twoLevelPhase]
    rw [h0]
    simp only [phaseDistance]
    norm_num
  · intro j hj
    have hj' : j ≠ (0 : Fin 2) := by simpa using hj
    have hjv : j.val = 0 ∨ j.val = 1 := by omega
    rcases hjv with h | h
    · have : j = (0 : Fin 2) := Fin.ext h
      exact absurd this hj'
    · have hj'' : j = (1 : Fin 2) := Fin.ext h
      subst hj''
      have h1 : twoLevelPhase (1 : Fin 2) = 1 / 2 := by simp [twoLevelPhase]
      rw [h1]
      simp only [phaseDistance]
      norm_num

/-- **The concrete leakage bound of the coherent-filtering residual.**  On the two-level
instance (target phase `0`, far phase `1/2`, half-grid `M = 2`, gap `η = 1/2`,
`k = 2` passes) the leakage of the filtered state out of the zero-phase target
is at most `(√10/(M²η²))^k √(1−a)`. -/
theorem two_level_filter_leakage :
    ‖toEuclidean_fromVec (clause33Leakage 2 2 (by omega) (fun j => Qatlib.Foundations.PureStateMath.Ket j) equalPhaseWeight
        twoLevelPhase ({0} : Finset (Fin 2)))‖
      ≤ clause33Contraction 2 (1 / 2) ^ 2 *
        Real.sqrt (1 - (∑ j ∈ ({0} : Finset (Fin 2)), ‖equalPhaseWeight j‖ ^ 2)) := by
  have h := two_level_filter (I := Fin 2) (J := Fin 2) twoLevelUnitary 2 2 (by omega)
    (fun j => Qatlib.Foundations.PureStateMath.Ket j) equalPhaseWeight twoLevelPhase ({0} : Finset (Fin 2)) (1 / 2)
    two_level_unitary (by norm_num) (by norm_num) _root_.Qatlib.Tests.SpectralEstimationAndWalk.two_level_orthonormal
    two_level_coeff two_level_eigen
    two_level_filter_hypotheses.1 two_level_filter_hypotheses.2
  exact h.2.2.1

/-- **The concrete two-sided error of the coherent-filtering residual.**  The distance between
the filtered state and its perfectly sign-determined counterpart is at most
`2 (√10/(M²η²))^k √(1−a)`. -/
theorem two_level_filter_two_sided :
    ‖toEuclidean_fromVec (clause33FilteredState 2 2 (by omega) (fun j => Qatlib.Foundations.PureStateMath.Ket j) equalPhaseWeight
        twoLevelPhase - clause33ReflectedState 2 2 (by omega) (fun j => Qatlib.Foundations.PureStateMath.Ket j) equalPhaseWeight
        twoLevelPhase ({0} : Finset (Fin 2)))‖
      ≤ 2 * clause33Contraction 2 (1 / 2) ^ 2 *
        Real.sqrt (1 - (∑ j ∈ ({0} : Finset (Fin 2)), ‖equalPhaseWeight j‖ ^ 2)) := by
  have h := two_level_filter (I := Fin 2) (J := Fin 2) twoLevelUnitary 2 2 (by omega)
    (fun j => Qatlib.Foundations.PureStateMath.Ket j) equalPhaseWeight twoLevelPhase ({0} : Finset (Fin 2)) (1 / 2)
    two_level_unitary (by norm_num) (by norm_num) _root_.Qatlib.Tests.SpectralEstimationAndWalk.two_level_orthonormal
    two_level_coeff two_level_eigen
    two_level_filter_hypotheses.1 two_level_filter_hypotheses.2
  exact h.2.2.2.1

/-- **The measured access cost of the forward and inverse words.**  The `k`-fold forward and the
`k`-fold inverse word of the same half-grid filter cost `k(M−1)` queries and
`k(2(M−1)+2)` gates each: the inverse access is free of extra charge. -/
theorem two_level_filter_ledger :
    adjointQueryCount (clause33ForwardWord (I := Fin 2) 2 2 (by omega)) = 2 * (2 - 1) ∧
      adjointGateCount (clause33ForwardWord (I := Fin 2) 2 2 (by omega)) = 2 * (2 * (2 - 1) + 2) ∧
      adjointQueryCount (clause33InverseWord (I := Fin 2) 2 2 (by omega)) = 2 * (2 - 1) ∧
      adjointGateCount (clause33InverseWord (I := Fin 2) 2 2 (by omega)) = 2 * (2 * (2 - 1) + 2) := by
  have h := two_level_filter (I := Fin 2) (J := Fin 2) twoLevelUnitary 2 2 (by omega)
    (fun j => Qatlib.Foundations.PureStateMath.Ket j) equalPhaseWeight twoLevelPhase ({0} : Finset (Fin 2)) (1 / 2)
    two_level_unitary (by norm_num) (by norm_num) _root_.Qatlib.Tests.SpectralEstimationAndWalk.two_level_orthonormal
    two_level_coeff two_level_eigen
    two_level_filter_hypotheses.1 two_level_filter_hypotheses.2
  exact ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

/-- **The empty-target branch of the coherent-filtering residual.**  With an empty zero-phase
target the target sector is empty. -/
theorem finite_filter_empty_target :
    clause33TargetPart 2 2 (by omega) (fun j => Qatlib.Foundations.PureStateMath.Ket j) equalPhaseWeight twoLevelPhase
        (∅ : Finset (Fin 2)) = 0 := by
  funext i
  simp [clause33TargetPart, clause33TargetCoeff]


/-! ## The diamond bound with an arbitrary reference and the post-selection -/

/-- The branch maps of the two-outcome instrument: outcome `0` keeps the
state, outcome `1` is the failure/timeout branch and discards it. -/
noncomputable def keepOrDiscardBranch (j : Fin 2) : Operator 2 →ₗ[ℂ] Operator 2 :=
  if j = 0 then LinearMap.id else 0

/-- The two-outcome instrument of the strict consumer: outcome `0` keeps the
state, outcome `1` is the failure/timeout branch and discards it.  The two
branches jointly preserve the trace, so this is a genuine finite instrument. -/
noncomputable def keepOrDiscardInstrument : Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument (Fin 2) 2 2 :=
  Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofBranches keepOrDiscardBranch
    (fun j => by
      by_cases hj : j = 0
      · subst hj
        intro r A hA
        have hA' : Qatlib.Concepts.AdaptiveCP.BranchTrace.ChannelAmplification (LinearMap.id : Operator 2 →ₗ[ℂ] Operator 2) r A = A := by
          funext x y
          rfl
        rw [show keepOrDiscardBranch 0 = (LinearMap.id : Operator 2 →ₗ[ℂ] Operator 2) by rfl, hA']
        exact hA
      · intro r A hA
        have hA' : Qatlib.Concepts.AdaptiveCP.BranchTrace.ChannelAmplification (0 : Operator 2 →ₗ[ℂ] Operator 2) r A = 0 := by
          funext x y
          rfl
        rw [show keepOrDiscardBranch j = 0 by simp [keepOrDiscardBranch, hj], hA']
        exact Matrix.PosSemidef.zero)
    (fun A => by
      have hsum : (∑ j, keepOrDiscardBranch j A) = A := by
        simp [keepOrDiscardBranch]
      rw [hsum])

/-- The normalized two-level joint input of the strict consumer. -/
noncomputable def idealJointInput : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ :=
  (1 / 2 : ℂ) • (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ)

/-- The perturbed two-level joint input: the same trace, with one sixteenth of
the mass moved from the first level to the second. -/
noncomputable def perturbedJointInput : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ :=
  Matrix.diagonal (fun x => if x.1 = 0 then (7 / 16 : ℂ) else (9 / 16 : ℂ))


/-- The strict consumer's ideal joint input is positive semidefinite. -/
theorem ideal_joint_input_psd : idealJointInput.PosSemidef := by
  have h : (idealJointInput).PosSemidef := by
    rw [idealJointInput]
    exact Matrix.PosSemidef.smul Matrix.PosSemidef.one
      (Complex.nonneg_iff.mpr ⟨by norm_num, by simp⟩)
  exact h

/-- The strict consumer's perturbed joint input is positive semidefinite. -/
theorem perturbed_joint_input_psd : perturbedJointInput.PosSemidef := by
  rw [perturbedJointInput, Matrix.posSemidef_diagonal_iff]
  intro x
  by_cases h : x.1 = 0
  · simp only [ite_eq_left h]
    exact Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩
  · simp only [ite_eq_right h]
    exact Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩

/-- The strict consumer's ideal joint input has trace one. -/
theorem keep_or_discard_trace_rho : (Matrix.trace idealJointInput).re = 1 := by
  simp [idealJointInput]

/-- The strict consumer's perturbed joint input has the same trace. -/
theorem keep_or_discard_trace_tau : (Matrix.trace perturbedJointInput).re = 1 := by
  simp [perturbedJointInput, Matrix.trace_diagonal, Fintype.sum_prod_type]
  norm_num

/-- The strict consumer of the diamond-stability residual on the concrete two-outcome
instrument: the diamond bound with an arbitrary reference, the `O(ε/p)`
post-selection bound and the retained failure branch. -/
theorem two_level_instrument :
    Clause36DiamondStabilityResidual := coreSpectralClause36_endpoint.2

set_option backward.isDefEq.respectTransparency false in
/-- **The concrete success branch of the diamond-stability residual.**  On the deterministic
two-outcome instrument the success branch is the identity on the measured
factor, so the ideal success mass is the whole input trace, `1`. -/
theorem keep_or_discard_success_mass :
    (Matrix.trace (Qatlib.Concepts.AdaptiveCP.BranchTrace.tensorLeft (selectiveMap keepOrDiscardInstrument ({0} : Finset (Fin 2)))
      idealJointInput)).re = 1 := by
  have hsel : selectiveMap keepOrDiscardInstrument ({0} : Finset (Fin 2))
      = (LinearMap.id : Operator 2 →ₗ[ℂ] Operator 2) := by
    have : (∑ o ∈ ({0} : Finset (Fin 2)), keepOrDiscardInstrument.branch o)
        = keepOrDiscardInstrument.branch 0 := by
      simp
    rw [selectiveMap, this]
    rfl
  rw [hsel]
  have htl : Qatlib.Concepts.AdaptiveCP.BranchTrace.tensorLeft (LinearMap.id : Operator 2 →ₗ[ℂ] Operator 2) idealJointInput = idealJointInput := by
    funext x y
    simp [Qatlib.Concepts.AdaptiveCP.BranchTrace.tensorLeft, idealJointInput]
  rw [htl]
  simp [idealJointInput]

/-- **The concrete failure branch of the diamond-stability residual.**  On the deterministic
two-outcome instrument the failure branch discards the state, so its mass is
zero and it is retained as a separate branch with its own budget. -/
theorem keep_or_discard_failure_mass :
    (Matrix.trace (Qatlib.Concepts.AdaptiveCP.BranchTrace.tensorLeft (selectiveMap keepOrDiscardInstrument
      (clause36FailureSet ({0} : Finset (Fin 2)))) idealJointInput)).re = 0 := by
  have hsel : selectiveMap keepOrDiscardInstrument (clause36FailureSet ({0} : Finset (Fin 2)))
      = (0 : Operator 2 →ₗ[ℂ] Operator 2) := by
    have hfs : clause36FailureSet ({0} : Finset (Fin 2)) = {1} := by
      ext j
      simp [clause36FailureSet]
      fin_cases j <;> simp
    rw [hfs]
    have : (∑ o ∈ ({1} : Finset (Fin 2)), keepOrDiscardInstrument.branch o)
        = keepOrDiscardInstrument.branch 1 := by
      simp
    rw [selectiveMap, this]
    rfl
  rw [hsel]
  have htl : Qatlib.Concepts.AdaptiveCP.BranchTrace.tensorLeft (0 : Operator 2 →ₗ[ℂ] Operator 2) idealJointInput = 0 := by
    funext x y
    rfl
  rw [htl]
  simp


/-- **The concrete error budget of the diamond-stability residual.**  The joint deviation of
the strict consumer is the difference of the two level operators, whose trace
norms are each `1/16`; the joint deviation therefore has trace norm at most
`1/8`, which is below the `p/2 = 1/2` of the ideal success mass. -/
theorem keep_or_discard_error_budget : Matrix.traceNorm (idealJointInput - perturbedJointInput) ≤ 1 / 8 := by
  have hA : Matrix.traceNorm (Matrix.diagonal (fun x : Fin 2 × Fin 1 => if x.1 = 0 then (1 / 16 : ℂ) else 0))
      = 1 / 16 := by
    have hPSD : (Matrix.diagonal (fun x : Fin 2 × Fin 1 => if x.1 = 0 then (1 / 16 : ℂ) else 0)).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro x
      by_cases h : x.1 = 0
      · simp only [ite_eq_left h]
        exact Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩
      · simp only [ite_eq_right h]
        exact Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩
    have htr : (Matrix.trace (Matrix.diagonal (fun x : Fin 2 × Fin 1 => if x.1 = 0 then (1 / 16 : ℂ) else 0))).re
        = 1 / 16 := by
      rw [Matrix.trace_diagonal, Fintype.sum_prod_type]
      simp
    rw [psd_traceNorm_eq_trace _ hPSD]
    exact htr
  have hB : Matrix.traceNorm (Matrix.diagonal (fun x : Fin 2 × Fin 1 => if x.1 = 1 then (1 / 16 : ℂ) else 0))
      = 1 / 16 := by
    have hPSD : (Matrix.diagonal (fun x : Fin 2 × Fin 1 => if x.1 = 1 then (1 / 16 : ℂ) else 0)).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro x
      by_cases h : x.1 = 1
      · simp only [ite_eq_left h]
        exact Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩
      · simp only [ite_eq_right h]
        exact Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩
    have htr : (Matrix.trace (Matrix.diagonal (fun x : Fin 2 × Fin 1 => if x.1 = 1 then (1 / 16 : ℂ) else 0))).re
        = 1 / 16 := by
      rw [Matrix.trace_diagonal, Fintype.sum_prod_type]
      simp
    rw [psd_traceNorm_eq_trace _ hPSD]
    exact htr
  have hdecomp : idealJointInput - perturbedJointInput
      = Matrix.diagonal (fun x : Fin 2 × Fin 1 => if x.1 = 0 then (1 / 16 : ℂ) else 0)
        - Matrix.diagonal (fun x : Fin 2 × Fin 1 => if x.1 = 1 then (1 / 16 : ℂ) else 0) := by
    ext x y
    by_cases hxy : x = y
    · subst hxy
      by_cases h0 : x.1 = 0
      · simp [idealJointInput, perturbedJointInput, h0]; ring
      · have h1 : x.1 = 1 := by omega
        simp [idealJointInput, perturbedJointInput, h1]; ring
    · simp [idealJointInput, perturbedJointInput, hxy]
  rw [hdecomp]
  have h := traceNorm_sub_le (Matrix.diagonal (fun x : Fin 2 × Fin 1 => if x.1 = 0 then (1 / 16 : ℂ) else 0))
    (Matrix.diagonal (fun x : Fin 2 × Fin 1 => if x.1 = 1 then (1 / 16 : ℂ) else 0))
  rw [hA, hB] at h
  norm_num at h ⊢
  linarith

/-- **The concrete post-selection bound of the diamond-stability residual.**  At the strict
consumer's instance the ideal success mass is `p = 1` and the error is
`ε = 1/8`, so the normalized post-selected states are within `ε/p = 1/8` in
trace norm, and the failure branch keeps its own budget. -/
theorem two_level_instrument_postselection :
    Matrix.traceNorm (normalizedPositiveBranch
        (Qatlib.Concepts.AdaptiveCP.BranchTrace.tensorLeft (selectiveMap keepOrDiscardInstrument ({0} : Finset (Fin 2))) idealJointInput) -
      normalizedPositiveBranch
        (Qatlib.Concepts.AdaptiveCP.BranchTrace.tensorLeft (selectiveMap keepOrDiscardInstrument ({0} : Finset (Fin 2))) perturbedJointInput))
      ≤ 1 / 8 ∧
    Matrix.traceNorm (Qatlib.Concepts.AdaptiveCP.BranchTrace.tensorLeft (selectiveMap keepOrDiscardInstrument
        (clause36FailureSet ({0} : Finset (Fin 2)))) (idealJointInput - perturbedJointInput))
      ≤ Matrix.traceNorm (idealJointInput - perturbedJointInput) := by
  have h := two_level_instrument (O := Fin 2) (D := 2) (E := 2) (R := 1)
    keepOrDiscardInstrument ({0} : Finset (Fin 2)) idealJointInput perturbedJointInput 1 (1 / 8)
    ideal_joint_input_psd perturbed_joint_input_psd (by rw [keep_or_discard_trace_rho, keep_or_discard_trace_tau])
    (by rw [keep_or_discard_success_mass]) (by norm_num) (by norm_num)
    keep_or_discard_error_budget
  refine ⟨?_, h.2.2.1⟩
  simpa using h.2.1


/-! ## The QPE filter as an operator -/

/-- The strict consumer of the operator-filter residual: the QPE filter read as an
operator on the span of the eigenfamily. -/
theorem phase_filter_two_level :
    Clause37OperatorFilterResidual := coreSpectralClause37_endpoint.2

/-- **The concrete operator-norm bound of the operator-filter residual.**  On the two-level
instance (target phase `0`, far phase `1/2`, half-grid `M = 2`, gap `η = 1/2`,
`k = 1` pass) the filtered state's distance from the target projection is at
most `(1/(2Mη))^k` times the norm of the input state, and at most twice that —
the factor-two form of the residual. -/
theorem phase_filter_two_level_operator :
    ‖toEuclidean_fromVec
        (∑ j, (equalPhaseWeight j * (qpeKernel 2 (twoLevelPhase j) (⟨0, by omega⟩ : Fin 2)) ^ 1) •
            Qatlib.Foundations.PureStateMath.Ket j - spectralTargetState (fun j => Qatlib.Foundations.PureStateMath.Ket j)
              equalPhaseWeight ({0} : Finset (Fin 2)))‖
      ≤ (1 / (2 * (2 : ℝ) * (1 / 2 : ℝ))) ^ 1 *
        ‖toEuclidean_fromVec (∑ j, equalPhaseWeight j • Qatlib.Foundations.PureStateMath.Ket j)‖ ∧
    ‖toEuclidean_fromVec
        (∑ j, (equalPhaseWeight j * (qpeKernel 2 (twoLevelPhase j) (⟨0, by omega⟩ : Fin 2)) ^ 1) •
            Qatlib.Foundations.PureStateMath.Ket j - spectralTargetState (fun j => Qatlib.Foundations.PureStateMath.Ket j)
              equalPhaseWeight ({0} : Finset (Fin 2)))‖
      ≤ 2 * (1 / (2 * (2 : ℝ) * (1 / 2 : ℝ))) ^ 1 *
        ‖toEuclidean_fromVec (∑ j, equalPhaseWeight j • Qatlib.Foundations.PureStateMath.Ket j)‖ := by
  have h := phase_filter_two_level (I := Fin 2) (J := Fin 2) 2 1 (by omega)
    (fun j => Qatlib.Foundations.PureStateMath.Ket j) equalPhaseWeight twoLevelPhase ({0} : Finset (Fin 2))
    (1 / 2) twoLevelUnitary
    two_level_unitary (by norm_num) _root_.Qatlib.Tests.SpectralEstimationAndWalk.two_level_orthonormal two_level_eigen
    two_level_filter_hypotheses.1 two_level_filter_hypotheses.2
  exact ⟨h.2.2.2.1, h.2.2.2.2⟩


/-! ## The uniform operation sequence of the eigenphase estimation -/

/-- The strict consumer of the uniform-sequence residual: the uniform operation
sequence of the eigenphase estimation, with its length, its access ledger and the
phase precision it realises. -/
theorem rational_recovery_uniform_sequence :
    Clause39UniformSequenceResidual := coreSpectralClause39_endpoint.2.1

/-- **The concrete uniform sequence of the residual.**  On the two-level
instance with half-grid `M = 4` (so `l = 0` and the phase precision is
`2^{-2} = 1/4`), the failure budget `ε = 4/e²` and `s = 144` shots, the uniform
operation sequence is `2s` repetitions of the counted phase-compilation word: it
costs `2s(M−1)` queries and `2s(2(M−1)+2)` gates, and the grid realises the
phase precision `1/M = 2^{-2}`. -/
theorem rational_recovery_concrete :
    (clause39UniformWord (I := Fin 2) 4 144).length
        = 288 * (phaseCompileCircuit (countedPhaseCircuit (I := Fin 2) 4)).length ∧
      adjointQueryCount (clause39UniformWord (I := Fin 2) 4 144) = 288 * (4 - 1) ∧
      adjointGateCount (clause39UniformWord (I := Fin 2) 4 144) = 288 * (2 * (4 - 1) + 2) ∧
      (1 / (4 : ℝ)) = ((2 : ℝ) ^ (-(0 + 2 : ℕ) : ℤ)) := by
  have h := rational_recovery_uniform_sequence (M := 4) (s := 144) (l := 0)
    (ε := 4 / Real.exp 2) (δ := 1 / 4) (I := Fin 2) twoLevelUnitary
    (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) (twoLevelPhase (0 : Fin 2))
    (by omega) (by positivity) (by
      have hexp2 : (4 : ℝ) < Real.exp 2 := by
        have h1 : (2 : ℝ) < Real.exp 1 := by
          have := Real.exp_one_gt_d9
          norm_num at this ⊢
          linarith
        rw [show (2 : ℝ) = (1 : ℝ) + 1 by ring, Real.exp_add]
        have hm1 : (2 : ℝ) * 2 < Real.exp 1 * 2 :=
          mul_lt_mul_of_pos_right h1 (by norm_num)
        have hm2 : Real.exp 1 * 2 < Real.exp 1 * Real.exp 1 :=
          mul_lt_mul_of_pos_left h1 (by positivity)
        nlinarith [hm1, hm2]
      field_simp
      linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      have hlog : Real.log (4 / (4 / Real.exp 2)) = 2 := by
        have : 4 / (4 / Real.exp 2) = Real.exp 2 := by
          field_simp
        rw [this, Real.log_exp]
      have hsin : (Real.sin (Real.pi / 4)) ^ 2 = 1 / 2 := by
        rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      have hpi : Real.pi * (1 / 4) = Real.pi / 4 := by ring
      rw [hpi, hsin, hlog]
      norm_num) (by
      have h0 := two_level_eigen (0 : Fin 2)
      simpa [eigenPhase] using h0)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩


/-! ## The busy-spectrum transport of the paid row/reverse preparation access

The concrete instance is the two-vertex chain of a single edge, with the first
vertex marked.  Its busy part is the second vertex, the busy action is the
restriction of the kernel to it, and the stationary distribution is the uniform one.

The consumption checks, on that instance:

* the **busy amplitude** of the walk's row frame is the `√P` amplitude of the same
  chain — here the value `1` at the `(1, 0)` position;
* the **paid row amplitude** of a faithful one-bit encoding is *the same number* —
  this is the transport itself, checked at the actual wire position of the paid
  setup target;
* the **explicit phase gap** of the busy action is the frozen operator-norm bound
  `1 − δ · markedFraction S`, here `1/2`;
* the **busy orthogonal eigenfamily** is orthonormal on the busy space;
* the busy space carries **no `+1` eigenvector**;
* the **stationary state is the `+1` eigenvector** of the walk;
* the **paid access** of the frozen explicit lazy kernel is legal and paid, with
  its measured setup cost, update/check lengths and workspace bound. -/

/-- The two-vertex chain of the concrete instance: the single edge. -/
def twoVertexKernel (i j : Fin 2) : ℝ := if i = j then 0 else 1

/-- The marked set of the concrete instance: the first vertex. -/
def markedFirstVertex : Finset (Fin 2) := {0}

/-- The faithful one-bit vertex encoding of the concrete instance. -/
def oneBitVertexEncoding (x : Fin 2) : Reg 1 := fun _ => decide (x = 1)

/-- The concrete marked set is nonempty. -/
theorem marked_first_vertex_nonempty : markedFirstVertex.Nonempty := by
  refine ⟨0, ?_⟩
  simp [markedFirstVertex]

/-- The concrete vertex encoding is faithful. -/
theorem one_bit_vertex_encoding_injective : Function.Injective oneBitVertexEncoding := by
  intro x y h
  have h0 := congrFun h (⟨0, by omega⟩ : Fin 1)
  simp only [oneBitVertexEncoding] at h0
  by_cases hx : x = 1
  · by_cases hy : y = 1
    · exact hx.trans hy.symm
    · simp [hx, hy] at h0
  · by_cases hy : y = 1
    · simp [hx, hy] at h0
    · have hx0 : x = 0 := by omega
      have hy0 : y = 0 := by omega
      exact hx0.trans hy0.symm

/-- The concrete chain is a transition matrix. -/
theorem two_vertex_kernel_transition : IsTransitionMatrix twoVertexKernel := by
  refine ⟨?_, ?_⟩
  · intro x y
    by_cases h : x = y <;> simp [twoVertexKernel, h]
  · intro x
    simp only [Fin.sum_univ_two]
    by_cases h : x = 0
    · simp [twoVertexKernel, h]
    · have hx1 : x = 1 := by omega
      simp [twoVertexKernel, hx1]

/-- The concrete chain is symmetric. -/
theorem two_vertex_kernel_symm : ∀ i j, twoVertexKernel i j = twoVertexKernel j i := by
  intro i j
  by_cases h : i = j
  · subst h
    simp [twoVertexKernel]
  · have h' : j ≠ i := Ne.symm h
    simp [twoVertexKernel, h, h']

/-- **The concrete chain has an explicit absolute spectral gap.**  On the
two-vertex chain the mean-zero quadratic form is `2 v₀ v₁ = −2 v₀²`, so the gap
`δ = 1` holds with room to spare. -/
theorem two_vertex_kernel_gap : SymmetricChainGap twoVertexKernel 1 := by
  refine ⟨two_vertex_kernel_transition, two_vertex_kernel_symm, ?_⟩
  intro v hv
  rw [Fin.sum_univ_two] at hv
  have h1 : (∑ i : Fin 2, ∑ j : Fin 2, v i * twoVertexKernel i j * v j) = 2 * v 0 * v 1 := by
    simp [twoVertexKernel, Fin.sum_univ_two]
    ring
  rw [h1]
  have hv1 : v 1 = -v 0 := by linarith
  rw [hv1]
  nlinarith [sq_nonneg (v 0)]

/-- The marked fraction of the concrete instance is one half. -/
theorem marked_first_vertex_fraction : markedFraction markedFirstVertex = 1 / 2 := by
  unfold markedFraction markedFirstVertex
  norm_num [Fintype.card_fin]

/-- **The strict consumer of the busy-spectrum content.** -/
theorem walk_busy_spectrum : Clause6BusySpectrumContent := by
  unfold Clause6BusySpectrumContent
  intro I instI instDec instNe P S δ hδ hδ1 hgap hS
  exact clause6_busySpectrumContent (P := P) (S := S) (δ := δ) hδ hδ1 hgap hS

/-- The busy-spectrum content at the concrete instance. -/
theorem walk_concrete_content :
    (0 < (1:ℝ)) → (1:ℝ) ≤ 1 → SymmetricChainGap twoVertexKernel 1 → markedFirstVertex.Nonempty →
      (∀ (x y : Fin 2) (hx : x ∉ markedFirstVertex),
        unmarkedRowFrame twoVertexKernel markedFirstVertex (x, y) ⟨x, hx⟩
          = ((Real.sqrt (twoVertexKernel x y) : ℝ) : ℂ)) ∧
      (∀ (x y : Fin 2) (b : ℕ) (e : Fin 2 → Reg b) (_hb : 0 < b)
          (_henc : Function.Injective e),
        rowBasisRecordState twoVertexKernel b (b + b) e x
            (regPad (b + b) (b + b) (regCat (e x) (e y)))
          = ((Real.sqrt (twoVertexKernel x y) : ℝ) : ℂ)) ∧
      Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry (unmarkedRowFrame twoVertexKernel markedFirstVertex) ∧
      (unmarkedRowFrame twoVertexKernel markedFirstVertex)ᴴ
          * (SwapGate : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
          * (unmarkedRowFrame twoVertexKernel markedFirstVertex)
        = unmarkedPrincipal twoVertexKernel markedFirstVertex ∧
      ‖unmarkedPrincipal twoVertexKernel markedFirstVertex‖
        ≤ 1 - (1:ℝ) * markedFraction markedFirstVertex ∧
      (∃ (hH : (unmarkedPrincipal twoVertexKernel markedFirstVertex).IsHermitian)
          (fam : busySpace markedFirstVertex → QState (busySpace markedFirstVertex)),
        (∀ i j, Qatlib.Foundations.PureStateMath.Inner (fam i) (fam j) = if i = j then 1 else 0) ∧
        (∀ i, unmarkedPrincipal twoVertexKernel markedFirstVertex *ᵥ fam i
          = (hermitianEigenvalue hH i : ℂ) • fam i)) ∧
      (∀ u : QState (busySpace markedFirstVertex), u ≠ 0 →
        unmarkedPrincipal twoVertexKernel markedFirstVertex *ᵥ u ≠ u) ∧
      (∀ (π : Fin 2 → ℝ) (_hπ : (∀ x, 0 ≤ π x) ∧ ∑ x, π x = 1)
          (_hrev : IsReversible twoVertexKernel π),
        SzegedyWalk twoVertexKernel *ᵥ SzegedyEmbedState twoVertexKernel π
          = SzegedyEmbedState twoVertexKernel π) := by
  intro hδ hδ1 hgap hS
  exact clause6_busySpectrumContent (I := Fin 2) (P := twoVertexKernel) (S := markedFirstVertex)
    (δ := 1) hδ hδ1 hgap hS

/-- **The busy amplitude of the concrete instance.**  On the busy vertex `1` the
row frame of the walk carries, at the `(1, 0)` position, the amplitude `√(P 1 0) = 1`
of the same chain. -/
theorem walk_busy_amplitude :
    unmarkedRowFrame twoVertexKernel markedFirstVertex (1, 0) ⟨1, by simp [markedFirstVertex]⟩
      = ((Real.sqrt (twoVertexKernel 1 0) : ℝ) : ℂ) ∧
      unmarkedRowFrame twoVertexKernel markedFirstVertex (1, 0) ⟨1, by simp [markedFirstVertex]⟩
        = 1 := by
  have h := (_root_.Qatlib.Tests.SpectralEstimationAndWalk.walk_concrete_content (by norm_num) (by norm_num) two_vertex_kernel_gap
    marked_first_vertex_nonempty).1 1 0 (by simp [markedFirstVertex])
  refine ⟨h, ?_⟩
  simp [unmarkedRowFrame, SzegedyIsometry, Matrix.of_apply, twoVertexKernel]

/-- **The paid row amplitude of the concrete instance is the same number.**  With
the faithful one-bit encoding, the paid setup target of the busy vertex carries
`√(P 1 0) = 1` at its own `(enc 1, enc 0)` wire position — the very number the busy
row frame carries at the `(1, 0)` position.  This is the transport of the paid
access into the busy spectrum. -/
theorem walk_paid_row_amplitude :
    rowBasisRecordState twoVertexKernel 1 2 oneBitVertexEncoding 1
        (regPad 2 2 (regCat (oneBitVertexEncoding 1) (oneBitVertexEncoding 0)))
      = ((Real.sqrt (twoVertexKernel 1 0) : ℝ) : ℂ) ∧
      rowBasisRecordState twoVertexKernel 1 2 oneBitVertexEncoding 1
        (regPad 2 2 (regCat (oneBitVertexEncoding 1) (oneBitVertexEncoding 0)))
        = 1 := by
  have h := (_root_.Qatlib.Tests.SpectralEstimationAndWalk.walk_concrete_content (by norm_num) (by norm_num) two_vertex_kernel_gap
    marked_first_vertex_nonempty).2.1 1 0 1 oneBitVertexEncoding (by norm_num)
    one_bit_vertex_encoding_injective
  have h2 : rowBasisRecordState twoVertexKernel 1 2 oneBitVertexEncoding 1
      (regPad 2 2 (regCat (oneBitVertexEncoding 1) (oneBitVertexEncoding 0))) = 1 := by
    have h3 := clause6_paidRow_amplitude twoVertexKernel 1 0 1 oneBitVertexEncoding (by norm_num)
      one_bit_vertex_encoding_injective
    simpa [twoVertexKernel, Real.sqrt_one] using h3
  exact ⟨h, h2⟩

/-- **The explicit phase gap of the concrete instance.**  The busy action of the
concrete chain is bounded in operator norm by `1 − δ · markedFraction S = 1/2`. -/
theorem walk_phase_gap :
    ‖unmarkedPrincipal twoVertexKernel markedFirstVertex‖
      ≤ 1 - (1:ℝ) * markedFraction markedFirstVertex := by
  have h := (_root_.Qatlib.Tests.SpectralEstimationAndWalk.walk_concrete_content (by norm_num) (by norm_num) two_vertex_kernel_gap
    marked_first_vertex_nonempty).2.2.2.2.1
  rw [marked_first_vertex_fraction] at h
  rw [marked_first_vertex_fraction]
  exact h

/-- **The busy orthogonal eigenfamily of the concrete instance.**  The busy action
of the concrete chain has an orthonormal eigenfamily on the busy space. -/
theorem walk_eigenfamily :
    ∃ (hH : (unmarkedPrincipal twoVertexKernel markedFirstVertex).IsHermitian)
        (fam : busySpace markedFirstVertex → QState (busySpace markedFirstVertex)),
      (∀ i j, Qatlib.Foundations.PureStateMath.Inner (fam i) (fam j) = if i = j then 1 else 0) ∧
      (∀ i, unmarkedPrincipal twoVertexKernel markedFirstVertex *ᵥ fam i
        = (hermitianEigenvalue hH i : ℂ) • fam i) := by
  obtain ⟨hH, fam, hfam, hfam_eq⟩ :=
    (_root_.Qatlib.Tests.SpectralEstimationAndWalk.walk_concrete_content (by norm_num) (by norm_num) two_vertex_kernel_gap
      marked_first_vertex_nonempty).2.2.2.2.2.1
  exact ⟨hH, fam, hfam, hfam_eq⟩

/-- **The busy space of the concrete instance carries no `+1` eigenvector.** -/
theorem walk_no_plus_one :
    ∀ u : QState (busySpace markedFirstVertex), u ≠ 0 →
      unmarkedPrincipal twoVertexKernel markedFirstVertex *ᵥ u ≠ u := by
  intro u hu
  exact (_root_.Qatlib.Tests.SpectralEstimationAndWalk.walk_concrete_content (by norm_num) (by norm_num) two_vertex_kernel_gap
    marked_first_vertex_nonempty).2.2.2.2.2.2.1 u hu

/-- **The stationary state of the concrete instance is the `+1` eigenvector of the
walk.**  The uniform distribution on the two-vertex chain is stationary and
reversible. -/
theorem walk_stationary_plus_one :
    SzegedyWalk twoVertexKernel *ᵥ SzegedyEmbedState twoVertexKernel
        (fun _ => (1 / 2 : ℝ)) = SzegedyEmbedState twoVertexKernel (fun _ => (1 / 2 : ℝ)) := by
  have h := (_root_.Qatlib.Tests.SpectralEstimationAndWalk.walk_concrete_content (by norm_num) (by norm_num) two_vertex_kernel_gap
    marked_first_vertex_nonempty).2.2.2.2.2.2.2
  refine h (fun _ => (1 / 2 : ℝ)) ⟨?_, ?_⟩ ?_
  · intro x
    norm_num
  · simp
  · intro x y
    rw [two_vertex_kernel_symm]

/-- **The paid access of the frozen explicit lazy kernel is legal and paid.**
The frozen instance is the paid row/reverse preparation access of the explicit
lazy matching kernel: the setup cost is paid at the declared budget, the update
and check words stay inside the paid length bound, and the workspace stays inside
the paid bound. -/
theorem walk_paid_access_lazy :
    (HasPaidWalkAccess (P := lazyMatchingKernel 2) (S := lazyMarkedSet 2 (by omega))
      (a := 2) (w := 4) (enc := fun x => x) (support := lazySupport)
      (idx := lazyMatchingIndexNat) (nbr := lazyMatchingNeighbourNat)
      (setupWord := lazySetupWord 2) (updateWord := lazyUpdateWord 2)
      (checkWord := lazyCheckWord 2) (C := fun _ => (lazySetupWord 2).length)) →
    Function.Injective (fun x : Reg 2 => x) ∧
      finiteWordLegal 4 (lazySetupWord 2) = true ∧
      finiteWordLegal 4 (lazyUpdateWord 2) = true ∧
      finiteWordLegal 4 (lazyCheckWord 2) = true ∧
      (∀ (eps : ℝ), 0 < eps → (lazySetupWord 2).length
        ≤ (fun _ => (lazySetupWord 2).length) (Nat.ceil ((1 / eps) ^ 2) + 1)) ∧
      (lazyUpdateWord 2).length ≤ 2 * 2 + 2 ∧
      (lazyCheckWord 2).length ≤ 2 * 2 + 2 ∧
      4 ≤ 2 * 2 + 2 := by
  intro hpaid
  exact clause6_paidAccessClauses (I := Reg 2) (P := lazyMatchingKernel 2)
    (S := lazyMarkedSet 2 (by omega)) (a := 2) (w := 4) (enc := fun x => x)
    (support := lazySupport) (idx := lazyMatchingIndexNat) (nbr := lazyMatchingNeighbourNat)
    (setupWord := lazySetupWord 2) (updateWord := lazyUpdateWord 2)
    (checkWord := lazyCheckWord 2) (C := fun _ => (lazySetupWord 2).length) hpaid

/-! ## The cost of the continued-fraction postprocessing of the decoded rational

The continued-fraction (Euclidean) postprocessing of a decoded rational `p/q` is the
sequence of divisions `(p, q) ↦ (q, p mod q)`.  The consumption checks:

* the **Fibonacci worst case**: on `8/5` the postprocessing performs exactly four
  integer divisions — the chain `5, 3, 2, 1` — and the classical Lamé bound
  `fib 5 = 5 ≤ 5` is *tight* there, so the bound cannot be improved;
* the **logarithmic cost**: on the grid `2^(l+2)` the postprocessing of any decoded
  rational performs at most `2l + 5` integer divisions, i.e. `O(log(1/ε))` steps
  per label. -/

/-- **The strict consumer of the continued-fraction postprocessing cost.** -/
theorem rational_recovery_continued_fraction :
    cfSteps 8 5 = 4 ∧ fib (cfSteps 8 5 + 1) = 5 ∧ cfSteps 8 5 ≤ 2 * 1 + 5 ∧
      (∀ (p q l : ℕ) (_h1 : 1 ≤ q) (_h2 : q ≤ 2 ^ (l + 2)),
        fib (cfSteps p q + 1) ≤ q ∧ cfSteps p q ≤ 2 * l + 5) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [cfSteps]
  · norm_num [fib, cfSteps]
  · norm_num [cfSteps]
  · intro p q l h1 h2
    exact clause39_continuedFraction p q l h1 h2

/-! ## Strict consumers: instrument-implementation perturbation and post-selection

Consume the actual capability of `Phase1InstrumentPerturbationPostselection`:
the full invocation chain of `instrument_error_controls_branch_mass_and_postselection` on the identity-perturbation instance
(a genuine cq-record premise, a density-plus-reference input, and a success
mass), a concrete counterexample showing that the success premise alone does
not yield the failure bound, and a check that the failure-set vocabulary agrees
between the current clause formulation and the older `g36FailureSet` one. -/


/-- The joint input: the system state `|0⟩⟨0|` together with a projected density
state on a one-dimensional reference. -/
def identityPairJointInput : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ :=
  Matrix.diagonal (fun x : Fin 2 × Fin 1 => if x.1 = 0 then (1 : ℂ) else 0)

set_option backward.isDefEq.respectTransparency false in
/-- The full invocation of the main theorem `instrument_error_controls_branch_mass_and_postselection` on the identity-perturbation
pair: the cq-record diamond premise, a positive-semidefinite joint density input
with `traceNorm ≤ 1`, and the ideal success mass `p = 1/2` are all actually
constructed; the positive mass of the success branch is obtained via `instrument_error_controls_branch_mass_and_postselection`,
and the mass is exactly `1/2`. -/
theorem identity_pair_success_branch :
    0 < (Matrix.trace (Qatlib.Concepts.AdaptiveCP.BranchTrace.tensorLeft (selectiveMap witnessJ witnessS) identityPairJointInput)).re ∧
    (Matrix.trace (Qatlib.Concepts.AdaptiveCP.BranchTrace.tensorLeft (selectiveMap witnessJ witnessS) identityPairJointInput)).re = 1 / 2 := by
  have hpos : identityPairJointInput.PosSemidef := by
    refine Matrix.posSemidef_diagonal_iff.mpr fun i => ?_
    by_cases h : i.1 = 0 <;> simp [h]
  have htrn : Matrix.traceNorm identityPairJointInput = 1 := by
    rw [posSemidef_traceNorm_eq_re hpos]
    change (∑ x : Fin 2 × Fin 1, (if x.1 = 0 then (1 : ℂ) else 0)).re = 1
    rw [Fintype.sum_prod_type]
    norm_num [Fin.sum_univ_one, Fin.sum_univ_two]
  have hmap : selectiveMap witnessJ witnessS = (1 / 2 : ℂ) • LinearMap.id := by
    ext ρ i j
    simp only [selectiveMap, witnessS, Finset.sum_singleton,
      witnessJ_branch, ← Qatlib.Concepts.AdaptiveCP.BranchTrace.conjBranch_apply, conjBranch_smul_one, halfAmp_sq]
    norm_num
  have hmasseq : (Matrix.trace (Qatlib.Concepts.AdaptiveCP.BranchTrace.tensorLeft (selectiveMap witnessJ witnessS)
      identityPairJointInput)).re = 1 / 2 := by
    rw [hmap]
    norm_num [Qatlib.Concepts.AdaptiveCP.BranchTrace.tensorLeft, Matrix.trace, identityPairJointInput,
      Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two]
  have hmassle : (1 / 2 : ℝ) ≤ (Matrix.trace (Qatlib.Concepts.AdaptiveCP.BranchTrace.tensorLeft (selectiveMap witnessJ witnessS)
      identityPairJointInput)).re := by rw [hmasseq]
  have hdia : Qatlib.Concepts.SchattenDiamond.DiamondNorm.finiteDiamondNorm
      (cqRecordFin witnessJ - cqRecordFin witnessJ) ≤ ENNReal.ofReal 0 := by
    rw [sub_self, Qatlib.Concepts.SchattenDiamond.DiamondNorm.finiteDiamondNorm_zero]
    simp
  have h := instrument_error_controls_branch_mass_and_postselection (Fin 2) 2 2 1 witnessJ witnessJ witnessS identityPairJointInput (1 / 2) 0
    (by norm_num) (by norm_num) (by norm_num) hpos htrn.le hmassle hdia
  exact ⟨h.2.2.2.1, hmasseq⟩

/-- Agreement of the failure-set vocabulary across the current and earlier
formulations: the module's failure set `Finset.univ \ S` is the older
`g36FailureSet S`. -/
theorem failure_set_eq_non_success (O : Type) [Fintype O] [DecidableEq O]
    (S : Finset O) : clause36FailureSet S = Finset.univ \ S := rfl

/-- Counterexample consumption showing that the success premise alone is
insufficient: the diamond difference of the success selective maps is `0` (any
success-error premise is satisfied with `εₛ = 0`), while on the same input the
failure branch reaches a trace-norm error of `1`; a failure bound requires its
own independent certificate. -/
theorem success_only_needs_failure_certificate :
    Qatlib.Concepts.SchattenDiamond.DiamondNorm.finiteDiamondNorm
      (selectiveMap witnessJ witnessS - selectiveMap witnessK witnessS)
      ≤ ENNReal.ofReal 0 ∧
    1 ≤ Matrix.traceNorm
      (Qatlib.Concepts.MbqcFlow.FlowDecision.selectedBranch witnessJ (Finset.univ \ witnessS) witnessRho
        - Qatlib.Concepts.MbqcFlow.FlowDecision.selectedBranch witnessK (Finset.univ \ witnessS)
          witnessRho) := by
  obtain ⟨heq, hfar⟩ := selectiveOnly_no_free_failure_witness
  refine ⟨?_, hfar⟩
  rw [heq, sub_self, Qatlib.Concepts.SchattenDiamond.DiamondNorm.finiteDiamondNorm_zero]
  simp

end Qatlib.Tests.SpectralEstimationAndWalk
