/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.AmplitudeCore.PreparedReadout.PhysicalHistory.PhysicalHistoryAE

@[expose] public section


/-!
# Regression Checks for Physical History Preparations

Regression fixtures for the physical-history amplitude-estimation source: a genuine six-gate initialization produces the phase used in the complex source fixture, preparations are coherent unitaries rather than promised output states, and the non-diagonal projector comes from an actual complete unitary port.
-/
open Qatlib.Concepts.AmplitudeCore.PreparedReadout.PhysicalHistory.PhysicalHistoryAE
open Qatlib.Concepts.BosonFock.PermAnalysis Qatlib.Concepts.MatrixAccess.RitzPipeline Qatlib.Concepts.QftPreparation.LocalQFTImplementation Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.Postselection Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.BlockEncoding.StateBlockEncoding Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.OperatorErrors.Robustness Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Concepts.ProbabilityCore.DistributionAA Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.QueryWordCore.QueryMachinery Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Concepts.TimeEvolution.TimeOrderedEvolution

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace QatlibTests.PhysicalHistoryRegression
open Qatlib.Concepts.AmplitudeCore.PreparedReadout.PhysicalHistory
open Matrix
open Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.ReferenceError.MixturePaths Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit
open Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Concepts.QspSimulation.JacobiAnger
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.BlockEncoding.LCU Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis
open Qatlib.Concepts.SignalPrimitive.PhaseFrontend
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.BlockEncoding
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.NativeNumerics.PhaseSynthesis
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.GateVocab

open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.InstrumentCore.PovmBridge
open Qatlib.Concepts.SpectralReadout.PhaseReadout Qatlib.Foundations.InstrumentCore.Measurement

open MeasureTheory
open scoped Classical BigOperators Interval Matrix.Norms.L2Operator





variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
open PaidHistoryPreparation

noncomputable local instance executionDecidableEq (q a : ℕ) :
    DecidableEq (BinaryClockSingleCU.New q (Reg a × I)) :=
  BinaryClockSingleCU.newDecidableEq q (Reg a × I)

example (α T eps Jbar : ℚ) (hα : 0 < α) (hT : 0 < T) (heps : 0 < eps)
    (a m : ℕ) (H Pi : Matrix I I ℂ) (hH : H.IsHermitian)
    (UH : Matrix (Reg a × I) (Reg a × I) ℂ)
    (hHenc : ProjectedUnitaryEncoding (BinaryClockPhysicalTime.normalized α H) UH
      (encodingFiber (I := I) (ZeroStr a)) (encodingFiber (I := I) (ZeroStr a)))
    (P : Matrix (E × I) (E × I) ℂ) (hP : P ∈ Matrix.unitaryGroup (E × I) ℂ)
    (UPi : Matrix (Reg m × I) (Reg m × I) ℂ)
    (hPi : ProjectedUnitaryEncoding Pi UPi (encodingFiber (I := I) (ZeroStr m))
      (encodingFiber (I := I) (ZeroStr m))) (hstar : Piᴴ = Pi) (hsq : Pi * Pi = Pi)
    (s : E × I)
    (hJbar : (∫ t in (0:ℝ)..(T:ℝ), ProjectorHistoryBorn.physicalReadout H Pi
      (purifiedDensity (P *ᵥ Qatlib.Foundations.PureStateMath.Ket s)) t) ≤ (Jbar : ℝ)) :
    MeasureProb (PhysicalHistoryAE.output α T eps Jbar a m UH P UPi s)
      (Finset.univ.filter (fun z => |(PhysicalHistoryAE.decode T eps Jbar z.1 : ℝ) -
        (∫ t in (0:ℝ)..(T:ℝ), ProjectorHistoryBorn.physicalReadout H Pi
          (purifiedDensity (P *ᵥ Qatlib.Foundations.PureStateMath.Ket s)) t)| ≤
            7*(eps:ℝ)/8)) ≥ 8/Real.pi^2 :=
  PhysicalHistoryAE.success α T eps Jbar hα hT heps a m H Pi hH UH hHenc P hP UPi hPi hstar hsq s hJbar

example (α T eps Jbar : ℚ) (a m : ℕ) (s : E × I)
    (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (UH : Matrix (Reg a × I) (Reg a × I) ℂ)
    (henc : ProjectedUnitaryEncoding (BinaryClockPhysicalTime.normalized α H) UH
      (encodingFiber (I := I) (ZeroStr a)) (encodingFiber (I := I) (ZeroStr a))) :
    let q := ProjectorPhysicalBudget.clockBits α T eps
    let k := ProjectorPhysicalBudget.precisionBits α T eps
    let M := Qatlib.Concepts.AmplitudeCore.PreparedReadout.SmallProbabilitySchedule.grid T (ProjectorPhysicalBudget.massCap Jbar eps) eps
    Qatlib.Concepts.AmplitudeCore.PreparedReadout.MultiSourceAmplitudeEstimation.DenseHistoryOracleWord.WellFormed (PhysicalHistoryAE.instructions α T eps Jbar a m s) ∧
    Qatlib.Concepts.AmplitudeCore.PreparedReadout.MultiSourceAmplitudeEstimation.DenseHistoryOracleWord.queryCount .preparation (PhysicalHistoryAE.instructions α T eps Jbar a m s) = 2*M-1 ∧
    Qatlib.Concepts.AmplitudeCore.PreparedReadout.MultiSourceAmplitudeEstimation.DenseHistoryOracleWord.queryCount .projector (PhysicalHistoryAE.instructions α T eps Jbar a m s) = 2*M-1 ∧
    Qatlib.Concepts.AmplitudeCore.PreparedReadout.MultiSourceAmplitudeEstimation.DenseHistoryOracleWord.queryCount .hamiltonian (PhysicalHistoryAE.instructions α T eps Jbar a m s) =
      (2*M-1) * BinaryClockSignalCost.queryLedger q (α*T) k ∧
    Qatlib.Concepts.AmplitudeCore.PreparedReadout.MultiSourceAmplitudeEstimation.DenseHistoryOracleWord.gateCount (PhysicalHistoryAE.instructions α T eps Jbar a m s) =
      (2*M-1) * (adjointGateCount
        (BinaryClockSignalWord.instructions q (encodingFiber (I := I) (ZeroStr a)) (α*T) k) +
          2 * BinaryClockSignalCost.queryLedger q (α*T) k + 7) + 4*(M-1)+2 :=
  PhysicalHistoryAE.resources α T eps Jbar a m s H hH UH henc

example (a : ℕ) : BinaryClockCoordinateFrame.eta a
    (false,(false,(false,(true,(true,ZeroStr a))))) = Complex.I / 2 := by
  simp [BinaryClockCoordinateFrame.eta]

example (a : ℕ) : BinaryClockCoordinateFrame.eta a
    (true,(false,(false,(true,(true,ZeroStr a))))) = 0 := by
  simp [BinaryClockCoordinateFrame.eta]

example : 2 * Qatlib.Concepts.AmplitudeCore.PreparedReadout.PhysicalHistory.AndNetwork.controlledCNOT.length = 30 := by rfl

private def sourcePhase : Matrix Bool Bool ℂ :=
  Matrix.diagonal (fun b : Bool => if b then 1 else Complex.I)

/-- Actual six-gate initialization gives the phase used in the complex source fixture. -/
private theorem sourcePhase_unitary : sourcePhase ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [sourcePhase, ← BinaryClockSignalInitialization.phase_matrix]
  exact mul_mem pauliX_unitary (mul_mem tGate_mem_unitary (mul_mem tGate_mem_unitary pauliX_unitary))

private def complexPreparation : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  TensorGate sourcePhase (1 : Matrix Bool Bool ℂ) * CNOT * TensorGate Hadamard (1 : Matrix Bool Bool ℂ)

/-- The regression uses a genuine coherent preparation unitary, not a promised output state. -/
private theorem complexPreparation_unitary : complexPreparation ∈ Matrix.unitaryGroup (Bool × Bool) ℂ :=
  mul_mem (mul_mem (tensorGate_unitary sourcePhase_unitary (Submonoid.one_mem _)) cnot_unitary)
    (tensorGate_unitary hadamard_unitary (Submonoid.one_mem _))

example : Normalized (complexPreparation *ᵥ Qatlib.Foundations.PureStateMath.Ket (false,false)) :=
  PaidHistoryPreparation.prepared_normalized complexPreparation complexPreparation_unitary (false,false)

example (e i : Bool) :
    (complexPreparation *ᵥ Qatlib.Foundations.PureStateMath.Ket (false,false)) (e,i) =
      if e = i then (if e then 1 else Complex.I) * (Real.sqrt 2 : ℂ)⁻¹ else 0 := by
  rw [show _ *ᵥ _ = ApplyGate complexPreparation
      (Qatlib.Foundations.PureStateMath.Ket (false,false)) from rfl,
    applyGate_eq_mulVec_ket]
  cases e <;> cases i <;>
    simp [complexPreparation, sourcePhase, Matrix.mul_apply, tensorGate_apply,
      Fintype.sum_prod_type, CNOT, cnotFlip, permMatrix, Matrix.one_apply,
      Matrix.diagonal_apply, hadamard_apply_false]


private def plusPort : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  TensorGate (1 : Matrix Bool Bool ℂ) Hadamard *
    relabelGate (Equiv.prodComm Bool Bool) CNOT *
      TensorGate (1 : Matrix Bool Bool ℂ) Hadamard

/-- Non-diagonal projector fixture uses an actual complete unitary port. -/
private theorem plusPort_unitary : plusPort ∈ Matrix.unitaryGroup (Bool × Bool) ℂ :=
  mul_mem (mul_mem (tensorGate_unitary (Submonoid.one_mem _) hadamard_unitary)
    ((relabelGate_mem_unitaryGroup (Equiv.prodComm Bool Bool) CNOT).2 cnot_unitary))
      (tensorGate_unitary (Submonoid.one_mem _) hadamard_unitary)

example : compress (encodingFiber (I := Bool) false) plusPort (encodingFiber (I := Bool) false) =
    outerProduct Plus := by
  ext i j
  rw [compress_encodingFiber_eq]
  cases i <;> cases j <;>
    simp [plusPort, Matrix.mul_apply, tensorGate_apply, Fintype.sum_prod_type,
      Matrix.one_apply, relabelGate, Matrix.reindex_apply, CNOT, cnotFlip, permMatrix,
      outerProduct_apply, Plus, Hadamard, map_inv₀, Complex.conj_ofReal, inv_sqrt2_mul_self]

-- A success event includes arbitrary old work, even when those bits are all true.
example (q a : ℕ) (s : E × I) :
    (ZeroStr 0, ((true,(ZeroStr q,(true,(true,(true,(true,(ZeroStr a,s.2))))))),s.1)) ∈
      PaidHistoryWord.event (I := I) (E := E) q a 0 := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩

end QatlibTests.PhysicalHistoryRegression
