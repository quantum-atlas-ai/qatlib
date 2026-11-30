/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.ThermalDrift26.ThermalSampling.Intake.ThermalSourcePrefixes
public import Qatlib.Papers.ThermalDrift26.ThermalSampling.Intake.DirectThermalSourceCircuit
public import Qatlib.Papers.ThermalDrift26.ThermalSampling.Intake.DirectThermalPreparationError
public import Qatlib.Papers.ThermalDrift26.ThermalSampling.Intake.FiniteThermalRotationWord
public import Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermal.FiniteThermalToffoli
public import Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermal.FiniteThermalMultiX
public import Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermal.FiniteThermalMaskedX
public import Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermal.FiniteThermalComparator
public import Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermal.FiniteThermalZeroReflection
public import Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermal.FiniteThermalNativeInverse
public import Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermal.FiniteThermalSelect
public import Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermal.FiniteThermalNativePredicate
public import Qatlib.Papers.ThermalDrift26.ThermalSampling.Intake.FiniteThermalOAA
public import Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermal.FiniteThermalUniformH
public import Qatlib.Papers.ThermalDrift26.ThermalSampling.Intake.FiniteThermalLCU
public import Qatlib.Papers.ThermalDrift26.ThermalSampling.Intake.FiniteThermalAmplification
public import Qatlib.Papers.ThermalDrift26.ThermalSampling.Intake.DirectThermalHistory
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Qatlib.Concepts.PauliClifford.ExactRank.MeasuredPauliShadows
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.FinCases

@[expose] public section


/-!
# Regression Checks for Finite Thermal Sampling Circuits

Consumes the finite-gate thermal-sampling circuits and their intake layers: rotation and preparation words and the Toffoli, masked, comparator, and select subcircuits with their error accounting are checked on concrete amplitudes against reference trigonometric values.
-/
open Qatlib.Concepts.WalkSearch.TwoLevelLower Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Foundations.BornMetrics.EventProbability Qatlib.Concepts.FairRandomBits.FiniteCoinExecution Qatlib.Concepts.GateVocabulary.FiniteGateDescription Qatlib.Concepts.GateVocabulary.LocalReflectionGates Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws Qatlib.Foundations.MixedFidelity.TraceNormRankBound Qatlib.Foundations.OperatorErrors.OperatorError Qatlib.Concepts.PauliClifford.ExactRank Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase Qatlib.Foundations.PureStateMath.BornBridge Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection Qatlib.Foundations.QueryWordCore.Circuit

set_option autoImplicit false
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Foundations.PureStateMath (Hadamard)
open Qatlib.Concepts.ChannelTheory.Stinespring (pauliX pauliZ)
open Qatlib.Concepts.UniformBqp.FiniteGateWord Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription (FiniteGateCode)
set_option warningAsError true
noncomputable section
namespace QatlibTests.ThermalFiniteCircuitRegression
open Matrix Qatlib.Papers.ThermalDrift26.ThermalSampling Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits
open scoped BigOperators ComplexOrder

-- Derive whole work-inclusive error from actual accepted amplitudes;
-- no caller-provided hclean certificate is used by this consumer.
/-- The exact `oaaHWord_amplitude` invariant under the original hypotheses and resource conventions. -/
private theorem oaaHWord_amplitude (b : Fin 2) :
    Qatlib.Papers.ThermalDrift26.ThermalSampling.splitWordState 0 [.h 0] (b,fun _ => false)=(Qatlib.Papers.ThermalDrift26.ThermalSampling.directCos 1 : ℂ) := by
  have hm : Qatlib.Concepts.UniformBqp.FiniteGateWord.finiteCodeWordMatrix 1 [.h 0]=Qatlib.Concepts.GateVocabulary.LocalReflectionGates.wireGate 1 0 Hadamard := by
    simp [Qatlib.Concepts.UniformBqp.FiniteGateWord.finiteCodeWordMatrix,Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeMatrix]
  unfold Qatlib.Papers.ThermalDrift26.ThermalSampling.splitWordState
  rw [Qatlib.Concepts.UniformBqp.FiniteGateWord.finite_phase_word_run,hm,Qatlib.Concepts.GateVocabulary.LocalReflectionGates.applyGate_wireGate_ket]
  fin_cases b <;> norm_num [Qatlib.Papers.ThermalDrift26.ThermalSampling.rotationRegisterEquiv,Qatlib.Foundations.PureStateMath.Ket,Qatlib.Foundations.PureStateMath.Hadamard,
    Qatlib.Foundations.PureStateMath.boolEquivFin2,funext_iff,Fin.forall_fin_succ,Qatlib.Papers.ThermalDrift26.ThermalSampling.directCos]

/-- The exact `oaaHWord_coefficients` invariant under the original hypotheses and resource conventions. -/
private theorem oaaHWord_coefficients :
    Qatlib.Papers.ThermalDrift26.ThermalSampling.splitWordState 0 [.h 0] (0,fun _ => false)=
      (((3-(Qatlib.Papers.ThermalDrift26.ThermalSampling.directCos 1^2+Qatlib.Papers.ThermalDrift26.ThermalSampling.directSin 1^2))/2*Qatlib.Papers.ThermalDrift26.ThermalSampling.directCos 1:ℝ):ℂ) ∧
    Qatlib.Papers.ThermalDrift26.ThermalSampling.splitWordState 0 [.h 0] (1,fun _ => false)=
      (((3-(Qatlib.Papers.ThermalDrift26.ThermalSampling.directCos 1^2+Qatlib.Papers.ThermalDrift26.ThermalSampling.directSin 1^2))/2*Qatlib.Papers.ThermalDrift26.ThermalSampling.directSin 1:ℝ):ℂ) := by
  have hn := Qatlib.Papers.ThermalDrift26.ThermalSampling.direct_rotation_normalized 1
  have hs : Qatlib.Papers.ThermalDrift26.ThermalSampling.directSin 1=Qatlib.Papers.ThermalDrift26.ThermalSampling.directCos 1 := by simp [Qatlib.Papers.ThermalDrift26.ThermalSampling.directSin]
  constructor
  · rw [hn]
    convert oaaHWord_amplitude 0 using 1
    norm_num
  · rw [hn,hs]
    convert oaaHWord_amplitude 1 using 1
    norm_num

example : Qatlib.Papers.ThermalDrift26.ThermalSampling.cleanWordErrorSq 0 [.h 0] 1≤0 := by
  have h := Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalWord_hclean_of_coefficients 0 [.h 0] (by rfl) 1
    (Qatlib.Papers.ThermalDrift26.ThermalSampling.directCos 1) (Qatlib.Papers.ThermalDrift26.ThermalSampling.directSin 1) 0 0 (by norm_num) (by simp) (by simp) (by simp) (by simp)
    oaaHWord_coefficients.1 oaaHWord_coefficients.2 (by norm_num)
  simpa using h

example {L d : ℕ} (F : Qatlib.Papers.ThermalDrift26.ThermalSampling.ReflectionFamily L d) (p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Fin L)) (rho : Qatlib.Foundations.PureStateMath.DensityOperator d) :
    (1/2:ℝ)*Matrix.traceNorm
      (Qatlib.Papers.ThermalDrift26.ThermalSampling.jointPreparedReadout F p rho (Qatlib.Papers.ThermalDrift26.ThermalSampling.wordPreparationState 0 [.h 0] (by rfl)).val-
        Qatlib.Papers.ThermalDrift26.ThermalSampling.idealJointReadoutMatrix F p 1 rho)≤0 := by
  have h := Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalWord_source_cq_of_coefficients F p p rho 0 [.h 0] (by rfl) 1
    (Qatlib.Papers.ThermalDrift26.ThermalSampling.directCos 1) (Qatlib.Papers.ThermalDrift26.ThermalSampling.directSin 1) 0 0 0 (by norm_num) (by simp) (by simp) (by simp) (by simp)
    oaaHWord_coefficients.1 oaaHWord_coefficients.2 (by norm_num) (by norm_num) (by simp)
  simpa using h

example : Qatlib.Foundations.QueryWordCore.Circuit.GateCount (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 1 [.h 0])=1 ∧ Qatlib.Foundations.QueryWordCore.Circuit.QueryCount (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 1 [.h 0])=0 := by
  constructor <;> rfl

-- The real source's whole LCU, not an arbitrary PREPARE/SELECT oracle.
-- Physical width28 has signal0, uniform1..14, flag15, scratch16..27.
example : Qatlib.Concepts.UniformBqp.FiniteGateWord.finiteCodeWordMatrix 28 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeProgram (Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalNativeLCUSteps 14 12 8176 510 3849))*
    Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalWorkspaceEmbed 14 12 =
    Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalWorkspaceEmbed 14 12*Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalUniformLCU 14 8176 8686 12535 16384 :=
  Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalNativeLCU_intertwine 14 12 8176 510 3849 (by decide) (by decide)

example : Qatlib.Concepts.UniformBqp.FiniteGateWord.finiteCodeWordMatrix 28 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeProgram (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeInverse
    (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeExpandCCX (Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalNativeLCUSteps 14 12 8176 510 3849))))*
    Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalWorkspaceEmbed 14 12 =
    Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalWorkspaceEmbed 14 12*(Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalUniformLCU 14 8176 8686 12535 16384)ᴴ :=
  Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalNativeLCU_inverse_intertwine 14 12 8176 510 3849 (by decide) (by decide)

example : Qatlib.Foundations.QueryWordCore.Circuit.GateCount (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 28 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeProgram
    (Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalNativeLCUSteps 14 12 8176 510 3849)))≤100407 ∧
    Qatlib.Foundations.QueryWordCore.Circuit.QueryCount (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 28 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeProgram
      (Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalNativeLCUSteps 14 12 8176 510 3849)))=0 := by
  have h := Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalNativeLCU_cost 14 12 8176 510 3849 (by decide) (by decide)
  norm_num only at h
  exact h

example : Qatlib.Foundations.QueryWordCore.Circuit.GateCount (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 28 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeProgram (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeInverse
    (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeExpandCCX (Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalNativeLCUSteps 14 12 8176 510 3849)))))=
    Qatlib.Foundations.QueryWordCore.Circuit.GateCount (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 28 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeProgram (Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalNativeLCUSteps 14 12 8176 510 3849))) :=
  (Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalNativeLCU_inverse_cost 14 12 8176 510 3849).1

-- Empty weights are skipped, including the zero-width raw LCU boundary.
example : Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalGuardedYSteps 2 0 2 2=[] := rfl

example : Qatlib.Concepts.UniformBqp.FiniteGateWord.finiteCodeWordMatrix 2 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeProgram (Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalNativeLCUSteps 0 0 1 0 0))*
    Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalWorkspaceEmbed 0 0=Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalWorkspaceEmbed 0 0*Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalUniformLCU 0 1 1 1 1 :=
  Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalNativeLCU_intertwine 0 0 1 0 0 (by decide) (by decide)

example (psi : Qatlib.Foundations.PureStateMath.QState (Fin 2)) :
    (fun s => (Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalUniformLCU 2 1 2 3 4 *ᵥ Qatlib.Foundations.PureStateMath.TensorState (Qatlib.Foundations.PureStateMath.Ket (Qatlib.Foundations.PureStateMath.ZeroStr 2)) psi) (Qatlib.Foundations.PureStateMath.ZeroStr 2,s))=
      (∑ u : Qatlib.Foundations.PureStateMath.Reg 2,Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalUniformWeight 2 u • Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalUniformBranch 2 1 2 3 4 u) *ᵥ psi := by
  exact Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalUniformLCU_corner 2 1 2 3 4 psi

-- Actual SELECT relative signs, full coherent input and paid inverse.
example : Qatlib.Foundations.QueryWordCore.Circuit.Run (1 : Matrix (Qatlib.Foundations.PureStateMath.Reg 2) (Qatlib.Foundations.PureStateMath.Reg 2) ℂ)
    (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 2 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalSelectYWord (0 : Fin 2) 1)) (Qatlib.Foundations.PureStateMath.Ket (fun _ => true)) =
      (-1:ℂ) • Qatlib.Foundations.PureStateMath.Ket (Function.update (fun _ => true) (1 : Fin 2) false) := by
  simpa using Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalSelectY_basis (0 : Fin 2) 1 (by decide) (fun _ => true)

example (psi : Qatlib.Foundations.PureStateMath.QState (Qatlib.Foundations.PureStateMath.Reg 4)) :
    Qatlib.Foundations.QueryWordCore.Circuit.Run (1 : Matrix (Qatlib.Foundations.PureStateMath.Reg 4) (Qatlib.Foundations.PureStateMath.Reg 4) ℂ) (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 4 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalSelectYWord (3 : Fin 4) 0)) psi =
      ∑ x : Qatlib.Foundations.PureStateMath.Reg 4, psi x • ((if x 3 && x 0 then (-1:ℂ) else 1) •
        Qatlib.Foundations.PureStateMath.Ket (Function.update x 0 (x 0 ^^ x 3))) :=
  Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalSelectY_coherent 3 0 (by decide) psi

example : Qatlib.Foundations.QueryWordCore.Circuit.GateCount (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 2 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalSelectYWord (0 : Fin 2) 1))=7 :=
  (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalSelectY_cost (0 : Fin 2) 1).2.1

example (psi : Qatlib.Foundations.PureStateMath.QState (Qatlib.Foundations.PureStateMath.Reg 2)) :
    Qatlib.Foundations.QueryWordCore.Circuit.Run (1 : Matrix (Qatlib.Foundations.PureStateMath.Reg 2) (Qatlib.Foundations.PureStateMath.Reg 2) ℂ)
      (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 2 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeProgram (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeInverse (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalSelectYSteps (0 : Fin 2) 1))))
      (Qatlib.Foundations.QueryWordCore.Circuit.Run 1 (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 2 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalSelectYWord (0 : Fin 2) 1)) psi) = psi :=
  (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNative_paid_inverse _ (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalSelectY_legal (0 : Fin 2) 1 (by decide)) psi).1

example : Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordRun 2 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalSelectYWord (0 : Fin 2) 0) (Qatlib.Foundations.PureStateMath.Ket (fun _ => false))=none := rfl

example (phase : Fin 4) (flag : Fin 3) (x : Qatlib.Foundations.PureStateMath.Reg 3) :
    Qatlib.Foundations.QueryWordCore.Circuit.Run (1 : Matrix (Qatlib.Foundations.PureStateMath.Reg 3) (Qatlib.Foundations.PureStateMath.Reg 3) ℂ) (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 3 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalFlagPhaseWord phase flag))
      (Qatlib.Foundations.PureStateMath.Ket x) =
      (if x flag then Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalFlagPhaseValue phase else 1) • Qatlib.Foundations.PureStateMath.Ket x :=
  Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalFlagPhase_basis phase flag x

example (psi : Qatlib.Foundations.PureStateMath.QState (Qatlib.Foundations.PureStateMath.Reg 3)) :
    Qatlib.Foundations.QueryWordCore.Circuit.Run (1 : Matrix (Qatlib.Foundations.PureStateMath.Reg 3) (Qatlib.Foundations.PureStateMath.Reg 3) ℂ) (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 3 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalGlobalMinusWord (2 : Fin 3))) psi =
      (-1:ℂ) • psi := Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalGlobalMinus_coherent 2 psi

example : Qatlib.Foundations.QueryWordCore.Circuit.GateCount (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 3 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalGlobalMinusWord (2 : Fin 3)))=10 :=
  (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalGlobalMinus_cost (2 : Fin 3)).2.1

def nativeInverseFixture : List (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.ThermalNativeStep 3) :=
  [.fixed (.h 0),.ccx 0 1 2,.z 2,.s 1,.sdg 0,.fixed (.t 2),.fixed (.cx 2 1)]

/-- The exact `nativeInverseFixture_legal` invariant under the original hypotheses and resource conventions. -/
theorem nativeInverseFixture_legal : ∀ g∈nativeInverseFixture,Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeLegal g := by
  simp [nativeInverseFixture,Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeLegal,Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeLegal]

example : Qatlib.Concepts.UniformBqp.FiniteGateWord.finiteCodeWordMatrix 3 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeProgram (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeInverse nativeInverseFixture)) =
    Qatlib.Concepts.UniformBqp.FiniteGateWord.finiteCodeWordMatrix 3 (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordAdjoint (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeProgram nativeInverseFixture)) :=
  Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNative_program_inverse_matrix nativeInverseFixture nativeInverseFixture_legal

example : Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeProgram (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeInverse nativeInverseFixture) ≠
    Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordAdjoint (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeProgram nativeInverseFixture) := by decide

example : Qatlib.Concepts.UniformBqp.FiniteGateWord.finiteCodeWordMatrix 3
    (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeProgram (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeInverse (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeExpandCCX nativeInverseFixture))) =
    Qatlib.Concepts.UniformBqp.FiniteGateWord.finiteCodeWordMatrix 3 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeProgram (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeInverse nativeInverseFixture)) :=
  Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNative_expand_inverse_matrix nativeInverseFixture nativeInverseFixture_legal

example (psi : Qatlib.Foundations.PureStateMath.QState (Qatlib.Foundations.PureStateMath.Reg 3)) :
    Qatlib.Foundations.QueryWordCore.Circuit.Run (1 : Matrix (Qatlib.Foundations.PureStateMath.Reg 3) (Qatlib.Foundations.PureStateMath.Reg 3) ℂ)
      (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 3 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeProgram (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeInverse nativeInverseFixture)))
      (Qatlib.Foundations.QueryWordCore.Circuit.Run 1 (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 3 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeProgram nativeInverseFixture)) psi) = psi :=
  (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNative_paid_inverse nativeInverseFixture nativeInverseFixture_legal psi).1

example (psi : Qatlib.Foundations.PureStateMath.QState (Qatlib.Foundations.PureStateMath.Reg 3)) :
    Qatlib.Foundations.QueryWordCore.Circuit.Run (1 : Matrix (Qatlib.Foundations.PureStateMath.Reg 3) (Qatlib.Foundations.PureStateMath.Reg 3) ℂ)
      (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 3 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeProgram (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeInverse
        (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeExpandCCX nativeInverseFixture))))
      (Qatlib.Foundations.QueryWordCore.Circuit.Run 1 (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 3 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeProgram nativeInverseFixture)) psi) = psi := by
  have h := (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNative_paid_inverse (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeExpandCCX nativeInverseFixture)
    (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNative_expand_legal nativeInverseFixture nativeInverseFixture_legal) psi).1
  rw [Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNative_expand_program] at h
  exact h

example : Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeProgramCost nativeInverseFixture = 21 := rfl
example : Qatlib.Foundations.QueryWordCore.Circuit.GateCount (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 3 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeProgram nativeInverseFixture)) = 26 := rfl
example : Qatlib.Foundations.QueryWordCore.Circuit.GateCount (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 3 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeProgram nativeInverseFixture ++
    Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeProgram (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeInverse nativeInverseFixture))) = 52 := rfl
example : Qatlib.Foundations.QueryWordCore.Circuit.GateCount (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 3
    (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeProgram (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeInverse nativeInverseFixture))) = 26 := by
  exact (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNative_paid_inverse nativeInverseFixture nativeInverseFixture_legal
    (Qatlib.Foundations.PureStateMath.Ket (fun _ => false))).2.1

example {n : ℕ} (gs : List (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.ThermalNativeStep n)) (hg : ∀ g∈gs,Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeLegal g)
    (psi : Qatlib.Foundations.PureStateMath.QState (Qatlib.Foundations.PureStateMath.Reg n)) :
    Qatlib.Foundations.QueryWordCore.Circuit.Run (1 : Matrix (Qatlib.Foundations.PureStateMath.Reg n) (Qatlib.Foundations.PureStateMath.Reg n) ℂ)
      (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit n (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeProgram (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeInverse (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeExpandCCX gs)))) psi =
      Qatlib.Foundations.QueryWordCore.Circuit.Run 1 (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit n (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeProgram (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeInverse gs))) psi :=
  Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNative_expand_inverse_run gs hg psi

-- Actual compute/four-T/same-compute reflection: all-zero controls get -1.
example (spectator : Bool) :
    Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordRun 7 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalZeroReflection (n:=7) [0,1,2] 3 [4,5])
      (Qatlib.Foundations.PureStateMath.Ket ![false,false,false,false,false,false,spectator]) =
      some ((-1 : ℂ) • Qatlib.Foundations.PureStateMath.Ket ![false,false,false,false,false,false,spectator]) := by
  have h := Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalZeroReflection_public ([0,1,2] : List (Fin 7)) 3 [4,5] (by decide) (by decide)
    ![false,false,false,false,false,false,spectator] (by
      intro w hw
      simp at hw
      rcases hw with rfl | rfl <;> simp) (by rfl)
  simpa [Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalMatch] using h

-- Initially true flag yields the raw opposite phase on zero controls.
example (spectator : Bool) :
    Qatlib.Foundations.QueryWordCore.Circuit.Run (1 : Matrix (Qatlib.Foundations.PureStateMath.Reg 7) (Qatlib.Foundations.PureStateMath.Reg 7) ℂ)
      (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 7 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalZeroReflection (n:=7) [0,1,2] 3 [4,5]))
      (Qatlib.Foundations.PureStateMath.Ket ![false,false,false,true,false,false,spectator]) =
      Qatlib.Foundations.PureStateMath.Ket ![false,false,false,true,false,false,spectator] := by
  have h := Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalZeroReflection_basis_raw ([0,1,2] : List (Fin 7)) 3 [4,5] (by decide) (by decide)
    ![false,false,false,true,false,false,spectator] (by
      intro w hw
      simp at hw
      rcases hw with rfl | rfl <;> simp)
  simpa [Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalMatch] using h

example : Qatlib.Foundations.QueryWordCore.Circuit.GateCount (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 7 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalZeroReflection (n:=7) [0,1,2] 3 [4,5])) = 106 := by
  simpa using (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalZeroReflection_cost ([0,1,2] : List (Fin 7)) 3 [4,5] (by decide)).1

def reflectionUniform14 : List (Fin 28) := [1,2,3,4,5,6,7,8,9,10,11,12,13,14]
def reflectionScratch12 : List (Fin 28) := [16,17,18,19,20,21,22,23,24,25,26,27]

-- Same width-28 source layout: actual H prefix has its full uniform column,
-- including every spectator and returned clean flag/scratch wire.
example (x : Qatlib.Foundations.PureStateMath.Reg 28) (hx : ∀ w : Fin 28,w∉reflectionUniform14 → x w=false) :
    Qatlib.Foundations.QueryWordCore.Circuit.Run (1 : Matrix (Qatlib.Foundations.PureStateMath.Reg 28) (Qatlib.Foundations.PureStateMath.Reg 28) ℂ)
      (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 28 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalUniformHWord reflectionUniform14))
      (Qatlib.Foundations.PureStateMath.Ket (fun _ => false)) x=(1/128:ℂ) := by
  rw [Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalUniformHWord_zero_column reflectionUniform14 (by decide) x (fun _ => false)
    (by intro w hw; rfl),ite_eq_left hx]
  change ((Real.sqrt 2:ℂ)⁻¹)^14=(1/128:ℂ)
  have hp : ((Real.sqrt 2:ℂ)⁻¹)^2=(2:ℂ)⁻¹ := by
    simpa only [pow_two] using Qatlib.Foundations.PureStateMath.inv_sqrt2_mul_self
  rw [show (14:ℕ)=2*7 by decide,pow_mul,hp]
  norm_num

example : Qatlib.Foundations.QueryWordCore.Circuit.GateCount (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 28 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalUniformHWord reflectionUniform14))=14 ∧
    Qatlib.Foundations.QueryWordCore.Circuit.QueryCount (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 28 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalUniformHWord reflectionUniform14))=0 := by
  simpa [reflectionUniform14] using Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalUniformHWord_cost reflectionUniform14

example : Qatlib.Concepts.UniformBqp.FiniteGateWord.finiteCodeWordMatrix 28 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalUniformHWord reflectionUniform14)*
      Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalCleanProjector (15::reflectionScratch12)=
    Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalCleanProjector (15::reflectionScratch12)*
      Qatlib.Concepts.UniformBqp.FiniteGateWord.finiteCodeWordMatrix 28 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalUniformHWord reflectionUniform14) :=
  Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalUniformHWord_clean_commute reflectionUniform14 (15::reflectionScratch12)
    (by decide) (by simp [List.disjoint_left,reflectionUniform14,reflectionScratch12])

-- The actual positive source's Y cell contains 510 of its 2^14 internal uniform-register values.
example : (∑ x : Qatlib.Foundations.PureStateMath.Reg 14,if 8176≤Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalBitValue (List.ofFn x) ∧
    Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalBitValue (List.ofFn x)<8686 then (1:ℂ) else 0)=510 := by
  have h := Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalUniformBits_interval_sum 14 8176 8686 (by decide) (by decide)
  norm_num only at h
  exact h

example : (∑ x : Qatlib.Foundations.PureStateMath.Reg 0,if 0≤Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalBitValue (List.ofFn x) ∧
    Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalBitValue (List.ofFn x)<1 then (1:ℂ) else 0)=1 := by
  simpa using Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalUniformBits_interval_sum 0 0 1 (by decide) (by decide)

-- The actual positive source instance's width-28 reflection, paid in full.
example : Qatlib.Foundations.QueryWordCore.Circuit.GateCount (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 28
    (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalZeroReflection reflectionUniform14 15 reflectionScratch12)) = 810 := by
  simpa [reflectionUniform14] using
    (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalZeroReflection_cost reflectionUniform14 15 reflectionScratch12 (by decide)).1

example : Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordRun 28 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalZeroReflection reflectionUniform14 15 reflectionScratch12)
    (Qatlib.Foundations.PureStateMath.Ket (fun _ => false)) = some ((-1 : ℂ) • Qatlib.Foundations.PureStateMath.Ket (fun _ => false)) := by
  have h := Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalZeroReflection_public reflectionUniform14 15 reflectionScratch12 (by decide) (by decide)
    (fun _ => false) (by intro w hw; rfl) (by rfl)
  simpa [reflectionUniform14,Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalMatch] using h

example {n : ℕ} (w : Fin n) :
    Qatlib.Concepts.UniformBqp.FiniteGateWord.finiteCodeWordMatrix n (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordAdjoint (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalZWord w.val)) =
      Qatlib.Concepts.UniformBqp.FiniteGateWord.finiteCodeWordMatrix n (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalZWord w.val) ∧
    (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordAdjoint (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalZWord w.val)).length=4 := Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalZWord_inverse_transport w

example {n : ℕ} (cs : List (Fin n)) (flag : Fin n) (ws : List (Fin n))
    (hn : (cs++flag::ws).Nodup) (hlen : cs.length ≤ ws.length+2) (psi : Qatlib.Foundations.PureStateMath.QState (Qatlib.Foundations.PureStateMath.Reg n))
    (hc : ∀ x : Qatlib.Foundations.PureStateMath.Reg n, (¬(x flag=false ∧ ∀ w∈ws,x w=false)) → psi x=0) :
    Qatlib.Foundations.QueryWordCore.Circuit.Run (1 : Matrix (Qatlib.Foundations.PureStateMath.Reg n) (Qatlib.Foundations.PureStateMath.Reg n) ℂ) (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit n (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalZeroReflection cs flag ws)) psi =
      fun x => (if ∀ c∈cs,x c=false then (-1 : ℂ) else 1)*psi x :=
  Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalZeroReflection_uniform cs flag ws hn hlen psi hc

def cmpThree : List (Fin 7 × Bool) := [(0,false),(1,true),(2,true)]
def cmpOne : List (Fin 7 × Bool) := [(0,false),(1,false),(2,true)]
def cmpZero : List (Fin 7 × Bool) := [(0,false),(1,false),(2,false)]

-- The native inverse is taken before CCX lowering, as in the actual source.
example : Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeProgram (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeInterval false cmpOne false cmpThree 3 [4])=
    Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalIntervalWord false cmpOne false cmpThree 3 [4] :=
  Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeInterval_lower false cmpOne false cmpThree 3 [4]

example : Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeProgram (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeInverse
    (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeInterval false cmpOne false cmpThree 3 [4])) ≠
    Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordAdjoint (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalIntervalWord false cmpOne false cmpThree 3 [4]) := by decide +kernel

example : Qatlib.Concepts.UniformBqp.FiniteGateWord.finiteCodeWordMatrix 7 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeProgram (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeInverse
    (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeInterval false cmpOne false cmpThree 3 [4]))) =
    Qatlib.Concepts.UniformBqp.FiniteGateWord.finiteCodeWordMatrix 7 (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordAdjoint (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalIntervalWord false cmpOne false cmpThree 3 [4])) :=
  Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeInterval_inverse_matrix false cmpOne false cmpThree 3 [4] (by rfl) (by decide) (by decide)

-- Input data 010 lies in [1,3). The negative quarter-turn sign remains,
-- with both flag and scratch restored and an independent spectator.
example (spectator : Bool) :
    Qatlib.Foundations.QueryWordCore.Circuit.Run (1 : Matrix (Qatlib.Foundations.PureStateMath.Reg 7) (Qatlib.Foundations.PureStateMath.Reg 7) ℂ) (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 7 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeProgram
      (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeIntervalSelectY false cmpOne false cmpThree 3 6 [4])))
      (Qatlib.Foundations.PureStateMath.Ket ![false,true,false,false,false,spectator,true]) =
      (-1:ℂ) • Qatlib.Foundations.PureStateMath.Ket ![false,true,false,false,false,spectator,false] := by
  have h := Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeIntervalSelectY_basis false cmpOne false cmpThree 3 6 [4]
    (by rfl) (by decide) (by decide) (by decide) (by decide)
    ![false,true,false,false,false,spectator,true] (by simp) (by simp)
  rw [h]
  change (-1:ℂ) • Qatlib.Foundations.PureStateMath.Ket
    (Function.update ![false,true,false,false,false,spectator,true] (6 : Fin 7) false)=_
  congr 2
  funext i
  fin_cases i <;> simp

example : Qatlib.Foundations.QueryWordCore.Circuit.GateCount (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 7 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeProgram
    (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeIntervalSelectY false cmpOne false cmpThree 3 6 [4])))=245 := by
  rw [(Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeIntervalSelectY_cost false cmpOne false cmpThree 3 6 [4]).1]
  have h : Qatlib.Foundations.QueryWordCore.Circuit.GateCount (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 7 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalIntervalWord false cmpOne false cmpThree 3 [4]))=119 := by
    simpa [cmpOne,cmpThree,Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalLessCost] using
      (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalIntervalWord_cost false cmpOne false cmpThree 3 [4] (by rfl) (by decide)).1
  rw [h]

example (spectator : Bool) :
    Qatlib.Foundations.QueryWordCore.Circuit.Run (1 : Matrix (Qatlib.Foundations.PureStateMath.Reg 7) (Qatlib.Foundations.PureStateMath.Reg 7) ℂ) (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 7 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeProgram
      (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeIntervalPhase false cmpOne false cmpThree 3 [4] 2)))
      (Qatlib.Foundations.PureStateMath.Ket ![false,true,false,false,false,spectator,true]) =
      (-1:ℂ) • Qatlib.Foundations.PureStateMath.Ket ![false,true,false,false,false,spectator,true] := by
  have h := Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeIntervalPhase_basis false cmpOne false cmpThree 3 [4] 2
    (by rfl) (by decide) (by decide) (by decide)
    ![false,true,false,false,false,spectator,true] (by simp) (by simp)
  simpa [cmpOne,cmpThree,Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalCutoff,Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalBitValue,Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalFlagPhaseValue] using h

example : Qatlib.Foundations.QueryWordCore.Circuit.GateCount (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 7 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeProgram
    (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeIntervalPhase false cmpOne false cmpThree 3 [4] 2)))=242 := by
  rw [(Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalNativeIntervalPhase_cost false cmpOne false cmpThree 3 [4] 2).1]
  have h : Qatlib.Foundations.QueryWordCore.Circuit.GateCount (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 7 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalIntervalWord false cmpOne false cmpThree 3 [4]))=119 := by
    simpa [cmpOne,cmpThree,Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalLessCost] using
      (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalIntervalWord_cost false cmpOne false cmpThree 3 [4] (by rfl) (by decide)).1
  rw [h]
  norm_num

example : Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalCutoff false cmpThree = 3 := rfl
example : Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalCutoff false cmpOne = 1 := rfl
example : Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalCutoff true cmpZero = 8 := rfl

-- Binary 010 < 011: the complete actual word flips a dirty target, returns
-- every work bit, and keeps the arbitrary spectator with exact phase.
example (spectator : Bool) :
    Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordRun 7 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalComparatorWord false cmpThree 3 [4,5])
      (Qatlib.Foundations.PureStateMath.Ket ![false,true,false,true,false,false,spectator]) =
      some (Qatlib.Foundations.PureStateMath.Ket ![false,true,false,false,false,false,spectator]) := by
  have h := Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalComparatorWord_public false cmpThree 3 [4,5] (by decide) (by decide)
    ![false,true,false,true,false,false,spectator] (by
      intro w hw
      simp at hw
      rcases hw with rfl | rfl <;> simp)
  rw [h]
  congr 2
  funext i
  fin_cases i <;> simp [cmpThree,Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalBitValue]

example : Qatlib.Foundations.QueryWordCore.Circuit.GateCount (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 7 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalComparatorWord false cmpThree 3 [4,5])) = 68 := by
  simpa [cmpThree,Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalLessCost] using (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalComparatorWord_cost false cmpThree 3 [4,5] (by decide)).1

-- Upper endpoint is the literal paid X, even when all input bits are one.
example (spectator : Bool) :
    Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordRun 7 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalComparatorWord true cmpZero 3 [4,5])
      (Qatlib.Foundations.PureStateMath.Ket ![true,true,true,true,false,false,spectator]) =
      some (Qatlib.Foundations.PureStateMath.Ket ![true,true,true,false,false,false,spectator]) := by
  have h := Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalComparatorWord_public true cmpZero 3 [4,5] (by decide) (by decide)
    ![true,true,true,true,false,false,spectator] (by
      intro w hw
      simp at hw
      rcases hw with rfl | rfl <;> simp)
  rw [h]
  congr 2
  funext i
  fin_cases i <;> simp [cmpZero,Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalBitValue]

example : Qatlib.Foundations.QueryWordCore.Circuit.GateCount (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 7 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalComparatorWord true cmpZero 3 [4,5])) = 1 := rfl

example (psi : Qatlib.Foundations.PureStateMath.QState (Qatlib.Foundations.PureStateMath.Reg 1)) :
    Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordRun 1 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalComparatorWord false ([] : List (Fin 1 × Bool)) 0 []) psi = some psi := by
  simp [Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalComparatorWord,Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalLessWord,Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordRun,Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordLegal,Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit]

-- The same data register and actual upper-then-lower words give [1,3).
example (spectator : Bool) :
    Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordRun 7 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalIntervalWord false cmpOne false cmpThree 3 [4,5])
      (Qatlib.Foundations.PureStateMath.Ket ![false,true,false,true,false,false,spectator]) =
      some (Qatlib.Foundations.PureStateMath.Ket ![false,true,false,false,false,false,spectator]) := by
  have h := Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalIntervalWord_public false cmpOne false cmpThree 3 [4,5]
    (by rfl) (by decide) (by decide) (by decide)
    ![false,true,false,true,false,false,spectator] (by
      intro w hw
      simp at hw
      rcases hw with rfl | rfl <;> simp)
  rw [h]
  congr 2
  funext i
  fin_cases i <;> simp [cmpOne,cmpThree,Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalBitValue,Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalCutoff]

example : Qatlib.Foundations.QueryWordCore.Circuit.GateCount (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 7 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalIntervalWord false cmpOne false cmpThree 3 [4,5])) = 119 := by
  simpa [cmpOne,cmpThree,Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalLessCost] using
    (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalIntervalWord_cost false cmpOne false cmpThree 3 [4,5] (by rfl) (by decide)).1

example (spectator : Bool) :
    Qatlib.Foundations.QueryWordCore.Circuit.Run (1 : Matrix (Qatlib.Foundations.PureStateMath.Reg 7) (Qatlib.Foundations.PureStateMath.Reg 7) ℂ)
      (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 7 (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordAdjoint (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalIntervalWord false cmpOne false cmpThree 3 [4,5])))
      (Qatlib.Foundations.PureStateMath.Ket ![false,true,false,true,false,false,spectator]) =
      Qatlib.Foundations.PureStateMath.Ket ![false,true,false,false,false,false,spectator] := by
  have h := Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalIntervalWord_adjoint false cmpOne false cmpThree 3 [4,5]
    (by rfl) (by decide) (by decide) (by decide)
    ![false,true,false,true,false,false,spectator] (by
      intro w hw
      simp at hw
      rcases hw with rfl | rfl <;> simp)
  rw [h]
  congr 1
  funext i
  fin_cases i <;> simp [cmpOne,cmpThree,Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalBitValue,Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalCutoff]

-- Empty numeric interval performs the full paid word and returns the state.
example (spectator : Bool) :
    Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordRun 7 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalIntervalWord false cmpThree false cmpThree 3 [4,5])
      (Qatlib.Foundations.PureStateMath.Ket ![false,true,false,true,false,false,spectator]) =
      some (Qatlib.Foundations.PureStateMath.Ket ![false,true,false,true,false,false,spectator]) := by
  have h := Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalIntervalWord_public false cmpThree false cmpThree 3 [4,5]
    (by rfl) (by decide) (by decide) (by decide)
    ![false,true,false,true,false,false,spectator] (by
      intro w hw
      simp at hw
      rcases hw with rfl | rfl <;> simp)
  rw [h]
  congr 2
  funext i
  fin_cases i <;> simp [cmpThree,Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalBitValue,Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalCutoff]

example {n : ℕ} (loFull : Bool) (lo : List (Fin n × Bool)) (hiFull : Bool)
    (hi : List (Fin n × Bool)) (t : Fin n) (ws : List (Fin n))
    (hw : lo.map Prod.fst=hi.map Prod.fst) (hn : (hi.map Prod.fst++t::ws).Nodup)
    (hlen : hi.length ≤ ws.length+2) (ho : Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalCutoff loFull lo ≤ Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalCutoff hiFull hi)
    (psi : Qatlib.Foundations.PureStateMath.QState (Qatlib.Foundations.PureStateMath.Reg n)) (hc : ∀ x : Qatlib.Foundations.PureStateMath.Reg n, (¬∀ w∈ws,x w=false) → psi x=0) :
    Qatlib.Foundations.QueryWordCore.Circuit.Run (1 : Matrix (Qatlib.Foundations.PureStateMath.Reg n) (Qatlib.Foundations.PureStateMath.Reg n) ℂ)
      (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit n (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalIntervalWord loFull lo hiFull hi t ws)) psi =
      ∑ x : Qatlib.Foundations.PureStateMath.Reg n, psi x • Qatlib.Foundations.PureStateMath.Ket (Function.update x t
        (x t ^^ decide (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalCutoff loFull lo ≤ Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalBitValue (hi.map (fun p => x p.1)) ∧
          Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalBitValue (hi.map (fun p => x p.1)) < Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalCutoff hiFull hi))) :=
  Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalIntervalWord_coherent loFull lo hiFull hi t ws hw hn hlen ho psi hc

-- Required-zero bits are coherent X masks, then fully paid uncomputed.
example (spectator : Bool) :
    Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordRun 7 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalMaskedX (n:=7) [0,1,2] [0,2] 3 [4,5])
      (Qatlib.Foundations.PureStateMath.Ket ![false,true,false,true,false,false,spectator]) =
      some (Qatlib.Foundations.PureStateMath.Ket ![false,true,false,false,false,false,spectator]) := by
  have h := Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalMaskedX_public ([0,1,2] : List (Fin 7)) [0,2] 3 [4,5]
    (by decide) (by decide) (by decide) (by decide)
    ![false,true,false,true,false,false,spectator] (by
      intro w hw
      simp at hw
      rcases hw with rfl | rfl <;> simp)
  rw [h]
  congr 2
  funext i
  fin_cases i <;> simp [Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalMatch]

example : Qatlib.Foundations.QueryWordCore.Circuit.GateCount (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 7 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalMaskedX (n:=7) [0,1,2] [0,2] 3 [4,5])) = 49 := by
  exact (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalMaskedX_cost ([0,1,2] : List (Fin 7)) [0,2] 3 [4,5] (by decide)).1

example {n : ℕ} (cs zeros : List (Fin n)) (t : Fin n) (ws : List (Fin n))
    (hn : (cs ++ t::ws).Nodup) (hz : zeros.Nodup) (hs : ∀ w∈zeros,w∈cs)
    (hlen : cs.length ≤ ws.length+2) (psi : Qatlib.Foundations.PureStateMath.QState (Qatlib.Foundations.PureStateMath.Reg n))
    (hc : ∀ x : Qatlib.Foundations.PureStateMath.Reg n, (¬∀ w∈ws,x w=false) → psi x=0) :
    Qatlib.Foundations.QueryWordCore.Circuit.Run (1 : Matrix (Qatlib.Foundations.PureStateMath.Reg n) (Qatlib.Foundations.PureStateMath.Reg n) ℂ) (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit n (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalMaskedX cs zeros t ws)) psi =
      ∑ x : Qatlib.Foundations.PureStateMath.Reg n, psi x • Qatlib.Foundations.PureStateMath.Ket
        (Function.update x t (x t ^^ Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalMatch cs zeros x)) :=
  Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalMaskedX_coherent cs zeros t ws hn hz hs hlen psi hc

-- The actual recursive comparator macro, with dirty target, extra work and
-- an untouched spectator. All allocated scratch bits are restored to zero.
example (spectator : Bool) :
    Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordRun 7 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalMultiX (n:=7) [0,1,2] 3 [4,5])
      (Qatlib.Foundations.PureStateMath.Ket ![true,true,true,true,false,false,spectator]) =
      some (Qatlib.Foundations.PureStateMath.Ket ![true,true,true,false,false,false,spectator]) := by
  have h := Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalMultiX_public ([0,1,2] : List (Fin 7)) 3 [4,5]
    (by decide) (by decide) ![true,true,true,true,false,false,spectator] (by
      intro w hw
      simp at hw
      rcases hw with rfl | rfl <;> simp)
  rw [h]
  congr 2
  funext i
  fin_cases i <;> simp [Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalControl]

example : Qatlib.Foundations.QueryWordCore.Circuit.GateCount (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 7 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalMultiX (n:=7) [0,1,2] 3 [4,5])) = 45 := by
  exact (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalMultiX_cost ([0,1,2] : List (Fin 7)) 3 [4,5] (by decide)).1

example : Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordLegal 4 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalMultiX (n:=4) [0,1,2] 3 []) = false := by
  simp [Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalMultiX,Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordLegal,Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeLegal]

example {n : ℕ} (cs : List (Fin n)) (t : Fin n) (ws : List (Fin n))
    (hshort : ws.length+2 < cs.length) (psi : Qatlib.Foundations.PureStateMath.QState (Qatlib.Foundations.PureStateMath.Reg n)) :
    Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordRun n (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalMultiX cs t ws) psi = none := by
  simp only [Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordRun,Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalMultiX_insufficient cs t ws hshort,Bool.false_eq_true,
    ↓reduceIte]

example {n : ℕ} (cs : List (Fin n)) (t : Fin n) (ws : List (Fin n))
    (hn : (cs ++ t::ws).Nodup) (hlen : cs.length ≤ ws.length+2) (psi : Qatlib.Foundations.PureStateMath.QState (Qatlib.Foundations.PureStateMath.Reg n))
    (hc : ∀ x : Qatlib.Foundations.PureStateMath.Reg n, (¬∀ w∈ws,x w=false) → psi x=0) :
    Qatlib.Foundations.QueryWordCore.Circuit.Run (1 : Matrix (Qatlib.Foundations.PureStateMath.Reg n) (Qatlib.Foundations.PureStateMath.Reg n) ℂ) (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit n (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalMultiX cs t ws)) psi =
      ∑ x : Qatlib.Foundations.PureStateMath.Reg n, psi x • Qatlib.Foundations.PureStateMath.Ket
        (Function.update x t (x t ^^ Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalControl cs x)) :=
  Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalMultiX_coherent cs t ws hn hlen psi hc

-- Literal exported macro: no accepting-block restriction or hidden phase.
example (n : ℕ) (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (psi : Qatlib.Foundations.PureStateMath.QState (Qatlib.Foundations.PureStateMath.Reg n)) :
    Qatlib.Foundations.QueryWordCore.Circuit.Run (1 : Matrix (Qatlib.Foundations.PureStateMath.Reg n) (Qatlib.Foundations.PureStateMath.Reg n) ℂ)
      (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit n (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalToffoliWord a.val b.val t.val)) psi =
      ∑ x : Qatlib.Foundations.PureStateMath.Reg n, psi x • Qatlib.Foundations.PureStateMath.Ket
        (Function.update x t (x t ^^ (x a && x b))) :=
  Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalToffoliWord_coherent n a b t hab hat hbt psi

-- A dirty target flips back to zero; the arbitrary fourth wire is retained.
example (spectator : Bool) :
    Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordRun 4 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalToffoliWord 0 1 2)
      (Qatlib.Foundations.PureStateMath.Ket ![true,true,true,spectator]) =
      some (Qatlib.Foundations.PureStateMath.Ket ![true,true,false,spectator]) := by
  have h := (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalToffoliWord_exact 4 (0 : Fin 4) 1 2 (by decide)
    (by decide) (by decide) ![true,true,true,spectator]).1
  have hu : Function.update ![true, true, true, spectator] (2 : Fin 4) false =
      ![true, true, false, spectator] := by
    funext i
    fin_cases i <;> simp
  simpa [hu] using h

example : Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordLegal 3 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalToffoliWord 0 0 2) = false := rfl
example : Qatlib.Foundations.QueryWordCore.Circuit.GateCount (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 4 (Qatlib.Concepts.UniformBqp.FiniteGateWord.FiniteThermalCircuits.thermalToffoliWord 0 1 2)) = 15 := rfl

-- Literal original exponential CP branch at the physical positive sign.
example {L d : ℕ} (F : Qatlib.Papers.ThermalDrift26.ThermalSampling.ReflectionFamily L d) (p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Fin L))
    (tau : ℝ) (j : Fin L) (rho : Qatlib.Foundations.PureStateMath.Operator d) :
    (Qatlib.Papers.ThermalDrift26.ThermalSampling.idealInstrument F p (Real.tanh (tau / 2))).branch (j, true) rho =
      ((p.prob j / (2 * Real.cosh tau) : ℝ) : ℂ) •
        (NormedSpace.exp (((-tau / 2 : ℝ) : ℂ) • F.sigma j) * rho *
          NormedSpace.exp (((-tau / 2 : ℝ) : ℂ) • F.sigma j)) :=
  Qatlib.Papers.ThermalDrift26.ThermalSampling.idealInstrument_branch_thermal F p tau j true rho

-- Opposite sign, including negative tau; no hidden positivity assumption.
example {L d : ℕ} (F : Qatlib.Papers.ThermalDrift26.ThermalSampling.ReflectionFamily L d) (p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Fin L))
    (tau : ℝ) (j : Fin L) (rho : Qatlib.Foundations.PureStateMath.Operator d) :
    (Qatlib.Papers.ThermalDrift26.ThermalSampling.idealInstrument F p (Real.tanh (tau / 2))).branch (j, false) rho =
      ((p.prob j / (2 * Real.cosh tau) : ℝ) : ℂ) •
        (NormedSpace.exp (((tau / 2 : ℝ) : ℂ) • F.sigma j) * rho *
          NormedSpace.exp (((tau / 2 : ℝ) : ℂ) • F.sigma j)) :=
  Qatlib.Papers.ThermalDrift26.ThermalSampling.idealInstrument_branch_thermal F p tau j false rho

example (L n : ℕ) (negative : Fin L → Bool) (word : Fin L → Fin n → Fin 4)
    (p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Fin L)) (tau : ℝ) (rho : Qatlib.Foundations.PureStateMath.DensityOperator (2 ^ n)) (j : Fin L) :
    ∑ b : Bool, (Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw (Qatlib.Papers.ThermalDrift26.ThermalSampling.signedPauliFamily L n negative word) p
      (Real.tanh (tau / 2)) rho).prob (j, b) = p.prob j :=
  Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw_index _ p _ rho j

example {L N d : ℕ} (F : Qatlib.Papers.ThermalDrift26.ThermalSampling.ReflectionFamily L d) (p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Fin L)) (tau : ℝ)
    (w : Fin N → Fin L × Bool) (rho : Qatlib.Foundations.PureStateMath.DensityOperator d)
    (reference : (Fin N → Fin L × Bool) → Qatlib.Foundations.PureStateMath.DensityOperator d) :
    ((Qatlib.Papers.ThermalDrift26.ThermalSampling.pathBornLaw F p (Real.tanh (tau / 2)) N rho).prob w : ℂ) •
      (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathBornState F p (Real.tanh (tau / 2)) N rho reference w).val =
      ((∏ k : Fin N, p.prob (w k).1 / (2 * Real.cosh tau) : ℝ) : ℂ) •
        (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathKraus (fun o : Fin L × Bool => Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalStep F tau o.1 o.2) N w * rho.val *
          (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathKraus (fun o : Fin L × Bool => Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalStep F tau o.1 o.2) N w)ᴴ) := by
  rw [Qatlib.Papers.ThermalDrift26.ThermalSampling.pathBornState_branch, Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument_branch_thermal]

-- Literal Kraus completeness type: every sign, every original index, no
-- postulated channel certificate and no nonzero-probability side condition.
example {L d : ℕ} (F : Qatlib.Papers.ThermalDrift26.ThermalSampling.ReflectionFamily L d) (p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Fin L)) (a : ℝ) :
    ∑ o : Fin L × Bool, (Qatlib.Papers.ThermalDrift26.ThermalSampling.sourceKraus F p a o)ᴴ * Qatlib.Papers.ThermalDrift26.ThermalSampling.sourceKraus F p a o = 1 :=
  Qatlib.Papers.ThermalDrift26.ThermalSampling.sourceKraus_complete F p a

example {L d : ℕ} (F : Qatlib.Papers.ThermalDrift26.ThermalSampling.ReflectionFamily L d) (p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Fin L)) (a : ℝ)
    (rho : Qatlib.Foundations.PureStateMath.DensityOperator d) (j : Fin L) :
    ∑ b : Bool, (Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw F p a rho).prob (j, b) = p.prob j :=
  Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw_index F p a rho j

private def xzFamily : Qatlib.Papers.ThermalDrift26.ThermalSampling.ReflectionFamily 2 2 where
  sigma := fun j => Qatlib.Concepts.ChannelTheory.Stinespring.pauliMatrix (if j = 0 then 0 else 2)
  hermitian := fun j => Qatlib.Concepts.PauliClifford.ExactRank.pauliMatrix_conjTranspose (if j = 0 then 0 else 2)
  square := fun j => Qatlib.Concepts.PauliClifford.ExactRank.pauliMatrix_mul_self (if j = 0 then 0 else 2)

private def halfLaw : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Fin 2) where
  prob := fun _ => 1 / 2
  nonneg := fun _ => by norm_num
  sum_one := by norm_num [Fin.sum_univ_two]

private def mixed : Qatlib.Foundations.PureStateMath.DensityOperator 2 :=
  ⟨Matrix.diagonal (fun _ : Fin 2 => ((1 / 2 : ℝ) : ℂ)), by
    constructor
    · rw [Matrix.posSemidef_diagonal_iff]
      intro i
      exact_mod_cast (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    · norm_num [Matrix.trace_diagonal, Fin.sum_univ_two]⟩

private def forward : Fin 2 → Fin 2 × Bool := fun k => if k = 0 then (0,true) else (1,true)

private def forwardBlock : Qatlib.Foundations.PureStateMath.Operator 2 :=
  !![(49/2080 : ℂ), -(63/8450 : ℂ); -(63/8450 : ℂ), (81/2080 : ℂ)]

/-- The exact `forward_branch` invariant under the original hypotheses and resource conventions. -/
private theorem forward_branch : (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument xzFamily halfLaw (1/8) 2).branch forward mixed.val =
    forwardBlock := by
  rw [Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument_branch_succ, Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument_branch_succ]
  simp only [Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument_branch, Qatlib.Papers.ThermalDrift26.ThermalSampling.pathKraus, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  rw [Qatlib.Papers.ThermalDrift26.ThermalSampling.idealInstrument_branch_weak, Qatlib.Papers.ThermalDrift26.ThermalSampling.idealInstrument_branch_weak]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [forward, forwardBlock, Qatlib.Papers.ThermalDrift26.ThermalSampling.weakOperator, xzFamily, halfLaw, mixed,
      Qatlib.Concepts.ChannelTheory.Stinespring.pauliMatrix_zero, Qatlib.Concepts.ChannelTheory.Stinespring.pauliMatrix_two, Qatlib.Concepts.ChannelTheory.Stinespring.pauliX, Qatlib.Concepts.ChannelTheory.Stinespring.pauliZ, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]

example : (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathBornLaw xzFamily halfLaw (1/8) 2 mixed).prob forward = 1 / 16 := by
  change Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument xzFamily halfLaw (1/8) 2) mixed.val forward = _
  rw [Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb, forward_branch]
  norm_num [forwardBlock, Matrix.trace, Fin.sum_univ_two]

-- A genuinely positive thermal parameter, rather than only the tau=0 law.
-- tanh(log 3)=4/5 is exact; the noncommuting X/Z path is still physical.
/-- The exact `tanh_positive_test` invariant under the original hypotheses and resource conventions. -/
private theorem tanh_positive_test : Real.tanh ((2 * Real.log 3) / 2) = 4 / 5 := by
  have ht : (2 * Real.log 3) / 2 = Real.log 3 := by ring
  rw [ht, Real.tanh_eq, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  norm_num

example : (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathBornLaw xzFamily halfLaw (Real.tanh ((2 * Real.log 3) / 2)) 2 mixed).prob forward =
    1 / 16 := by
  rw [tanh_positive_test]
  change Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument xzFamily halfLaw (4/5) 2) mixed.val forward = _
  rw [Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb, Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument_branch_succ, Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument_branch_succ]
  simp only [Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument_branch, Qatlib.Papers.ThermalDrift26.ThermalSampling.pathKraus, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  rw [Qatlib.Papers.ThermalDrift26.ThermalSampling.idealInstrument_branch_weak, Qatlib.Papers.ThermalDrift26.ThermalSampling.idealInstrument_branch_weak]
  norm_num [forward, Qatlib.Papers.ThermalDrift26.ThermalSampling.weakOperator, xzFamily, halfLaw, mixed,
    Qatlib.Concepts.ChannelTheory.Stinespring.pauliMatrix_zero, Qatlib.Concepts.ChannelTheory.Stinespring.pauliMatrix_two, Qatlib.Concepts.ChannelTheory.Stinespring.pauliX, Qatlib.Concepts.ChannelTheory.Stinespring.pauliZ, Matrix.trace,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]

-- Path-grouping consumers are checked directly in this test module.

private def signedSigma (j : Fin 3) : Qatlib.Foundations.PureStateMath.Operator 2 :=
  if j = 0 then 1 else if j = 1 then -1 else -(Qatlib.Concepts.ChannelTheory.Stinespring.pauliMatrix 1)

private def signedFamily : Qatlib.Papers.ThermalDrift26.ThermalSampling.ReflectionFamily 3 2 where
  sigma := signedSigma
  hermitian := by
    intro j
    fin_cases j
    · change (1 : Qatlib.Foundations.PureStateMath.Operator 2)ᴴ = 1
      simp
    · change (-(1 : Qatlib.Foundations.PureStateMath.Operator 2))ᴴ = -1
      simp
    · change (-(Qatlib.Concepts.ChannelTheory.Stinespring.pauliMatrix 1))ᴴ = -(Qatlib.Concepts.ChannelTheory.Stinespring.pauliMatrix 1)
      rw [Matrix.conjTranspose_neg, Qatlib.Concepts.PauliClifford.ExactRank.pauliMatrix_conjTranspose]
  square := by
    intro j
    fin_cases j
    · change (1 : Qatlib.Foundations.PureStateMath.Operator 2) * 1 = 1
      simp
    · change (-(1 : Qatlib.Foundations.PureStateMath.Operator 2)) * -1 = 1
      simp
    · change (-(Qatlib.Concepts.ChannelTheory.Stinespring.pauliMatrix 1)) * -(Qatlib.Concepts.ChannelTheory.Stinespring.pauliMatrix 1) = 1
      rw [neg_mul_neg, Qatlib.Concepts.PauliClifford.ExactRank.pauliMatrix_mul_self]

private def zeroLaw : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Fin 3) where
  prob := ![(1/3 : ℝ), 0, 2/3]
  nonneg := fun j => by fin_cases j <;> norm_num
  sum_one := by
    rw [Fin.sum_univ_three]
    change (1/3 : ℝ) + 0 + 2/3 = 1
    norm_num

example (a : ℝ) (rho : Qatlib.Foundations.PureStateMath.DensityOperator 2) (b : Bool) :
    (Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw signedFamily zeroLaw a rho).prob (1,b) = 0 := by
  change Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (Qatlib.Papers.ThermalDrift26.ThermalSampling.idealInstrument signedFamily zeroLaw a) rho.val (1,b) = 0
  rw [Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb, Qatlib.Papers.ThermalDrift26.ThermalSampling.idealInstrument_branch_weak]
  simp [zeroLaw]

-- Positive-temperature identity coin: probability is not forced to one half.
example : (Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw signedFamily zeroLaw (1/8) mixed).prob (0,true) = 49/390 := by
  simp only [Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw, Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb]
  rw [Qatlib.Papers.ThermalDrift26.ThermalSampling.idealInstrument_branch_weak]
  norm_num [Qatlib.Papers.ThermalDrift26.ThermalSampling.weakOperator, signedFamily, signedSigma, zeroLaw, mixed, Matrix.trace,
    Fin.sum_univ_two, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]

-- These are conditional one-step identities for an arbitrary legal live
-- state, with the actual CP-derived probabilities and original index law.
example {L d : ℕ} (F : Qatlib.Papers.ThermalDrift26.ThermalSampling.ReflectionFamily L d) (p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Fin L)) (tau : ℝ)
    (rho : Qatlib.Foundations.PureStateMath.DensityOperator d) (j : Fin L) :
    (Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw F p (Real.tanh (tau / 2)) rho).prob (j,true) =
      p.prob j / 2 * (1 - Real.tanh tau * (Matrix.trace (F.sigma j * rho.val)).re) := by
  rw [Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw_sign_thermal]
  simp only [reduceIte, Qatlib.Papers.ThermalDrift26.ThermalSampling.reflectionExpectation, sub_eq_add_neg, neg_mul, one_mul]

example {L d : ℕ} (F : Qatlib.Papers.ThermalDrift26.ThermalSampling.ReflectionFamily L d) (p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Fin L)) (tau : ℝ)
    (rho : Qatlib.Foundations.PureStateMath.DensityOperator d) :
    ∑ o : Fin L × Bool, ((Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw F p (Real.tanh (tau / 2)) rho).prob o : ℂ) •
      ((Qatlib.Papers.ThermalDrift26.ThermalSampling.logStep F tau o - Qatlib.Papers.ThermalDrift26.ThermalSampling.logDrift F p tau rho) * (Qatlib.Papers.ThermalDrift26.ThermalSampling.logStep F tau o - Qatlib.Papers.ThermalDrift26.ThermalSampling.logDrift F p tau rho)) =
        ((tau ^ 2 : ℝ) : ℂ) • (1 : Qatlib.Foundations.PureStateMath.Operator d) - Qatlib.Papers.ThermalDrift26.ThermalSampling.logDrift F p tau rho * Qatlib.Papers.ThermalDrift26.ThermalSampling.logDrift F p tau rho :=
  Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw_logStep_covariance F p tau rho

private def zeroQubit : Qatlib.Foundations.PureStateMath.DensityOperator 2 :=
  ⟨Matrix.diagonal (fun k : Fin 2 => if k = 0 then (1 : ℂ) else 0), by
    constructor
    · rw [Matrix.posSemidef_diagonal_iff]
      intro k
      split <;> norm_num
    · norm_num [Matrix.trace_diagonal, Fin.sum_univ_two]⟩

-- Nonzero state-dependent bias: on |0><0|, Z has expectation one.
-- This checks the physical sign, the half-temperature parameter and p_Z=1/2.
example : (Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw xzFamily halfLaw (Real.tanh ((2 * Real.log 3) / 2)) zeroQubit).prob (1,true) =
    1 / 164 := by
  rw [tanh_positive_test, Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw_sign_weak]
  norm_num [halfLaw, Qatlib.Papers.ThermalDrift26.ThermalSampling.reflectionExpectation, zeroQubit, xzFamily, Qatlib.Concepts.ChannelTheory.Stinespring.pauliMatrix_two,
    Qatlib.Concepts.ChannelTheory.Stinespring.pauliZ, Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply]

example : (Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw xzFamily halfLaw (Real.tanh ((2 * Real.log 3) / 2)) zeroQubit).prob (1,false) =
    81 / 164 := by
  rw [tanh_positive_test, Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw_sign_weak]
  norm_num [halfLaw, Qatlib.Papers.ThermalDrift26.ThermalSampling.reflectionExpectation, zeroQubit, xzFamily, Qatlib.Concepts.ChannelTheory.Stinespring.pauliMatrix_two,
    Qatlib.Concepts.ChannelTheory.Stinespring.pauliZ, Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply]

example : Qatlib.Papers.ThermalDrift26.ThermalSampling.logDrift xzFamily halfLaw (2 * Real.log 3) zeroQubit =
    ((40 * Real.log 3 / 41 : ℝ) : ℂ) • pauliZ := by
  have ht : Real.tanh (2 * Real.log 3) = 40 / 41 := by
    rw [← Qatlib.Papers.ThermalDrift26.ThermalSampling.thermal_sign_bias, tanh_positive_test]
    norm_num
  have he : (∑ j : Fin 2,
      ((halfLaw.prob j * Qatlib.Papers.ThermalDrift26.ThermalSampling.reflectionExpectation xzFamily zeroQubit j : ℝ) : ℂ) • xzFamily.sigma j) =
      (1 / 2 : ℂ) • pauliZ := by
    norm_num [Fin.sum_univ_two, halfLaw, Qatlib.Papers.ThermalDrift26.ThermalSampling.reflectionExpectation, zeroQubit, xzFamily,
      Qatlib.Concepts.ChannelTheory.Stinespring.pauliMatrix_zero, Qatlib.Concepts.ChannelTheory.Stinespring.pauliMatrix_two, Qatlib.Concepts.ChannelTheory.Stinespring.pauliX, Qatlib.Concepts.ChannelTheory.Stinespring.pauliZ, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.diagonal_apply]
  rw [Qatlib.Papers.ThermalDrift26.ThermalSampling.logDrift, ht, he, smul_smul]
  congr 1
  push_cast
  ring

-- Signed identity terms are biased even on I/2; they must not be treated as
-- traceless in the later stopped log process. Zero sampling masses stay zero.
example (tau : ℝ) : (Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw signedFamily zeroLaw (Real.tanh (tau / 2)) mixed).prob (0,true) =
    (1 - Real.tanh tau) / 6 := by
  rw [Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw_sign_thermal]
  norm_num [zeroLaw, signedFamily, signedSigma, Qatlib.Papers.ThermalDrift26.ThermalSampling.reflectionExpectation, mixed,
    Matrix.trace, Fin.sum_univ_two, Matrix.diagonal_apply]
  ring

example (tau : ℝ) (b : Bool) :
    (Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw signedFamily zeroLaw (Real.tanh (tau / 2)) zeroQubit).prob (1,b) = 0 := by
  rw [Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw_sign_thermal]
  norm_num [zeroLaw]

-- Literal full-history disintegration; the state on the right is the
-- normalized branch of the same prefix instrument, with no positive-mass
-- side condition. Thus zero histories remain meaningful.
example {L d : ℕ} (F : Qatlib.Papers.ThermalDrift26.ThermalSampling.ReflectionFamily L d) (p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Fin L)) (a : ℝ)
    (N : ℕ) (w : Fin N → Fin L × Bool) (o : Fin L × Bool) (rho : Qatlib.Foundations.PureStateMath.DensityOperator d)
    (reference : (Fin N → Fin L × Bool) → Qatlib.Foundations.PureStateMath.DensityOperator d) :
    (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathBornLaw F p a (N + 1) rho).prob (Fin.snoc w o) =
      (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathBornLaw F p a N rho).prob w *
        (Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw F p a (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathBornState F p a N rho reference w)).prob o :=
  Qatlib.Papers.ThermalDrift26.ThermalSampling.pathBornLaw_snoc F p a N w o rho reference

example {L d : ℕ} (F : Qatlib.Papers.ThermalDrift26.ThermalSampling.ReflectionFamily L d) (p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Fin L)) (a : ℝ)
    (N : ℕ) (w : Fin N → Fin L × Bool) (rho : Qatlib.Foundations.PureStateMath.DensityOperator d)
    (reference : (Fin N → Fin L × Bool) → Qatlib.Foundations.PureStateMath.DensityOperator d)
    (G : (Fin L × Bool) → Qatlib.Foundations.PureStateMath.Operator d) :
    let q := Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw F p a (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathBornState F p a N rho reference w)
    ∑ o : Fin L × Bool, ((Qatlib.Papers.ThermalDrift26.ThermalSampling.pathBornLaw F p a (N + 1) rho).prob (Fin.snoc w o) : ℂ) •
      (G o - ∑ v : Fin L × Bool, (q.prob v : ℂ) • G v) = 0 :=
  Qatlib.Papers.ThermalDrift26.ThermalSampling.pathBornLaw_centered_update F p a N w rho reference G

private def firstX : Fin 1 → Fin 2 × Bool := fun _ => (0,true)

/-- The exact `firstX_mass` invariant under the original hypotheses and resource conventions. -/
private theorem firstX_mass : (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathBornLaw xzFamily halfLaw (4/5) 1 mixed).prob firstX = 1/4 := by
  change Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument xzFamily halfLaw (4/5) 1) mixed.val firstX = _
  rw [Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb, Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument_branch_succ]
  simp only [Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument_branch, Qatlib.Papers.ThermalDrift26.ThermalSampling.pathKraus, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  rw [Qatlib.Papers.ThermalDrift26.ThermalSampling.idealInstrument_branch_weak]
  norm_num [firstX, Qatlib.Papers.ThermalDrift26.ThermalSampling.weakOperator, xzFamily, halfLaw, mixed, Qatlib.Concepts.ChannelTheory.Stinespring.pauliMatrix_zero,
    Qatlib.Concepts.ChannelTheory.Stinespring.pauliX, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.smul_apply,
    smul_eq_mul]

/-- The exact `repeatX_mass` invariant under the original hypotheses and resource conventions. -/
private theorem repeatX_mass : (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathBornLaw xzFamily halfLaw (4/5) 2 mixed).prob
    (Fin.snoc firstX (0,true)) = 3281/26896 := by
  change Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument xzFamily halfLaw (4/5) 2) mixed.val (Fin.snoc firstX (0,true)) = _
  rw [Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb, Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument_branch_snoc, Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument_branch_succ]
  simp only [Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument_branch, Qatlib.Papers.ThermalDrift26.ThermalSampling.pathKraus, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  rw [Qatlib.Papers.ThermalDrift26.ThermalSampling.idealInstrument_branch_weak, Qatlib.Papers.ThermalDrift26.ThermalSampling.idealInstrument_branch_weak]
  norm_num [firstX, Qatlib.Papers.ThermalDrift26.ThermalSampling.weakOperator, xzFamily, halfLaw, mixed, Qatlib.Concepts.ChannelTheory.Stinespring.pauliMatrix_zero,
    Qatlib.Concepts.ChannelTheory.Stinespring.pauliX, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.smul_apply,
    smul_eq_mul]

-- Signs are correlated on the same physical state: this conditional mass
-- differs from 1/4 although the next index marginal still equals p_X=1/2.
example : (Qatlib.Papers.ThermalDrift26.ThermalSampling.bornLaw xzFamily halfLaw (4/5)
    (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathBornState xzFamily halfLaw (4/5) 1 mixed (fun _ => mixed) firstX)).prob (0,true) =
      3281/6724 := by
  have h := Qatlib.Papers.ThermalDrift26.ThermalSampling.pathBornLaw_snoc xzFamily halfLaw (4/5) 1 firstX (0,true) mixed (fun _ => mixed)
  rw [firstX_mass, repeatX_mass] at h
  linarith

example (o : Fin 3 × Bool) : (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathBornLaw signedFamily zeroLaw (4/5) 2 mixed).prob
    (Fin.snoc (fun _ : Fin 1 => (1,true)) o) = 0 := by
  have hz : (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathBornLaw signedFamily zeroLaw (4/5) 1 mixed).prob (fun _ => (1,true)) = 0 := by
    change Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument signedFamily zeroLaw (4/5) 1) mixed.val (fun _ => (1,true)) = 0
    rw [Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb, Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument_branch_succ]
    simp only [Qatlib.Papers.ThermalDrift26.ThermalSampling.pathInstrument_branch, Qatlib.Papers.ThermalDrift26.ThermalSampling.pathKraus, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    rw [Qatlib.Papers.ThermalDrift26.ThermalSampling.idealInstrument_branch_weak]
    norm_num [zeroLaw]
  rw [Qatlib.Papers.ThermalDrift26.ThermalSampling.pathBornLaw_snoc signedFamily zeroLaw (4/5) 1 _ o mixed (fun _ => zeroQubit), hz, zero_mul]

-- Actual single-ancilla R-controlled-P-H circuit, with normalized amplitudes.
example {L d : ℕ} (F : Qatlib.Papers.ThermalDrift26.ThermalSampling.ReflectionFamily L d) (a : ℝ) (j : Fin L) :
    (Qatlib.Papers.ThermalDrift26.ThermalSampling.ancillaHadamard d * Qatlib.Papers.ThermalDrift26.ThermalSampling.controlledReflection F j * Qatlib.Papers.ThermalDrift26.ThermalSampling.ancillaRotation d (Qatlib.Papers.ThermalDrift26.ThermalSampling.directCos a) (Qatlib.Papers.ThermalDrift26.ThermalSampling.directSin a)).Isometry :=
  Qatlib.Papers.ThermalDrift26.ThermalSampling.directCircuit_isometry F _ _ j (Qatlib.Papers.ThermalDrift26.ThermalSampling.direct_rotation_normalized a)

example {L d : ℕ} (F : Qatlib.Papers.ThermalDrift26.ThermalSampling.ReflectionFamily L d) (p : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Fin L)) (tau : ℝ)
    (j : Fin L) (b : Bool) (rho : Qatlib.Foundations.PureStateMath.Operator d) :
    (p.prob j : ℂ) •
      (Qatlib.Papers.ThermalDrift26.ThermalSampling.directBranch F (Qatlib.Papers.ThermalDrift26.ThermalSampling.directCos (Real.tanh (tau / 2))) (Qatlib.Papers.ThermalDrift26.ThermalSampling.directSin (Real.tanh (tau / 2))) j b * rho *
        (Qatlib.Papers.ThermalDrift26.ThermalSampling.directBranch F (Qatlib.Papers.ThermalDrift26.ThermalSampling.directCos (Real.tanh (tau / 2))) (Qatlib.Papers.ThermalDrift26.ThermalSampling.directSin (Real.tanh (tau / 2))) j b)ᴴ) =
      ((p.prob j / (2 * Real.cosh tau) : ℝ) : ℂ) •
        (Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalStep F tau j b * rho * Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalStep F tau j b) := by
  rw [Qatlib.Papers.ThermalDrift26.ThermalSampling.directBranch_matches_ideal, Qatlib.Papers.ThermalDrift26.ThermalSampling.idealInstrument_branch_thermal]

example (tau : ℝ) (htau : 0 ≤ tau) :
    Real.sqrt (1 - (1 - Real.exp (-tau)) ^ 2 / (2 * (1 + Real.exp (-2 * tau)))) =
      Qatlib.Papers.ThermalDrift26.ThermalSampling.directCos (Real.tanh (tau / 2)) ∧
    Real.sqrt ((1 - Real.exp (-tau)) ^ 2 / (2 * (1 + Real.exp (-2 * tau)))) =
      Qatlib.Papers.ThermalDrift26.ThermalSampling.directSin (Real.tanh (tau / 2)) :=
  Qatlib.Papers.ThermalDrift26.ThermalSampling.directProbability_amplitudes tau htau

-- A positive rational unit-circle rotation: c=12/13, s=5/13. Its actual
-- projected positive Z-sign matrix has unequal amplitudes and the right sign.
example : Qatlib.Papers.ThermalDrift26.ThermalSampling.directBranch xzFamily (12/13) (5/13) 1 true =
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • !![(7/13 : ℂ),0;0,(17/13 : ℂ)] := by
  rw [Qatlib.Papers.ThermalDrift26.ThermalSampling.directBranch_eq]
  congr 1
  ext i k
  fin_cases i <;> fin_cases k <;>
    norm_num [xzFamily, Qatlib.Concepts.ChannelTheory.Stinespring.pauliMatrix_two, Qatlib.Concepts.ChannelTheory.Stinespring.pauliZ, Matrix.smul_apply, smul_eq_mul]

example : (Qatlib.Papers.ThermalDrift26.ThermalSampling.directCircuit xzFamily (12/13) (5/13) 1).Isometry :=
  Qatlib.Papers.ThermalDrift26.ThermalSampling.directCircuit_isometry xzFamily _ _ 1 (by norm_num)

-- Preparation error is charged before control/readout. The conclusion uses
-- the exact original instrument's full unnormalized index/sign/system matrix.
example {L d : ℕ} (F : Qatlib.Papers.ThermalDrift26.ThermalSampling.ReflectionFamily L d) (p q : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Fin L))
    (rho : Qatlib.Foundations.PureStateMath.DensityOperator d) (a : ℝ) (nativeEta : Qatlib.Foundations.PureStateMath.DensityOperator 2) (epsilon delta : ℝ)
    (hprep : Matrix.traceNorm (nativeEta.val - (Qatlib.Papers.ThermalDrift26.ThermalSampling.rotationState a).val) ≤ 2 * epsilon)
    (hindex : (1 / 2 : ℝ) * (∑ j : Fin L, |q.prob j - p.prob j|) ≤ delta) :
    (1 / 2 : ℝ) * Matrix.traceNorm
      (Qatlib.Papers.ThermalDrift26.ThermalSampling.jointPreparedReadout F q rho nativeEta.val - Qatlib.Papers.ThermalDrift26.ThermalSampling.idealJointReadoutMatrix F p a rho) ≤ epsilon + delta :=
  Qatlib.Papers.ThermalDrift26.ThermalSampling.native_jointReadout_budget F p q rho a nativeEta epsilon delta hprep hindex

-- The actual sigma tensor identity family is constructed, so the same
-- statement covers arbitrary entangled finite reference/history states.
example {L d r : ℕ} (F : Qatlib.Papers.ThermalDrift26.ThermalSampling.ReflectionFamily L d) (p q : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Fin L))
    (jointRho : Qatlib.Foundations.PureStateMath.DensityOperator (d * r)) (a : ℝ) (nativeEta : Qatlib.Foundations.PureStateMath.DensityOperator 2) (epsilon delta : ℝ)
    (hprep : Matrix.traceNorm (nativeEta.val - (Qatlib.Papers.ThermalDrift26.ThermalSampling.rotationState a).val) ≤ 2 * epsilon)
    (hindex : (1 / 2 : ℝ) * (∑ j : Fin L, |q.prob j - p.prob j|) ≤ delta) :
    (1 / 2 : ℝ) * Matrix.traceNorm
      (Qatlib.Papers.ThermalDrift26.ThermalSampling.jointPreparedReadout (Qatlib.Papers.ThermalDrift26.ThermalSampling.withReferenceFamily F r) q jointRho nativeEta.val -
        Qatlib.Papers.ThermalDrift26.ThermalSampling.idealJointReadoutMatrix (Qatlib.Papers.ThermalDrift26.ThermalSampling.withReferenceFamily F r) p a jointRho) ≤ epsilon + delta :=
  Qatlib.Papers.ThermalDrift26.ThermalSampling.native_jointReadout_budget (Qatlib.Papers.ThermalDrift26.ThermalSampling.withReferenceFamily F r) p q jointRho a nativeEta epsilon delta hprep hindex

example {r : ℕ} (ideal native : Matrix (Fin 2 × Fin r) (Fin 2 × Fin r) ℂ)
    (hi : ideal.PosSemidef) (hn : native.PosSemidef) :
    Matrix.traceNorm (Matrix.traceRight native - Matrix.traceRight ideal) ≤ Matrix.traceNorm (native - ideal) :=
  Qatlib.Papers.ThermalDrift26.ThermalSampling.rotation_work_discard_error ideal native hi hn

/-- The exact `reference_cos` invariant under the original hypotheses and resource conventions. -/
private theorem reference_cos : Qatlib.Papers.ThermalDrift26.ThermalSampling.directCos (5/12) = 12/13 := by
  norm_num [Qatlib.Papers.ThermalDrift26.ThermalSampling.directCos, Real.sqrt_div]

/-- The exact `reference_sin` invariant under the original hypotheses and resource conventions. -/
private theorem reference_sin : Qatlib.Papers.ThermalDrift26.ThermalSampling.directSin (5/12) = 5/13 := by
  rw [Qatlib.Papers.ThermalDrift26.ThermalSampling.directSin, reference_cos]
  norm_num

private def flippedVector (a : ℝ) : Qatlib.Foundations.PureStateMath.QState (Fin 2) := ![(Qatlib.Papers.ThermalDrift26.ThermalSampling.directCos a : ℂ), (-Qatlib.Papers.ThermalDrift26.ThermalSampling.directSin a : ℂ)]

private def flippedRotation (a : ℝ) : Qatlib.Foundations.PureStateMath.DensityOperator 2 :=
  ⟨Qatlib.Foundations.PureStateMath.Reflection.outerProduct (flippedVector a), Qatlib.Foundations.PureStateMath.BornBridge.outerProduct_density (by
    simp [Qatlib.Foundations.PureStateMath.Normalized, flippedVector, Fin.sum_univ_two, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Qatlib.Papers.ThermalDrift26.ThermalSampling.direct_rotation_normalized])⟩

-- A small legal preparation perturbation with nonzero off-diagonal error.
private def noisyReferenceRotation : Qatlib.Foundations.PureStateMath.DensityOperator 2 :=
  ⟨(((1023/1024 : ℝ) : ℂ) • (Qatlib.Papers.ThermalDrift26.ThermalSampling.rotationState (5/12)).val +
      ((1/1024 : ℝ) : ℂ) • (flippedRotation (5/12)).val), by
    constructor
    · apply Matrix.PosSemidef.add
      · exact (Qatlib.Papers.ThermalDrift26.ThermalSampling.rotationState (5/12)).property.1.smul (by exact_mod_cast (by norm_num : (0:ℝ) ≤ 1023/1024))
      · exact (flippedRotation (5/12)).property.1.smul (by exact_mod_cast (by norm_num : (0:ℝ) ≤ 1/1024))
    · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
        (Qatlib.Papers.ThermalDrift26.ThermalSampling.rotationState (5/12)).property.2, (flippedRotation (5/12)).property.2]
      norm_num [smul_eq_mul]⟩

/-- The exact `noisyReference_difference` invariant under the original hypotheses and resource conventions. -/
private theorem noisyReference_difference : noisyReferenceRotation.val - (Qatlib.Papers.ThermalDrift26.ThermalSampling.rotationState (5/12)).val =
    (-(15/21632 : ℂ)) • pauliX := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    norm_num [noisyReferenceRotation, flippedRotation, flippedVector, Qatlib.Papers.ThermalDrift26.ThermalSampling.rotationState, Qatlib.Papers.ThermalDrift26.ThermalSampling.rotationVector,
      Qatlib.Foundations.PureStateMath.Reflection.outerProduct, reference_cos, reference_sin, Matrix.smul_apply, smul_eq_mul, Qatlib.Concepts.ChannelTheory.Stinespring.pauliX,
      Complex.star_def, map_ofNat]

set_option backward.isDefEq.respectTransparency false in
/-- The exact `noisyReference_error` invariant under the original hypotheses and resource conventions. -/
private theorem noisyReference_error :
    Matrix.traceNorm (noisyReferenceRotation.val - (Qatlib.Papers.ThermalDrift26.ThermalSampling.rotationState (5/12)).val) = 15/10816 := by
  have he : (-(15/21632 : ℂ)) • Qatlib.Concepts.ChannelTheory.Stinespring.pauliX = Qatlib.Concepts.ChannelTheory.Stinespring.pauliX *
      Matrix.diagonal (fun _ : Fin 2 => (-(15/21632 : ℝ) : ℂ)) := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      norm_num [Qatlib.Concepts.ChannelTheory.Stinespring.pauliX, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
        Matrix.smul_apply, smul_eq_mul]
  have hn : Matrix.traceNorm (Qatlib.Concepts.ChannelTheory.Stinespring.pauliX * Matrix.diagonal (fun _ : Fin 2 => (-(15/21632 : ℝ) : ℂ))) =
      Matrix.traceNorm (Matrix.diagonal (fun _ : Fin 2 => (-(15/21632 : ℝ) : ℂ))) := by
    apply Matrix.traceNorm_isometry_left
    unfold Matrix.Isometry
    ext i k
    fin_cases i <;> fin_cases k <;>
      norm_num [Qatlib.Concepts.ChannelTheory.Stinespring.pauliX, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  rw [noisyReference_difference, he, hn]
  have hd := Qatlib.Concepts.GibbsMetropolis.RationalBath.real_diagonal_traceNorm (fun _ : Fin 2 => -(15/21632 : ℝ))
  norm_num [Fin.sum_univ_two] at hd
  push_cast
  exact hd

-- This consumes a nonzero, positive-temperature preparation error and keeps
-- the SAME actual index/sign/system output target; no CQ-error premise.
example : (1 / 2 : ℝ) * Matrix.traceNorm
    (Qatlib.Papers.ThermalDrift26.ThermalSampling.jointPreparedReadout xzFamily halfLaw zeroQubit noisyReferenceRotation.val -
      Qatlib.Papers.ThermalDrift26.ThermalSampling.idealJointReadoutMatrix xzFamily halfLaw (5/12) zeroQubit) ≤ 15/21632 := by
  have h := Qatlib.Papers.ThermalDrift26.ThermalSampling.native_jointReadout_budget xzFamily halfLaw halfLaw zeroQubit (5/12)
    noisyReferenceRotation (15/21632) 0 (by rw [noisyReference_error]; norm_num)
    (by simp)
  simpa only [add_zero] using h

private def roundedZeroLaw : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Fin 3) where
  prob := ![(5/16 : ℝ),0,11/16]
  nonneg := by intro j; fin_cases j <;> norm_num
  sum_one := by rw [Fin.sum_univ_three]; change (5/16:ℝ)+0+11/16=1; norm_num

-- A nonzero rounded-index example includes an absent signed identity index.
example : (1 / 2 : ℝ) * Matrix.traceNorm
    (Qatlib.Papers.ThermalDrift26.ThermalSampling.jointPreparedReadout signedFamily roundedZeroLaw zeroQubit (Qatlib.Papers.ThermalDrift26.ThermalSampling.rotationState (5/12)).val -
      Qatlib.Papers.ThermalDrift26.ThermalSampling.idealJointReadoutMatrix signedFamily zeroLaw (5/12) zeroQubit) ≤ 1/48 := by
  have h := Qatlib.Papers.ThermalDrift26.ThermalSampling.native_jointReadout_budget signedFamily zeroLaw roundedZeroLaw zeroQubit (5/12)
    (Qatlib.Papers.ThermalDrift26.ThermalSampling.rotationState (5/12)) 0 (1/48) (by simp [Matrix.traceNorm_zero])
    (by
      rw [Fin.sum_univ_three]
      change (1/2:ℝ) * (|5/16-1/3| + |0-0| + |11/16-2/3|) ≤ 1/48
      norm_num)
  simpa only [zero_add] using h

-- FIXTURE87
private def paidFixture : List FiniteGateCode :=
  [.h 0,.t 0] ++ Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordAdjoint [.h 0,.t 0]

/-- The exact `paidFixture_legal` invariant under the original hypotheses and resource conventions. -/
private theorem paidFixture_legal : Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordLegal 1 paidFixture = true := by rfl

/-- The exact `paidFixture_run` invariant under the original hypotheses and resource conventions. -/
private theorem paidFixture_run :
    Qatlib.Foundations.QueryWordCore.Circuit.Run (1 : Matrix (Qatlib.Foundations.PureStateMath.Reg 1) (Qatlib.Foundations.PureStateMath.Reg 1) ℂ) (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 1 paidFixture)
      (Qatlib.Foundations.PureStateMath.Ket (fun _ => false)) = Qatlib.Foundations.PureStateMath.Ket (fun _ => false) :=
  (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finite_gate_word_paid_adjoint_semantics 1 [.h 0,.t 0] (Qatlib.Foundations.PureStateMath.Ket (fun _ => false)) (by rfl)).2.2.1

/-- The exact `paidFixture_clean` invariant under the original hypotheses and resource conventions. -/
private theorem paidFixture_clean : Qatlib.Papers.ThermalDrift26.ThermalSampling.cleanWordErrorSq 0 paidFixture (1/8) ≤ (1/8 : ℝ) ^ 2 := by
  have hc : (127/128 : ℝ) ≤ Qatlib.Papers.ThermalDrift26.ThermalSampling.directCos (1/8) := by
    have hp : 0 < Real.sqrt (1 + (1/8 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
    have hs : Real.sqrt (1 + (1/8 : ℝ) ^ 2) ^ 2 = 65/64 := by
      rw [Real.sq_sqrt (by positivity)]
      norm_num
    have hu : Real.sqrt (1 + (1/8 : ℝ) ^ 2) ≤ 128/127 := by nlinarith
    dsimp only [Qatlib.Papers.ThermalDrift26.ThermalSampling.directCos]
    rw [← one_div]
    apply (le_div_iff₀ hp).mpr
    linarith
  have he : Qatlib.Papers.ThermalDrift26.ThermalSampling.cleanWordErrorSq 0 paidFixture (1/8) =
      (1 - Qatlib.Papers.ThermalDrift26.ThermalSampling.directCos (1/8)) ^ 2 + Qatlib.Papers.ThermalDrift26.ThermalSampling.directSin (1/8) ^ 2 := by
    unfold Qatlib.Papers.ThermalDrift26.ThermalSampling.cleanWordErrorSq Qatlib.Papers.ThermalDrift26.ThermalSampling.splitWordState
    rw [paidFixture_run]
    simp [Qatlib.Papers.ThermalDrift26.ThermalSampling.targetWordState, Qatlib.Foundations.PureStateMath.TensorState, Qatlib.Papers.ThermalDrift26.ThermalSampling.rotationRegisterEquiv, Qatlib.Foundations.PureStateMath.boolEquivFin2, Qatlib.Foundations.PureStateMath.Ket,
      Qatlib.Papers.ThermalDrift26.ThermalSampling.rotationVector, Fintype.sum_prod_type, Fin.sum_univ_two, funext_iff,
      Complex.normSq_eq_norm_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [he]
  nlinarith [Qatlib.Papers.ThermalDrift26.ThermalSampling.direct_rotation_normalized (1/8)]

-- The actual paid inverse fixture has four finite gates. Its clean error
-- certificate is PROVED at positive a=1/8, rather than supplied by a caller.
example : Qatlib.Foundations.QueryWordCore.Circuit.GateCount (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 1 paidFixture) = 4 := by
  rw [(Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit_counts 1 paidFixture).2]
  rfl

example : Qatlib.Foundations.QueryWordCore.Circuit.QueryCount (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 1 paidFixture) = 0 :=
  (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit_counts 1 paidFixture).1

example : Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordRun 1 [.h 1] (Qatlib.Foundations.PureStateMath.Ket (fun _ => false)) = none := by rfl

example : (1/2 : ℝ) * Matrix.traceNorm
    (Qatlib.Papers.ThermalDrift26.ThermalSampling.jointPreparedReadout xzFamily halfLaw zeroQubit (Qatlib.Papers.ThermalDrift26.ThermalSampling.wordPreparationState 0 paidFixture paidFixture_legal).val -
      Qatlib.Papers.ThermalDrift26.ThermalSampling.idealJointReadoutMatrix xzFamily halfLaw (1/8) zeroQubit) ≤ 1/8 := by
  have h := Qatlib.Papers.ThermalDrift26.ThermalSampling.finiteWord_source_cq_budget xzFamily halfLaw halfLaw zeroQubit 0 paidFixture paidFixture_legal
    (1/8) (1/8) 0 (by norm_num) paidFixture_clean (by simp)
  simpa only [add_zero] using h

-- Literal consumer keeps the full work sum and actual native descriptor.
example {L d : ℕ} (F : Qatlib.Papers.ThermalDrift26.ThermalSampling.ReflectionFamily L d) (p q : Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist (Fin L)) (rho : Qatlib.Foundations.PureStateMath.DensityOperator d)
    (w : ℕ) (gs : List Qatlib.Concepts.GateVocabulary.FiniteGateDescription.FiniteGateCode) (hlegal : Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordLegal (w+1) gs = true)
    (a epsilon delta : ℝ) (heps : 0 ≤ epsilon)
    (hclean : (∑ x : Fin 2 × Qatlib.Foundations.PureStateMath.Reg w, Complex.normSq
      (Qatlib.Papers.ThermalDrift26.ThermalSampling.splitWordState w gs x - Qatlib.Foundations.PureStateMath.TensorState (Qatlib.Papers.ThermalDrift26.ThermalSampling.rotationVector a) (Qatlib.Foundations.PureStateMath.Ket (fun _ => false)) x)) ≤ epsilon ^ 2)
    (hindex : (1/2 : ℝ) * (∑ j : Fin L, |q.prob j - p.prob j|) ≤ delta) :
    (1/2 : ℝ) * Matrix.traceNorm
      (Qatlib.Papers.ThermalDrift26.ThermalSampling.jointPreparedReadout F q rho (Qatlib.Papers.ThermalDrift26.ThermalSampling.wordPreparationState w gs hlegal).val -
        Qatlib.Papers.ThermalDrift26.ThermalSampling.idealJointReadoutMatrix F p a rho) ≤ epsilon + delta :=
  Qatlib.Papers.ThermalDrift26.ThermalSampling.finiteWord_source_cq_budget F p q rho w gs hlegal a epsilon delta heps hclean hindex

-- Actual width-28 source U/R/true inverse/R/U/global-minus: derive the
-- accepted block and whole normalization, retaining every work amplitude.
example :
    let c : ℝ := 511/512
    let s : ℝ := 255/4096
    let gamma := (3-(c^2+s^2))/2
    Qatlib.Papers.ThermalDrift26.ThermalSampling.splitWordState 27 (Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalActualOAAWord 14 12 8176 510 3849) (0,fun _ => false)=(gamma*c:ℝ) ∧
    Qatlib.Papers.ThermalDrift26.ThermalSampling.splitWordState 27 (Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalActualOAAWord 14 12 8176 510 3849) (1,fun _ => false)=(gamma*s:ℝ) := by
  have h := Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalActualOAA_coefficients 14 12 8176 510 3849 (by decide) (by decide)
  norm_num only [Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalDyadicCoefficient] at h ⊢
  exact h

example : Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteWordLegal 28 (Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalActualOAAWord 14 12 8176 510 3849)=true :=
  Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalActualOAA_legal 14 12 8176 510 3849 (by decide) (by decide)

example : Qatlib.Foundations.QueryWordCore.Circuit.GateCount (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 28 (Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalActualOAAWord 14 12 8176 510 3849))≤303035 ∧
    Qatlib.Foundations.QueryWordCore.Circuit.QueryCount (Qatlib.Concepts.GateVocabulary.FiniteGateDescription.finiteCodeCircuit 28 (Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalActualOAAWord 14 12 8176 510 3849))=0 := by
  exact Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalActualOAA_cost 14 12 8176 510 3849 (by decide) (by decide)

-- Positive-parameter full error consumer: caller supplies only scalar
-- coefficient intervals, never accepted amplitudes or hclean.
example (a e epsilon : ℝ) (ha : 0≤a)
    (hc : 0≤Qatlib.Papers.ThermalDrift26.ThermalSampling.directCos a-511/512) (hs : 0≤Qatlib.Papers.ThermalDrift26.ThermalSampling.directSin a-255/4096)
    (hcE : Qatlib.Papers.ThermalDrift26.ThermalSampling.directCos a-511/512≤e) (hsE : Qatlib.Papers.ThermalDrift26.ThermalSampling.directSin a-255/4096≤e)
    (heps : 6*e^2≤epsilon^2) :
    Qatlib.Papers.ThermalDrift26.ThermalSampling.cleanWordErrorSq 27 (Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalActualOAAWord 14 12 8176 510 3849) a≤epsilon^2 := by
  apply Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalActualOAA_hclean 14 12 8176 510 3849 (by decide) (by decide) a e epsilon ha
  all_goals norm_num only [Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalDyadicCoefficient]
  · exact hc
  · exact hs
  · exact hcE
  · exact hsE
  · exact heps

-- All clean-input columns, including the second signal basis column,
-- have exact gamma coefficients. The zero-width raw LCU boundary is
-- within the algebraic family; it is not a finite-temperature compiler.
example :
    Qatlib.Papers.ThermalDrift26.ThermalSampling.splitWordState 3 (Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalActualOAAWord 2 0 1 1 1) (0,fun _ => false)=((5/8:ℝ):ℂ) ∧
    Qatlib.Papers.ThermalDrift26.ThermalSampling.splitWordState 3 (Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalActualOAAWord 2 0 1 1 1) (1,fun _ => false)=((5/8:ℝ):ℂ) := by
  have h := Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalActualOAA_coefficients 2 0 1 1 1 (by decide) (by decide)
  norm_num only [Qatlib.Papers.ThermalDrift26.ThermalSampling.thermalDyadicCoefficient] at h ⊢
  exact h

end QatlibTests.ThermalFiniteCircuitRegression
