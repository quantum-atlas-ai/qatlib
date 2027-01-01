/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.AmplitudeCore.PreparedReadout.PreparedAmplitudeEstimation

@[expose] public section

/-!
# One charged controlled Grover iteration per slot in the source Count word
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QCounting98.MainResults.Count

open Matrix
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Foundations.PureStateMath.BornBridge

variable {I : Type} [Fintype I] [DecidableEq I] {P : ℕ}

/-- At slot `k`, compute the predicate `k < m` into a bit, apply a controlled mark,
backward preparation, reflection and forward preparation, then restore the bit. -/
def slot (P k : ℕ) (A : Matrix I I ℂ) (j : I) : Circuit (Fin P × Bool × I) :=
  [.gate (permMatrix (phaseThresholdFlip P k)),
   .query,
   .gate (aeControlledGate P Aᴴ),
   .gate (aeControlledGate P (ReflectionAbout (outerProduct (Ket j)))),
   .gate (aeControlledGate P A),
   .gate (permMatrix (phaseThresholdFlip P k))]

/-- A prefix of the controlled word, with no Fourier gates. -/
def schedule (P : ℕ) (A : Matrix I I ℂ) (j : I) : ℕ → Circuit (Fin P × Bool × I)
  | 0 => []
  | k+1 => schedule P A j k ++ slot P k A j

/-- This compilation identity holds for all inputs, including a nonzero incoming flag. -/
theorem slot_action (P k : ℕ) (A : Matrix I I ℂ) (j : I) (S : Finset I)
    (ψ : QState (Fin P × Bool × I)) :
    Run (aeControlledGate P (preparedMark S)) (slot P k A j) ψ =
      Run (aeControlledGate P (preparedAAIterate A j S)) (phaseThresholdBlock P k) ψ := by
  simp only [slot, phaseThresholdBlock, Run]
  congr 1
  rw [← applyGate_mul, ← applyGate_mul, ← applyGate_mul]
  simp only [aeControlledGate, preparedAAIterate, tensorGate_mul, Matrix.one_mul,
    controlOracle_mul]

/-- Every prefix implements the corresponding controlled powers with an explicit mark. -/
theorem schedule_action (P k : ℕ) (A : Matrix I I ℂ) (j : I) (S : Finset I)
    (ψ : QState (Fin P × Bool × I)) :
    Run (aeControlledGate P (preparedMark S)) (schedule P A j k) ψ =
      Run (aeControlledGate P (preparedAAIterate A j S)) (phaseThresholdLoop P k) ψ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [schedule, phaseThresholdLoop, run_append, run_append, ih, slot_action]

/-- Gate accounting counts each arbitrary controlled matrix or permutation as one gate. -/
theorem schedule_resources (P k : ℕ) (A : Matrix I I ℂ) (j : I)
    (hA : A ∈ Matrix.unitaryGroup I ℂ) :
    QueryCount (schedule P A j k) = k ∧ GateCount (schedule P A j k) = 5 * k ∧
    IsUnitaryCircuit (schedule P A j k) := by
  have controlled {B : Matrix I I ℂ} (hB : B ∈ Matrix.unitaryGroup I ℂ) :
      aeControlledGate P B ∈ Matrix.unitaryGroup (Fin P × Bool × I) ℂ :=
    tensorGate_unitary (by simp) (controlOracle_unitary hB)
  induction k with
  | zero => simp [schedule]
  | succ k ih =>
    refine ⟨?_, ?_, ?_⟩
    · simp [schedule, queryCount_append, slot, ih.1]
    · simp [schedule, gateCount_append, slot, ih.2.1]; omega
    apply (isUnitaryCircuit_append _ _).mpr
    refine ⟨ih.2.2, ?_⟩
    simp [slot, permMatrix_unitary (phaseThresholdFlip_involutive (I := I) P k),
      controlled hA, controlled (conjTranspose_mem_unitaryGroup hA),
      controlled (outerProduct_reflection_unitary (normalized_ket j))]

end Qatlib.Papers.QCounting98.MainResults.Count
