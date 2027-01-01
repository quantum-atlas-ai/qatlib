/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.AEMeanReadout.LocalAEBackend.AePaddingOutputTransport
public import Qatlib.Papers.AmpEstBrass00.OffGridQPE.Corollary14OneItem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Positive-grid amplitude estimation at the circuit boundary
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AmpEstBrass00.MainResults.Readout

open scoped Classical
open Real (sqrt pi)

open Finset
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.WalkSearch.QuantumAccess
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit
open AePaddingOutputTransport
open scoped Matrix.Norms.L2Operator

variable {N M k : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}

def input (hM : 0 < M) (j : I) :=
  TensorState (Ket (⟨0,hM⟩ : Fin M)) (TensorState (Ket false) (Ket j))

def state (hM : 0 < M) (A : Matrix I I ℂ) (j : I) (S : Finset I) :=
  Run (aeControlledGate M (preparedMark S)) (countedAECircuit M A j) (input hM j)

theorem one_unitary (hA : A ∈ Matrix.unitaryGroup I ℂ) (j : I) :
    IsUnitaryCircuit (countedAECircuit 1 A j) := by
  unfold countedAECircuit
  rw [aeAccessWord_split]
  simp only [aeFlagAccessWord,Nat.sub_self,phaseThresholdLoop,List.flatMap_nil,
    List.nil_append,List.cons_append,List.map_cons,List.map_nil,aeAccessInstruction,
    isUnitaryCircuit_gate,isUnitaryCircuit_nil,and_true]
  have hU := qftMatrix_unitary (M:=1) (by decide)
  exact ⟨tensorGate_unitary (by simp) (tensorGate_unitary (by simp) hA),
    tensorGate_unitary hU (by simp),
    tensorGate_unitary (conjTranspose_mem_unitaryGroup hU) (by simp)⟩

theorem unitary (hM : 0 < M) (hA : A ∈ Matrix.unitaryGroup I ℂ) (j : I) :
    IsUnitaryCircuit (countedAECircuit M A j) := by
  rcases eq_or_ne M 1 with rfl|h
  · exact one_unitary hA j
  · exact (prepared_ae_expanded_access_and_output M (by omega) A j ∅ hA).2.2.1

theorem normalized (hM : 0 < M) (hA : A ∈ Matrix.unitaryGroup I ℂ)
    (j : I) (S : Finset I) : Normalized (state hM A j S) := by
  apply (unitary hM hA j).normalized_run
  · exact tensorGate_unitary (by simp)
      (controlOracle_unitary (prepared_aa_reflection_and_access A j S hA).1)
  · exact normalized_tensorState (normalized_ket _)
      (normalized_tensorState (normalized_ket _) (normalized_ket _))

theorem pad_same (hM : 0 < M) (A : Matrix I I ℂ) (j : I) (S : Finset I) :
    Run (aeControlledGate M (preparedMark S)) (aePaddedAECircuit M A j) (input hM j) =
      state hM A j S := by
  rw [aePaddedAECircuit,run_append,state,input,countedAE_output]
  simp only [run_query,run_nil]
  funext p
  rcases p with ⟨z,b,i⟩
  rw [aeControlledGate,phaseControlledOracle_apply]
  cases b <;> simp [phaseFlagEmbed,ApplyGate,Matrix.mulVec,dotProduct,Matrix.one_apply]

/-- Actual counter law, including the one-dimensional counter. -/
def law (hM : 0 < M) (hA : A ∈ Matrix.unitaryGroup I ℂ) (j : I)
    (S : Finset I) : FinDist (Fin M) where
  prob z := MeasureProb (state hM A j S) (univ.filter (fun p => p.1 = z))
  nonneg _ := measureProb_nonneg _ _
  sum_one := by
    have hn := normalized hM hA j S
    unfold Normalized at hn
    simp only [MeasureProb,sum_filter,BornProb]
    rw [sum_comm]
    simpa using hn

theorem same (hM : 2 ≤ M) (hA : A ∈ Matrix.unitaryGroup I ℂ) (j : I)
    (S : Finset I) : law (M:=M) (by omega) hA j S = aeLaw M A j S hA hM := rfl

end Qatlib.Papers.AmpEstBrass00.MainResults.Readout
