/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Refinement.Average

@[expose] public section

/-!
# Two ordinary probability kernels determine the row maps
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Refinement

open Matrix
open scoped Kronecker
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition

variable {D n b g m q : ℕ}

variable {N : ℕ} {I J K : Type}

open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding

open Qatlib.Concepts.BlockEncoding.EncodingCore

open Qatlib.Concepts.Execution.WorkspaceCP

open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Concepts.BlockEncoding.Encoding

variable {r : ℕ}

open Qatlib.Papers.LindbladSim16.MainResults.Addressed
open Qatlib.Papers.LindbladSim16.MainResults.Native (Compiles pair Realized)

variable {A : Type} {u v : ℕ}


open Qatlib.Papers.LindbladSim16.MainResults.Completion

variable {H : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype A] [DecidableEq A] [Fintype H] [DecidableEq H]

variable (G : J × A → Operator D) (B : J → Matrix A A ℂ) (P : Matrix J J ℂ)
variable (j₀ : J) (z : A)

/-- Prepare the purifier, prepare its conditional indicator, perform
the selected data operation, and undo the indicator preparation. -/
def operation := row G (select B) (P ⊗ₖ (1 : Matrix A A ℂ))

theorem operation_unitary (hG : ∀ x, G x ∈ Matrix.unitaryGroup _ ℂ)
    (hB : ∀ j, B j ∈ Matrix.unitaryGroup _ ℂ)
    (hP : P ∈ Matrix.unitaryGroup _ ℂ) :
    operation G B P ∈ Matrix.unitaryGroup _ ℂ :=
  row_unitary hG (select_unitary B hB) (prepareRegister_unitary hP)

theorem entry_before (j : J) (a : A) :
    entry (forward G (select B) (P ⊗ₖ (1 : Matrix A A ℂ))) (j,a) (j₀,z) =
      (B j a z * P j j₀) • G (j,a) := by
  rw [forward_entry]
  simp [Matrix.mul_apply,Fintype.sum_prod_type,select,Matrix.one_apply]

theorem entry_pass (j : J) :
    entry (operation G B P) (j,z) (j₀,z) =
      P j j₀ • average (prob (B j) z) (fun a => G (j,a)) := by
  rw [operation,reverse_entry,Fintype.sum_prod_type,Finset.sum_eq_single j]
  · rw [average,Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [entry_before,smul_smul,smul_smul,prob,←amplitude]
    simp only [select,Matrix.of_apply,ite_true]
    exact congrArg (fun c : ℂ => c • G (j,a)) (by ring)
  · intro i _ hi
    simp [select,hi]
  · simp

end Qatlib.Papers.LindbladSim16.MainResults.Refinement
