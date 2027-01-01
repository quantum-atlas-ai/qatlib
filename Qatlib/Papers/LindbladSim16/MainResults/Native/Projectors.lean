/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Criterion

@[expose] public section

/-!
# The two compiled signs are the source reflection matrices
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Native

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


variable [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem mark_tensor (p : I → Bool) :
    mark p ⊗ₖ (1 : Operator D) = -ReflectionAbout (indicator D p) := by
  ext ⟨a,i⟩ ⟨c,j⟩
  rw [Matrix.kronecker_apply,Matrix.one_apply]
  by_cases ha : a=c <;> by_cases hx : i=j <;> cases h : p c <;>
    norm_num [ha,hx,indicator,mark,ReflectionAbout,sign,h]

omit [Fintype I] in
theorem input_indicator (x : I) :
    rangeProjector (encodingFiber (I:=Fin D) x) =
      indicator D (fun a => decide (a = x)) := by
  ext ⟨a,i⟩ ⟨c,j⟩
  by_cases ha : a=x <;> by_cases hc : c=x <;>
    simp [rangeProjector,encodingFiber,Matrix.mul_apply,indicator,ha,hc,
      Matrix.diagonal_apply]
  all_goals simp [Ne.symm hc]

/-- Pulling the negative signs through both projectors leaves exactly
one global minus sign to be applied explicitly. -/
theorem source_signs (U : Gate I D) (x : I) (p : I → Bool) :
    full U x p =
      ((-1 : Matrix I I ℂ) ⊗ₖ (1 : Operator D)) *
        (U * (mark (fun a => decide (a = x)) ⊗ₖ (1 : Operator D)) * Uᴴ *
          (mark p ⊗ₖ (1 : Operator D)) * U) := by
  have he : (-1 : Matrix I I ℂ) ⊗ₖ (1 : Operator D) = -1 := by
    ext ⟨a,u⟩ ⟨c,v⟩
    rw [Matrix.kronecker_apply,Matrix.one_apply]
    by_cases ha : a=c <;> by_cases hx : u=v <;> simp [ha,hx]
  rw [full,amplify,input_indicator,mark_tensor,mark_tensor,
    he]
  simp

end Qatlib.Papers.LindbladSim16.MainResults.Native
