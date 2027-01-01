/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Completion.Identity

@[expose] public section

/-!
# Forgetting the auxiliary register erases its final unitary
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Completion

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


variable [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem cyclic (B : Matrix I I ℂ) (X : Gate I D) :
    (prepareRegister B * X).traceLeft = (X * prepareRegister B).traceLeft := by
  ext i j
  simp [Matrix.traceLeft,prepareRegister,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]
  rw [Finset.sum_comm]
  simp only [mul_comm]

/-- Trace out the full control register, independently of any final
basis adjustment or inverse preparation on it. -/
theorem erase_auxiliary {B : Matrix I I ℂ} (hb : B ∈ Matrix.unitaryGroup _ ℂ)
    (U : Gate I D) (z : I) : raw (prepareRegister B * U) z = raw U z := by
  let E := encodingFiber (I:=Fin D) z
  let W := prepareRegister (I:=Fin D) B
  have hu : Wᴴ * W = 1 := (prepareRegister_unitary hb).1
  apply LinearMap.ext
  intro X
  change Circuit.discard (W * U * E) X = Circuit.discard (U * E) X
  rw [discard_apply,discard_apply,Matrix.mul_assoc W U E,Matrix.conjTranspose_mul]
  let Y := U * E * X * (U * E)ᴴ
  change ((W * (U * E) * X) * ((U * E)ᴴ * Wᴴ)).traceLeft = Y.traceLeft
  have he : W * (U * E) * X * ((U * E)ᴴ * Wᴴ) = W * (Y * Wᴴ) := by
    simp only [Y,Matrix.mul_assoc]
  rw [he,cyclic,Matrix.mul_assoc,hu,Matrix.mul_one]

end Qatlib.Papers.LindbladSim16.MainResults.Completion
