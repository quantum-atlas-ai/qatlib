/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Rejection.Flip

@[expose] public section

/-!
# One coherent rejection step with an exact success probability
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Rejection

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


open Qatlib.Papers.LindbladSim16.MainResults.Refinement (prob amplitude)
open scoped Classical

variable [Fintype I] [DecidableEq I] {U : Matrix I I ℂ} (z : I) (ok : I → Prop)

/-- Two calls to the proposal and one call to its inverse. The global
sign in some conventions is omitted as only probabilities are used. -/
def step (U : Matrix I I ℂ) (z : I) (ok : I → Prop) :=
  U * (flip (fun i => i = z) * (Uᴴ * (flip ok * U)))

theorem step_unitary (hu : U ∈ Matrix.unitaryGroup _ ℂ) :
    step U z ok ∈ Matrix.unitaryGroup _ ℂ :=
  mul_mem hu (mul_mem (flip_unitary _) (mul_mem (adjoint_unitary hu)
    (mul_mem (flip_unitary _) hu)))

theorem step_entry (hu : U ∈ Matrix.unitaryGroup _ ℂ)
    (he : (∑ i, if ok i then prob U z i else 0) = 1/4) (x : I) :
    step U z ok x z = if ok x then -2 * U x z else 0 := by
  rw [step,centered,←Matrix.mul_assoc U Uᴴ,show U*Uᴴ=1 from hu.2,Matrix.one_mul,
    diagonal_entry,expectation z ok hu,he]
  by_cases h : ok x <;> simp [h] <;> ring

theorem step_law (hu : U ∈ Matrix.unitaryGroup _ ℂ)
    (he : (∑ i, if ok i then prob U z i else 0) = 1/4) :
    prob (step U z ok) z = Draw.accepted (prob U z) ok := by
  funext x
  rw [prob,step_entry z ok hu he x,Draw.accepted]
  by_cases h : ok x
  · rw [ite_eq_left h,ite_eq_left h,norm_mul,mul_pow,prob]
    norm_num
  · simp [h]

end Qatlib.Papers.LindbladSim16.MainResults.Rejection
