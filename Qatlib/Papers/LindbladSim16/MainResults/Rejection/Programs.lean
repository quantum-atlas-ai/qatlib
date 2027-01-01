/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Rejection.Quarter

@[expose] public section

/-!
# Compiling controlled and unconditional rejection steps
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

variable [Fintype J] [DecidableEq J] {e : J × I ↪ Reg b} {V : J → Matrix I I ℂ}
  {a c : ℕ}

theorem compile {e : I ↪ Reg b} (hu : Compiles e U g)
    (hz : Compiles e (flip (fun i => i = z)) a)
    (ho : Compiles e (flip ok) c) :
    Compiles e (step U z ok) (3*g+a+c) := by
  exact Native.Compiles.increase _
    (hu.mul (hz.mul ((hu.adjoint (Completion.compiled_unitary hu)).mul (ho.mul hu)))) (by omega)

theorem controlled (p : J → I → Prop) (hu : Compiles e (select V) g)
    (hz : Compiles e (select (fun _ : J => flip (fun i => i = z))) a)
    (ho : Compiles e (select (fun j => flip (p j))) c) :
    Compiles e (select (fun j => step (V j) z (p j))) (3*g+a+c) := by
  have hc := hu.mul (hz.mul ((hu.adjoint (Completion.compiled_unitary hu)).mul (ho.mul hu)))
  simp only [select_conjTranspose,select_mul] at hc
  exact Native.Compiles.increase _ hc (by omega)

omit [Fintype I] [Fintype J] in
/-- The controlled pass test is a single diagonal test on the joint
classical record. -/
theorem controlled_flip (p : J → I → Prop) :
    select (fun j => flip (p j)) = flip (fun x : J × I => p x.1 x.2) := by
  ext ⟨i,a⟩ ⟨j,d⟩
  by_cases h : i=j
  · subst j
    simp [select,flip,Native.mark,Matrix.diagonal_apply]
  · simp [select,flip,Native.mark,h]

end Qatlib.Papers.LindbladSim16.MainResults.Rejection
