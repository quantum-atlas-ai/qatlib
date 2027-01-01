/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Proposal.Insert

@[expose] public section

/-!
# Restricting a table selection to actual subregister bits
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Proposal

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


open Qatlib.Papers.LindbladSim16.MainResults.Native
open Qatlib.Papers.LindbladSim16.MainResults.Rejection (timeBits timeCode uniform)

variable {h a c k l : ℕ}

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K]
variable {e : I ↪ Reg b} {f : J ↪ Reg a} {d : K ↪ Reg c} {p : I → J}

/-- The very same word compiled for a small table can be placed
on the designated controls of any larger code. -/
theorem Reads.control (hr : Reads e f p) {U : J → Matrix K K ℂ}
    (hc : Compiles (pair f d) (select U) g) :
    Compiles (pair e d) (select (fun i => U (p i))) g := by
  obtain ⟨w,hw⟩ := hr
  obtain ⟨gs,hl,hg,he⟩ := hc
  refine ⟨gs.map (route (appendWires w c)),routed_legal _ hl,by simpa using hg,?_⟩
  ext x ⟨i,j⟩
  let F := appendData (insert w (e i)) c
  have hp : Placement (appendWires w c) F := (insert_place w (e i)).append c
  have hi : ∀ k, pair e d (i,k) = F (pair f d (p i,k)) := by
    intro k
    change (regAppendEquiv _ _).symm (e i,d k) =
      appendData _ _ ((regAppendEquiv _ _).symm (f (p i),d k))
    rw [appendData_apply,insert_same _ _ _ (hw i)]
  have hh : reflectionProgramMatrix (gs.map (route (appendWires w c))) *
      pack ((pair f d).trans F) = pack ((pair f d).trans F) * select U := by
    rw [←pack_trans (pair f d) F,←Matrix.mul_assoc,hp.program hl,Matrix.mul_assoc,
      he,←Matrix.mul_assoc]
  erw [packed_column,hi,←packed_column ((pair f d).trans F)
    (reflectionProgramMatrix (gs.map (route (appendWires w c)))) x (p i,j),hh,
    Matrix.mul_apply,Matrix.mul_apply]
  simp only [Fintype.sum_prod_type,select,Matrix.of_apply,mul_ite,mul_zero,
    Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp [Native.pack,hi]

end Qatlib.Papers.LindbladSim16.MainResults.Proposal
