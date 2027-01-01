/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Proposal.Read

@[expose] public section

/-!
# One control register shared by independent matrix operations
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

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]
variable {e : I ↪ Reg b} {f : J ↪ Reg a} {d : K ↪ Reg c}
  {U : I → Matrix J J ℂ} {V : I → Matrix K K ℂ}

omit [DecidableEq J] in
theorem control_left (hc : Compiles (pair e f) (select U) g) (d : K ↪ Reg c) :
    Compiles (pair e (pair f d))
      (select (fun i => U i ⊗ₖ (1 : Matrix K K ℂ))) g := by
  let p : K × I × J ≃ I × J × K :=
    (Equiv.prodComm K (I × J)).trans (Equiv.prodAssoc I J K)
  refine hc.lift p (fun y => retain b (prefixBits a (d y)))
    (fun _ => (prefix_place _ _).retain _) ?_ ?_
  · rintro z ⟨x,y⟩
    exact (retain_apply (prefixBits a (d z)) (e x) (f y)).symm
  · rintro ⟨z,x,y⟩ ⟨w,u',v'⟩
    change select _ (x,y,z) (u',v',w) = _
    by_cases hx : x=u' <;> by_cases hz : z=w <;> simp [select,hx,hz]

omit [DecidableEq K] in
theorem control_right (hc : Compiles (pair e d) (select V) g) (f : J ↪ Reg a) :
    Compiles (pair e (pair f d))
      (select (fun i => (1 : Matrix J J ℂ) ⊗ₖ V i)) g := by
  let p : J × I × K ≃ I × J × K := by
    exact ⟨fun x => (x.2.1,x.1,x.2.2),fun x => (x.2.1,x.1,x.2.2),fun _ => rfl,fun _ => rfl⟩
  refine hc.lift p (fun y => retain b (suffix c (f y)))
    (fun _ => (suffix_place _ _).retain _) ?_ ?_
  · rintro z ⟨x,y⟩
    exact (retain_apply (suffix c (f z)) (e x) (d y)).symm
  · rintro ⟨z,x,y⟩ ⟨w,u',v'⟩
    change select _ (x,z,y) (u',w,v') = _
    by_cases hx : x=u' <;> by_cases hz : z=w <;> simp [select,hx,hz]

theorem control_tensor (hu : Compiles (pair e f) (select U) u)
    (hv : Compiles (pair e d) (select V) v) :
    Compiles (pair e (pair f d)) (select (fun i => U i ⊗ₖ V i)) (u+v) := by
  have he := (control_left hu d).mul (control_right hv f)
  simp only [select_mul,←Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul] at he
  exact he

end Qatlib.Papers.LindbladSim16.MainResults.Proposal
