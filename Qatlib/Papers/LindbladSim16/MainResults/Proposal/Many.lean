/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Proposal.Tensor

@[expose] public section

/-!
# One circuit per independent mark under a shared controller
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
theorem control_constant (e : I ↪ Reg b) {U : Matrix J J ℂ}
    (hu : Compiles f U g) :
    Compiles (pair e f) (select (fun _ : I => U)) g := by
  have he : select (fun _ : I => U) = (1 : Matrix I I ℂ) ⊗ₖ U := by
    ext ⟨i,a⟩ ⟨j,c⟩
    by_cases h : i=j <;> simp [select,h]
  rw [he]
  exact hu.right e

theorem control_slots (M : I → Fin h → Matrix J J ℂ)
    (hc : ∀ i, Compiles (pair e f) (select (fun x => M x i)) g) :
    Compiles (pair e (many f h)) (select (fun x => Rejection.slots (M x))) (h*g) := by
  induction h with
  | zero =>
    have he (x : I) : Rejection.slots (M x) = 1 := by
      ext i j
      rw [Subsingleton.elim i j]
      simp [Rejection.slots]
    simp only [he,select_one,zero_mul]
    exact Compiles.identity _
  | succ h ih =>
    rw [Nat.succ_mul,add_comm (h*g)]
    have ht := ih (fun x j => M x j.succ) (fun i => hc i.succ)
    refine (control_tensor (hc 0) ht).relabel
      (Equiv.prodCongr (Equiv.refl I) (Fin.consEquiv (fun _ => J))) ?_ ?_
    · rintro ⟨x,y,z⟩
      change (regAppendEquiv b _).symm (e x,many f _ (Fin.cons y z)) = _
      rw [many_cons]
      rfl
    · rintro ⟨x,y,z⟩ ⟨u',v',w'⟩
      change select (fun i => Rejection.slots (M i)) (x,Fin.cons y z) (u',Fin.cons v' w') = _
      by_cases hx : x=u' <;> simp [select,hx,Rejection.slots,Fin.prod_univ_succ]

end Qatlib.Papers.LindbladSim16.MainResults.Proposal
