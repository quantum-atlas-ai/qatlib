/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Append

@[expose] public section

/-!
# Compile two requests sharing data and using distinct work registers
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

variable {c h : ℕ} {e : I ↪ Reg b} {f : J ↪ Reg c}
  {d : Fin D ↪ Reg n} {U : Gate I D} {V : Gate J D}

theorem appendData_pair (p : Reg b ↪ Reg N) (x : I) (y : Fin D) :
    appendData p n (pair e d (x,y)) = (regAppendEquiv N n).symm (p (e x),d y) :=
  appendData_apply _ _ _

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Independent work, shared system, with exactly the sum of the two
previous upper bounds and no coherent access assumption. -/
theorem Compiles.fresh (hu : Compiles (pair e d) U g) (hv : Compiles (pair f d) V h) :
    Compiles (pair (pair e f) d) (Circuit.fresh U V) (g+h) := by
  rw [Circuit.fresh,add_comm g h]
  apply Compiles.mul
  · refine hv.lift (Equiv.prodAssoc I J (Fin D)).symm
      (fun x => appendData (suffix c (e x)) n)
      (fun _ => (suffix_place _ _).append _) ?_ ?_
    · rintro i ⟨j,k⟩
      exact (appendData_pair (e:=f) (d:=d) (suffix c (e i)) j k).symm
    · intro a c
      simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  · refine hu.lift (second I J D) (fun y => appendData (prefixBits b (f y)) n)
      (fun _ => (prefix_place _ _).append _) ?_ ?_
    · rintro j ⟨i,k⟩
      exact (appendData_pair (e:=e) (d:=d) (prefixBits b (f j)) i k).symm
    · intro a c
      simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply]

end Qatlib.Papers.LindbladSim16.MainResults.Native
