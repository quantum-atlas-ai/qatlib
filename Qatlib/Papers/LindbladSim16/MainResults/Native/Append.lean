/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Polynomial

@[expose] public section

/-!
# Place a work operation while retaining the system register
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

/-- First remap the work wires, then keep the entire data suffix. -/
def appendWires (w : Fin b ↪ Fin N) (n : ℕ) : Fin (b+n) ↪ Fin (N+n) :=
  finSumFinEquiv.symm.toEmbedding.trans
    ((w.sumMap (Function.Embedding.refl (Fin n))).trans finSumFinEquiv.toEmbedding)

/-- The corresponding map of computational basis states. -/
def appendData (f : Reg b ↪ Reg N) (n : ℕ) : Reg (b+n) ↪ Reg (N+n) :=
  (regAppendEquiv b n).toEmbedding.trans (pair f (Function.Embedding.refl _))

theorem appendData_apply (f : Reg b ↪ Reg N) (x : Reg b) (y : Reg n) :
    appendData f n ((regAppendEquiv b n).symm (x,y)) = (regAppendEquiv N n).symm (f x,y) := by
  simp only [appendData,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
    Equiv.apply_symm_apply]
  rfl

theorem appendWires_fst (w : Fin b ↪ Fin N) (i : Fin b) :
    appendWires w n (i.castAdd n) = (w i).castAdd n := by
  change appendWires w n (finSumFinEquiv (.inl i)) = _
  simp only [appendWires,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
    Equiv.symm_apply_apply]
  rfl

theorem appendWires_snd (w : Fin b ↪ Fin N) (i : Fin n) :
    appendWires w n (Fin.natAdd b i) = Fin.natAdd N i := by
  change appendWires w n (finSumFinEquiv (.inr i)) = _
  simp only [appendWires,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
    Equiv.symm_apply_apply]
  rfl

theorem Placement.append {w : Fin b ↪ Fin N} {f : Reg b ↪ Reg N}
    (p : Placement w f) (n : ℕ) : Placement (appendWires w n) (appendData f n) := by
  constructor
  · intro z i
    obtain ⟨⟨x,y⟩,rfl⟩ := (regAppendEquiv b n).symm.surjective z
    rw [appendData_apply]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [appendWires_fst,prefix_read,prefix_read,p.read]
    · rw [appendWires_snd,suffix_read,suffix_read]
  · intro z i a
    obtain ⟨⟨x,y⟩,rfl⟩ := (regAppendEquiv b n).symm.surjective z
    rw [appendData_apply]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have h : Function.update ((regAppendEquiv b n).symm (x,y)) (j.castAdd n) a =
          (regAppendEquiv b n).symm (Function.update x j a,y) :=
        ((prefix_place b y).update x j a).symm
      rw [appendWires_fst,h,appendData_apply,p.update]
      exact (prefix_place N y).update (f x) (w j) a
    · have h : Function.update ((regAppendEquiv b n).symm (x,y)) (Fin.natAdd b j) a =
          (regAppendEquiv b n).symm (x,Function.update y j a) :=
        ((suffix_place n x).update y j a).symm
      rw [appendWires_snd,h,appendData_apply]
      exact (suffix_place n (f x)).update y j a

end Qatlib.Papers.LindbladSim16.MainResults.Native
