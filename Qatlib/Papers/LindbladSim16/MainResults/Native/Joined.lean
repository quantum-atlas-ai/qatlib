/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Relabel

@[expose] public section

/-!
# Embedding one active data bit next to all the address bits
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

/-- Prefix wires are fixed and each suffix wire takes its new position. -/
def stretch (b : ℕ) (w : Fin n ↪ Fin N) : Fin (b+n) ↪ Fin (b+N) :=
  finSumFinEquiv.symm.toEmbedding.trans
    (((Function.Embedding.refl (Fin b)).sumMap w).trans finSumFinEquiv.toEmbedding)

/-- Keep a full prefix and insert the selected suffix register. -/
def retain (b : ℕ) (f : Reg n ↪ Reg N) : Reg (b+n) ↪ Reg (b+N) :=
  (regAppendEquiv b n).toEmbedding.trans (pair (Function.Embedding.refl _) f)

theorem retain_apply (f : Reg n ↪ Reg N) (x : Reg b) (y : Reg n) :
    retain b f ((regAppendEquiv b n).symm (x,y)) = (regAppendEquiv b N).symm (x,f y) := by
  simp only [retain,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.apply_symm_apply]
  rfl

theorem stretch_fst (w : Fin n ↪ Fin N) (i : Fin b) :
    stretch b w (i.castAdd n) = i.castAdd N := by
  change stretch b w (finSumFinEquiv (.inl i)) = _
  simp only [stretch,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply]
  rfl

theorem stretch_snd (w : Fin n ↪ Fin N) (i : Fin n) :
    stretch b w (Fin.natAdd b i) = Fin.natAdd b (w i) := by
  change stretch b w (finSumFinEquiv (.inr i)) = _
  simp only [stretch,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply]
  rfl

theorem Placement.retain {w : Fin n ↪ Fin N} {f : Reg n ↪ Reg N}
    (p : Placement w f) (b : ℕ) : Placement (stretch b w) (Native.retain b f) := by
  constructor
  · intro z i
    obtain ⟨⟨x,y⟩,rfl⟩ := (regAppendEquiv b n).symm.surjective z
    rw [retain_apply]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [stretch_fst,prefix_read,prefix_read]
    · rw [stretch_snd,suffix_read,suffix_read,p.read]
  · intro z i a
    obtain ⟨⟨x,y⟩,rfl⟩ := (regAppendEquiv b n).symm.surjective z
    rw [retain_apply]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have h : Function.update ((regAppendEquiv b n).symm (x,y)) (j.castAdd n) a =
          (regAppendEquiv b n).symm (Function.update x j a,y) :=
        ((prefix_place b y).update x j a).symm
      rw [stretch_fst,h,retain_apply]
      exact (prefix_place b (f y)).update x j a
    · have h : Function.update ((regAppendEquiv b n).symm (x,y)) (Fin.natAdd b j) a =
          (regAppendEquiv b n).symm (x,Function.update y j a) :=
        ((suffix_place n x).update y j a).symm
      rw [stretch_snd,h,retain_apply,p.update]
      exact (suffix_place N x).update (f y) (w j) a

end Qatlib.Papers.LindbladSim16.MainResults.Native
