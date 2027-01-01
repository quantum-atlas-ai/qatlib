/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Placement

@[expose] public section

/-!
# Adjacent work and data registers use disjoint bit placements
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

/-- A product code places the left label on the prefix and the right
label on the suffix of the same binary register. -/
def pair (e : I ↪ Reg n) (f : J ↪ Reg b) : I × J ↪ Reg (n+b) :=
  (e.prodMap f).trans (regAppendEquiv n b).symm.toEmbedding

theorem pair_split (e : I ↪ Reg n) (f : J ↪ Reg b) (x : I × J) :
    regAppendEquiv n b (pair e f x) = (e x.1,f x.2) :=
  (regAppendEquiv n b).apply_symm_apply _

/-- Active prefix over a fixed suffix. -/
def prefixBits (n : ℕ) (y : Reg b) : Reg n ↪ Reg (n+b) :=
  ⟨fun x => (regAppendEquiv n b).symm (x,y),
    fun _ _ h => congrArg Prod.fst ((regAppendEquiv n b).symm.injective h)⟩

/-- Active suffix after a fixed prefix. -/
def suffix (b : ℕ) (x : Reg n) : Reg b ↪ Reg (n+b) :=
  ⟨fun y => (regAppendEquiv n b).symm (x,y),
    fun _ _ h => congrArg Prod.snd ((regAppendEquiv n b).symm.injective h)⟩

theorem prefix_read (x : Reg n) (y : Reg b) (i : Fin n) :
    (regAppendEquiv n b).symm (x,y) (i.castAdd b) = x i := by
  exact congrArg (fun z : Reg n × Reg b => z.1 i) ((regAppendEquiv n b).apply_symm_apply (x,y))

theorem suffix_read (x : Reg n) (y : Reg b) (i : Fin b) :
    (regAppendEquiv n b).symm (x,y) (Fin.natAdd n i) = y i := by
  exact congrArg (fun z : Reg n × Reg b => z.2 i) ((regAppendEquiv n b).apply_symm_apply (x,y))

theorem prefix_place (n : ℕ) (y : Reg b) :
    Placement (Fin.castAddEmb b) (prefixBits n y) := by
  refine ⟨fun x i => prefix_read x y i,?_⟩
  intro x i z
  apply (regAppendEquiv n b).injective
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · change (regAppendEquiv n b).symm (_,_) (k.castAdd b) =
      Function.update ((regAppendEquiv n b).symm (x,y)) (i.castAdd b) z (k.castAdd b)
    by_cases h : k = i
    · subst k; simp only [prefix_read,Function.update_self]
    · rw [prefix_read,Function.update_of_ne h,
        Function.update_of_ne ((Fin.castAdd_injective _ _).ne h),prefix_read]
  · change (regAppendEquiv n b).symm (_,_) (Fin.natAdd n k) =
      Function.update ((regAppendEquiv n b).symm (x,y)) (i.castAdd b) z (Fin.natAdd n k)
    rw [suffix_read,Function.update_of_ne (by simp [Fin.ext_iff]; omega),suffix_read]

theorem suffix_place (b : ℕ) (x : Reg n) :
    Placement (Fin.natAddEmb n) (suffix b x) := by
  refine ⟨fun y i => suffix_read x y i,?_⟩
  intro y i z
  apply (regAppendEquiv n b).injective
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · change (regAppendEquiv n b).symm (_,_) (k.castAdd b) =
      Function.update ((regAppendEquiv n b).symm (x,y)) (Fin.natAdd n i) z (k.castAdd b)
    rw [prefix_read,Function.update_of_ne (by simp [Fin.ext_iff]; omega),prefix_read]
  · change (regAppendEquiv n b).symm (_,_) (Fin.natAdd n k) =
      Function.update ((regAppendEquiv n b).symm (x,y)) (Fin.natAdd n i) z (Fin.natAdd n k)
    by_cases h : k = i
    · subst k; simp only [suffix_read,Function.update_self]
    · rw [suffix_read,Function.update_of_ne h,
        Function.update_of_ne ((Fin.natAdd_injective _ _).ne h),suffix_read]

end Qatlib.Papers.LindbladSim16.MainResults.Native
