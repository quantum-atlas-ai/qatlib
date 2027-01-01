/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.RowCost

@[expose] public section

/-!
# Binary row codes with dedicated initial and success flags

The two flag bits are part of the encoded address. Their preparation
is included in the address-table gate count.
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

open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding

open Qatlib.Concepts.BlockEncoding.EncodingCore

open Qatlib.Concepts.Execution.WorkspaceCP


/-- Two check bits followed by a binary label. -/
def width (a : ℕ) := 2 + Nat.clog 2 a

theorem width_pos (a : ℕ) : 0 < width a := by unfold width; omega

/-- Place two predicates on the first and second wire of every label. -/
def flagged {k : ℕ} (p r : I → Bool) (e : I ↪ Reg k) : I ↪ Reg (2+k) where
  toFun i := (regAppendEquiv 2 k).symm (![p i,r i],e i)
  inj' := fun _ _ h => e.injective (congrArg Prod.snd ((regAppendEquiv 2 k).symm.injective h))

/-- The two positions used by the physical controls. -/
def checkBit (a : ℕ) (i : Fin 2) : Fin (width a) := i.castAdd (Nat.clog 2 a)

variable [Fintype I]

/-- An injection into the binary register including the two checks. -/
def encode (p r : I → Bool) : I ↪ Reg (width (Fintype.card I)) :=
  flagged p r (Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [Reg,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact Nat.le_pow_clog one_lt_two _)))

theorem first_check (p r : I → Bool) (x : I) :
    encode p r x (checkBit (Fintype.card I) 0) = p x :=
  prefix_read _ _ _

theorem second_check (p r : I → Bool) (x : I) :
    encode p r x (checkBit (Fintype.card I) 1) = r x :=
  prefix_read _ _ _

/-- Number of expanded addresses for the m jumps and q supplied terms. -/
def labels (m q : ℕ) := (m+1)*(1+q+m*q^2)

theorem label_size (m q : ℕ) :
    Fintype.card (Option (Fin m) × Label m q) = labels m q := by
  rw [Fintype.card_prod,Fintype.card_option,Fintype.card_fin,label_count,labels]

end Qatlib.Papers.LindbladSim16.MainResults.Native
