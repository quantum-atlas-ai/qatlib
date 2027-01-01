/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Strings

@[expose] public section

/-!
# Elementary synthesis of whole selected products of single-qubit gates

The number of gates is linear in the data width with a separate cost
for a dense table on the address bits and one target.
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


variable (d : Fin D ≃ Reg n) [Fintype J] [DecidableEq J] (e : J ↪ Reg b)

private theorem selected_subset (V : J → Factors n)
    (hv : ∀ j i, V j i ∈ Matrix.unitaryGroup _ ℂ) (s : Finset (Fin n)) :
    Compiles (pair e d.toEmbedding)
      (select (fun j => string d (fun i => if i ∈ s then V j i else 1)))
      (s.card * denseCost (b+1)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty,ite_false,string_one,select_one,Finset.card_empty,zero_mul]
    exact Compiles.identity _
  | @insert k s hk ih =>
    have h := (local_selection d e k (fun j => V j k) (fun j => hv j k)).mul ih
    rw [select_mul] at h
    rw [Finset.card_insert_of_notMem hk,add_mul,one_mul,add_comm (s.card * _)]
    convert! h using 1
    refine congrArg select (funext fun j => ?_)
    rw [local_string,string_mul]
    refine congrArg (string d) (funext fun i => ?_)
    by_cases hi : i = k
    · subst i; simp [hk]
    · simp [hi]

/-- A complete selected table of unitaries, one tensor product per row,
as an ordinary legal gate list with zero queries. -/
theorem select_strings (V : J → Factors n)
    (hv : ∀ j i, V j i ∈ Matrix.unitaryGroup _ ℂ) :
    Compiles (pair e d.toEmbedding) (select (fun j => string d (V j)))
      (n * denseCost (b+1)) := by
  simpa using selected_subset d e V hv Finset.univ

end Qatlib.Papers.LindbladSim16.MainResults.Native
