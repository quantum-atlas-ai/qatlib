/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Proposal.Read

@[expose] public section

/-!
# Inserting a small register while preserving every spectator bit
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

variable (w : Fin a ↪ Fin b) (y : Reg b)

/-- Write a small word on the designated wires, keeping all other bits
of a larger basis label unchanged. -/
def insertWord (x : Reg a) (j : Fin b) :=
  if h : ∃ i, w i = j then x h.choose else y j

theorem insert_read (x : Reg a) (i : Fin a) : insertWord w y x (w i) = x i := by
  have h : ∃ j, w j = w i := ⟨i,rfl⟩
  rw [insertWord,dite_eq_left h,show h.choose = i from w.injective h.choose_spec]

/-- The insertion is isometric on basis states. -/
def insert (w : Fin a ↪ Fin b) (y : Reg b) : Reg a ↪ Reg b where
  toFun := insertWord w y
  inj' := by
    intro x x' h
    funext i
    exact ((insert_read w y x i).symm.trans (congrFun h (w i))).trans (insert_read _ _ _ _)

theorem insert_place : Placement w (insert w y) := by
  refine ⟨insert_read w y,?_⟩
  intro x i u
  funext j
  by_cases h : ∃ l, w l = j
  · obtain ⟨l,rfl⟩ := h
    by_cases hi : l=i
    · subst l
      rw [Function.update_self]
      exact (insert_read w y _ _).trans (Function.update_self _ _ _)
    · rw [Function.update_of_ne (w.injective.ne hi)]
      exact (insert_read w y _ _).trans ((Function.update_of_ne hi _ _).trans
        (insert_read w y _ _).symm)
  · rw [Function.update_of_ne (show j ≠ w i from fun e => h ⟨i,e.symm⟩)]
    simp [insert,insertWord,h]

theorem insert_same (x : Reg a) (h : ∀ i, y (w i) = x i) : insert w y x = y := by
  funext j
  by_cases hh : ∃ i, w i = j
  · obtain ⟨i,rfl⟩ := hh
    exact (insert_read _ _ _ _).trans (h _).symm
  · exact dite_eq_right hh

end Qatlib.Papers.LindbladSim16.MainResults.Proposal
