/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Addressed.Records
public import Qatlib.Papers.LindbladSim16.MainResults.Addressed.Binary

@[expose] public section

/-!
# Compile the full low-weight phased selection using small records only

The redundant record fields occupy real qubits in the physical code.
Their preparation is charged separately. A single record includes a phase
flag and one original joint row address, independent of the time grid.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Addressed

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

open Qatlib.Papers.LindbladSim16.MainResults.Native
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (lookup Small vacant)

variable {c h k : ℕ} {A : Type}

variable [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
  (R : Rows D J A) (z : J × A)

/-- An ordinary binary code for the labels of the fixed small table. -/
def field (J A : Type) [Fintype J] [Fintype A] :=
  Native.flagged (fun _ : Bool × J × A => false) (fun _ => false) (alphabet _)

/-- Ordered purifier and joint slot records, without a dense numbering
of the low-weight word space. -/
def rawWidth (J A : Type) [Fintype J] [Fintype A] (r h : ℕ) :=
  space (location J r) h + space (location (J × A) r) h

/-- Both checks are stored before the two ordered sparse records. -/
def base (z : J × A) (r h : ℕ) :
    LabelPair z r h ↪ Reg (2 + rawWidth J A r h) :=
  flagged (fun x => decide (x = (vacant z.1 r h,vacant z r h)))
    (passed (vacant z r h)) (pair (sparse z.1 r h) (sparse z r h))

/-- Total control bits in the redundant encoding. -/
def bits (_z : J × A) (r h : ℕ) :=
  2 + rawWidth J A r h + space (width (Fintype.card (Bool × J × A))) h

/-- A logical label is represented by both its base address and its
explicit sparse record sequence. -/
def code (r h : ℕ) : LabelPair z r h ↪ Reg (bits z r h) :=
  store (base z r h) (field J A) (records R z)

/-- Elementary price of one small controlled record, including all
possible scalar phases. -/
def readCost (n a : ℕ) := denseCost (width a)+n*denseCost (width a+1)

/-- The original branch selection including the phases of the retained
coefficients. No preparation matrix occurs in this estimate. -/
theorem slots (d : Fin D ≃ Reg n) (hp : ∀ j a, IsString d (R.gate j a))
    (hc : R.coeff z.1 z.2 = 1) (hg : R.gate z.1 z.2 = 1) (r h : ℕ) :
    let C := Truncation.compressed R z r h
    Compiles (pair (code R z r h) d.toEmbedding)
      (select (fun x : LabelPair z r h => branchGate C x.1 x.2))
      (h*readCost n (Fintype.card (Bool × J × A))) := by
  intro C
  have hs := select_terms d (field J A) (width_pos _) (access R) (access_string R d hp)
  have hu := stored_selection (base z r h)
    (records R z) hs
  simp only [records_eq R z hc hg] at hu
  exact hu

end Qatlib.Papers.LindbladSim16.MainResults.Addressed
