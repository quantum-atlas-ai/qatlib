/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Proposal.Read
public import Qatlib.Papers.LindbladSim16.MainResults.Rejection.Target

@[expose] public section

/-!
# The physical binary layout of both proposals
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

open Qatlib.Papers.LindbladSim16.MainResults.Draw (Trial Sample)
open Qatlib.Papers.LindbladSim16.MainResults.Conditional (Jump Marked Record)

/-- A binary numbering for the small original alphabet, with two
fixed zeros to give a positive width even for one-letter alphabets. -/
def small (I : Type) [Fintype I] : I ↪ Reg (width (Fintype.card I)) :=
  flagged (fun _ => false) (fun _ => false) (alphabet _)

/-- Count zero through h in ordinary binary notation on the low wires. -/
def countCode (h : ℕ) : Fin (h+1) ↪ Reg (width (h+1)) :=
  flagged (fun _ => false) (fun _ => false) (binary (h+1))

/-- One physical time and letter pair. -/
def packet (I : Type) [Fintype I] (b : ℕ) :=
  pair (timeCode b) (small I)

/-- Count and the full set of h independent proposal slots. -/
def sampleCode (I : Type) [Fintype I] (b h : ℕ) :=
  pair (countCode h) (many (packet I b) h)

/-- Live bit, count, and slots. -/
def trialCode (I : Type) [Fintype I] (b h : ℕ) :=
  pair digit (sampleCode I b h)

/-- The proposal uses linearly many copies of each time digit,
regardless of how many occupied words are possible. -/
def trialBits (a b h : ℕ) :=
  1 + (width (h+1) + space (space 1 b + width a) h)

/-- The outer proposal. -/
def jumpCode (m b h : ℕ) :
    Jump m (2^b) h ↪ Reg (trialBits (Fintype.card (Option (Fin m))) b h) :=
  trialCode (Option (Fin m)) b h

/-- The inner proposal includes independent jump marks. -/
def markedCode (m q b h : ℕ) :=
  pair (trialCode (Label m q) b h) (many (small (Label m q)) h)

/-- Joint record width prior to any reversible scratch. -/
def recordBits (m q b h : ℕ) :=
  trialBits (Fintype.card (Option (Fin m))) b h +
    (trialBits (Fintype.card (Label m q)) b h + space (width (Fintype.card (Label m q))) h)

/-- Raw independent binary proposal records. -/
def recordCode (m q b h : ℕ) : Record m q (2^b) h ↪ Reg (recordBits m q b h) :=
  pair (jumpCode m b h) (markedCode m q b h)

theorem readCount (I : Type) [Fintype I] (b h : ℕ) :
    Reads (trialCode I b h) (countCode h) (fun x => x.2.1) :=
  (Reads.second _ _).trans (Reads.first _ _)

theorem readSlots (I : Type) [Fintype I] (b h : ℕ) :
    Reads (trialCode I b h) (many (packet I b) h) (fun x => x.2.2) :=
  (Reads.second _ _).trans (Reads.second _ _)

theorem readLabel (I : Type) [Fintype I] (b : ℕ) (i : Fin h) :
    Reads (trialCode I b h) (small I) (fun x => (x.2.2 i).2) :=
  ((readSlots I b h).trans (Reads.at_index _ i)).trans (Reads.second _ _)

end Qatlib.Papers.LindbladSim16.MainResults.Proposal
