/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Addressed.Amplify

@[expose] public section

/-!
# Native circuit ledger for the complete low-weight channel

The charges u and v are exact obligations on two auxiliary preparation
matrices. All other operations including selection and both reflections
are implemented using legal elementary instructions.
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

/-- One physical record per retained slot and two extra flags on the
base address. -/
def workspace (z : J × A) (r h k : ℕ) := k*(bits z r h + 1)

/-- Gates for all k amplified segments, including clean initialization. -/
def charge (z : J × A) (n r h k u v : ℕ) :=
  workspace z r h k + k*fullCost
    (2*u+v+h*readCost n (Fintype.card (Bool × J × A))) 1

variable {u v : ℕ}

set_option synthInstance.maxSize 4096 in
theorem channel (d : Fin D ≃ Reg n) (hp : ∀ j a, IsString d (R.gate j a))
    (hc : R.coeff z.1 z.2 = 1) (hg : R.gate z.1 z.2 = 1)
    (hw : R.weight^r ≤ 4) (hs : Prepares R z r h u v) (k : ℕ) :
    Realized d (workspace z r h k)
      ((Truncation.channel R z hc h hw).map ^ k) (charge z n r h k u v) :=
  amplify_one _ d (tagged R z r h) (row R z d hp hc hg hs)
    (Truncation.compressed_pos R z hc r h) (Truncation.compressed_le R z h hw) k

omit [DecidableEq J] [DecidableEq A] in
theorem split (z : J × A) (n r h k u v : ℕ) :
    charge z n r h k u v =
      k*(bits z r h+1+3*h*readCost n (Fintype.card (Bool × J × A)) +
         4*denseCost 1+2048) + 6*k*u+3*k*v := by
  unfold charge workspace fullCost
  ring

end Qatlib.Papers.LindbladSim16.MainResults.Addressed
