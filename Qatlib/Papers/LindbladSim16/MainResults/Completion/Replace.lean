/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Completion.Canonical

@[expose] public section

/-!
# All legal repetitions and the amplified physical channel are unchanged

Only the probabilities of the specified columns need to be realized by
the auxiliary state-preparation circuits. The assertion is exact and
uses no small-error hypothesis on the Euler products.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Completion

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


variable [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
variable {R : Rows D J A} {j₀ : J} {z : A}
variable {B P : Matrix (J × A) (J × A) ℂ}


/-- The same repeated amplification input with the two auxiliary
preparations freely completed. -/
def replacement (R : Rows D J A) (B P : Matrix (J × A) (J × A) ℂ) (r : ℕ) :
    Gate (Tape J A r) D :=
  fresh (series (row (table R) B P) r) (dilute D (R.root^r / 2))

theorem Matches.stage (hm : Matches R j₀ z B P) (h : R.weight^r ≤ 4) :
    replacement R B P r ∈ Matrix.unitaryGroup _ ℂ :=
  fresh_unitary (series_unitary hm.unitary r)
    (dilute_unitary _ (dilution_nonneg R r) (dilution_le R h))

theorem Matches.raw_stage (hm : Matches R j₀ z B P) (r : ℕ) :
    Completion.raw (replacement R B P r) (initial j₀ z r) =
      Completion.raw (batch R j₀ z r) (initial j₀ z r) := by
  rw [replacement,batch,initial,raw_fresh,raw_fresh,raw_series,raw_series,hm.raw]

theorem Matches.passed_stage (hm : Matches R j₀ z B P) (r : ℕ) :
    Completion.accepted (replacement R B P r) (initial j₀ z r) (success z r) =
      Completion.accepted (batch R j₀ z r) (initial j₀ z r) (success z r) := by
  unfold success
  rw [replacement,batch,initial,accepted_fresh,accepted_fresh,
    accepted_series,accepted_series,hm.accepted]

/-- No alignment of phases between preparations or dependence on their
other columns is required for the final channel identity. -/
theorem Matches.physical (hm : Matches R j₀ z B P) (hp : 0 < R.weight)
    (h : R.weight^r ≤ 4) :
    Completion.raw (full (replacement R B P r) (initial j₀ z r) (success z r)) (initial j₀ z r) =
      (simulated R j₀ z hp h).map :=
  same_output (hm.stage h) (batch_unitary R j₀ z hp h) (hm.raw_stage r) (hm.passed_stage r)

end Qatlib.Papers.LindbladSim16.MainResults.Completion
