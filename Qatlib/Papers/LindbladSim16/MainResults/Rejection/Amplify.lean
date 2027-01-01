/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Rejection.Target

@[expose] public section

/-!
# Amplification of a sampled physical row on arbitrary label spaces
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Rejection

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


open Qatlib.Papers.LindbladSim16.MainResults.Truncation
  (bypass vacant compressed channel identity_branch)
open Qatlib.Papers.LindbladSim16.MainResults.Refinement (operation stage)
open Qatlib.Papers.LindbladSim16.MainResults.Completion (raw)

variable [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A] {h : ℕ}
  {G : J × A → Operator D} {B : J → Matrix A A ℂ} {P : Matrix J J ℂ}
  {j₀ : J} {z : A} {L : Lists D m q} {t : ℝ}

set_option synthInstance.maxSize 4096

/-- One sampled operation with the original dilution, both reflections
and all physical auxiliary systems discarded unconditionally. -/
def discardedRow (L : Lists D m q) (t : ℝ) (r h : ℕ)
    (G : J × A → Operator D) (B : J → Matrix A A ℂ) (P : Matrix J J ℂ)
    (j₀ : J) (z : A) :=
  raw (full (stage (compressed (L.rows t) (bypass m q) r h)
      (operation G B P) 1) (initial j₀ z 1) (success z 1)) (initial j₀ z 1)

theorem physical_row (ht : 0 ≤ t) (hs : r*(t*L.scale) ≤ Real.log 2)
    (hm : Refinement.Target G B P j₀ z L t r h)
    (hG : ∀ x, G x ∈ Matrix.unitaryGroup _ ℂ)
    (hB : ∀ j, B j ∈ Matrix.unitaryGroup _ ℂ)
    (hP : P ∈ Matrix.unitaryGroup _ ℂ) :
    discardedRow L t r h G B P j₀ z =
      (channel (L.rows t) (bypass m q) (identity_branch L t) h
        (L.short_weight ht r hs)).map := by
  unfold Refinement.Target at hm
  exact Refinement.Models.physical (r:=1) hm hG hB hP
    (Truncation.compressed_pos _ _ (identity_branch L t) r h)
    (Truncation.compressed_le _ _ h (L.short_weight ht r hs))

end Qatlib.Papers.LindbladSim16.MainResults.Rejection
