/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Rejection.Uniform
public import Qatlib.Papers.LindbladSim16.MainResults.Rejection.Selection

@[expose] public section

/-!
# Explicit physical preparations and selection realize the compressed simulator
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


open Qatlib.Papers.LindbladSim16.MainResults.Refinement (prob)
open scoped Classical

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {h a c : ℕ} {U : Matrix I I ℂ} {V : Matrix J J ℂ}

open Qatlib.Papers.LindbladSim16.MainResults.Draw (Budget coin total categorical slot trial Trial)

variable {W : Matrix (Fin r) (Fin r) ℂ} {o : Fin r} {z : I}
  {w : I → ℝ} {F : ℕ → ℝ} {M : ℝ}

open Qatlib.Papers.LindbladSim16.MainResults.Draw
  (pass output jumpTable jumpPrior jumpTrial keep)
open Qatlib.Papers.LindbladSim16.MainResults.Conditional
  (Jump Marked Record Selects purifier good proposal coefficients marks driftTable driftPrior driftTrial)
open Qatlib.Papers.LindbladSim16.MainResults.Mass
  (normalization background freeMass activeMass)

variable (L : Lists D m q) {t : ℝ}
set_option synthInstance.maxSize 4096

open Qatlib.Papers.LindbladSim16.MainResults.Truncation
  (bypass vacant compressed channel identity_branch)
open Qatlib.Papers.LindbladSim16.MainResults.Refinement (operation stage)
open Qatlib.Papers.LindbladSim16.MainResults.Completion (raw)

/-- The starting outer register on a dyadic mesh. -/
def initialJump (m b h : ℕ) : Jump m (2^b) h :=
  blank ⟨0,by positivity⟩ none h

/-- The starting inner register on a dyadic mesh. -/
def initialMarked (m q b h : ℕ) : Marked m q (2^b) h :=
  empty m q h ⟨0,by positivity⟩

theorem exact_target (ht : 0 ≤ t) (hs : ((2^b:ℕ):ℝ)*(t*L.scale) ≤ Real.log 2)
    (h : ℕ) :
    Refinement.Target (chronological L t)
      (indicators L t (uniform b) ⟨0,by positivity⟩)
      (jumps L t (uniform b) ⟨0,by positivity⟩ h)
      (initialJump m b h) (initialMarked m q b h) L t (2^b) h :=
  target L ht hs (uniform_unitary b) uniform_prob (selects L t)

end Qatlib.Papers.LindbladSim16.MainResults.Rejection
