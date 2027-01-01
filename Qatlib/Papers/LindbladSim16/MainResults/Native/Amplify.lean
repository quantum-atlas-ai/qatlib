/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Flags
public import Qatlib.Papers.LindbladSim16.MainResults.Native.Projectors

@[expose] public section

/-!
# The full amplified segment at elementary-gate cost

The adjoint, both logical reflections, dilution and even the source's
global sign are implemented on the same work register.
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

open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Concepts.BlockEncoding.Encoding

variable {r : ℕ}


/-- Cost including three batch calls, both checks and a global sign. -/
def fullCost (g r : ℕ) := 3*(r*g+denseCost 1)+2*(256*(r+1)^2)+denseCost 1

variable {A : Type} [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
  (R : Rows D J A) (d : Fin D ↪ Reg n) (j₀ : J) (z : A)

theorem compile_batch (hc : Compiles (pair (address j₀ z) d) (R.circuit j₀ z) g)
    (h : R.weight^r ≤ 4) :
    Compiles (pair (registers j₀ z r) d) (batch R j₀ z r) (r*g + denseCost 1) := by
  have hu := nonnegativePrepare_unitary _ false
    (amplitude_nonneg (dilution_nonneg R r))
    (amplitude_sq (dilution_nonneg R r) (dilution_le R h))
  exact (hc.series r).fresh ((dense digit (by decide) hu).left d)

theorem compile_full (hc : Compiles (pair (address j₀ z) d) (R.circuit j₀ z) g)
    (hp : 0 < R.weight) (h : R.weight^r ≤ 4) :
    Compiles (pair (registers j₀ z r) d)
      (full (batch R j₀ z r) (initial j₀ z r) (success z r)) (fullCost g r) := by
  have hv := compile_batch R d j₀ z hc h
  have hu := hv.adjoint (batch_unitary R j₀ z hp h)
  have hi := (initial_mark j₀ z r).left d
  have hs := (success_mark j₀ z r).left d
  have hg := (global_mark j₀ z r).left d
  rw [source_signs]
  exact Compiles.increase _ (hg.mul ((((hv.mul hi).mul hu).mul hs).mul hv)) (by
    unfold fullCost
    omega)

end Qatlib.Papers.LindbladSim16.MainResults.Native
