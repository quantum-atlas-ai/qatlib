/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Addressed.Tagged

@[expose] public section

/-!
# Elementary costs for a complete compressed channel on a tagged layout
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
  (R : Rows D J A) (d : Fin D ≃ Reg n) {e : J × A ↪ Reg b} {j₀ : J} {z : A}

theorem batch_one (hc : Compiles (pair e d.toEmbedding) (R.circuit j₀ z) g)
    (hs : R.weight^1 ≤ 4) :
    Compiles (pair (tape e 1) d.toEmbedding) (batch R j₀ z 1) (1*g + denseCost 1) := by
  have hu := nonnegativePrepare_unitary _ false
    (amplitude_nonneg (dilution_nonneg R 1))
    (amplitude_sq (dilution_nonneg R 1) (dilution_le R hs))
  exact (hc.series 1).fresh ((dense digit (by decide) hu).left d.toEmbedding)

theorem full_one (he : Tagged e j₀ z)
    (hc : Compiles (pair e d.toEmbedding) (R.circuit j₀ z) g)
    (hp : 0 < R.weight) (hs : R.weight^1 ≤ 4) :
    Compiles (pair (tape e 1) d.toEmbedding)
      (full (batch R j₀ z 1) (initial j₀ z 1) (success z 1)) (fullCost g 1) := by
  have hv := batch_one R d hc hs
  have hu := hv.adjoint (batch_unitary R j₀ z hp hs)
  have hi := he.initial.left d.toEmbedding
  have hm := he.success.left d.toEmbedding
  have hg := (global_sign e).left d.toEmbedding
  rw [source_signs]
  exact Compiles.increase _ (hg.mul ((((hv.mul hi).mul hu).mul hm).mul hv)) (by
    unfold fullCost
    omega)

/-- Keep all clean work registers and trace them out only after the last
segment. The cost of initializing every record is included. -/
theorem amplify_one (he : Tagged e j₀ z)
    (hc : Compiles (pair e d.toEmbedding) (R.circuit j₀ z) g)
    (hp : 0 < R.weight) (hs : R.weight^1 ≤ 4) (k : ℕ) :
    Realized d (k*(b+1)) ((simulated R j₀ z hp hs).map^k)
      (k*(b+1)+k*fullCost g 1) := by
  have hu := full_one R d he hc hp hs
  have h := realize_power _ (initial j₀ z 1) d (tape e 1) hu k
  rw [space_eq,space_eq,one_mul] at h
  exact h

end Qatlib.Papers.LindbladSim16.MainResults.Addressed
