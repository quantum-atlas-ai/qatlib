/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Completion.Replace
public import Qatlib.Papers.LindbladSim16.MainResults.Completion.Probability

@[expose] public section

/-!
# The alternative preparations carry their actual elementary prices

No operation on a logical address is postulated for free. Every gate
word must preserve the given code, but its completion on unused columns
can be chosen to make the circuit efficient.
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


variable {e : J × A ↪ Reg b} {d : Fin D ↪ Reg n}

theorem compiled_row (hm : Matches R j₀ z B P)
    (hb : Compiles e B u) (hp : Compiles e P v)
    (hs : Compiles (pair e d) (select (table R)) g) :
    Compiles (pair e d) (row (table R) B P) (2*u+v+g) := by
  rw [row,forward]
  exact Native.Compiles.increase _
    (((hb.adjoint hm.1).left d).mul (hs.mul ((hb.mul hp).left d))) (by omega)

theorem compiled_batch
    (hc : Compiles (pair e d) (row (table R) B P) g) (hs : R.weight^1 ≤ 4) :
    Compiles (pair (Native.tape e 1) d) (replacement R B P 1)
      (1*g + Native.denseCost 1) := by
  have hu := nonnegativePrepare_unitary _ false
    (amplitude_nonneg (dilution_nonneg R 1))
    (amplitude_sq (dilution_nonneg R 1) (dilution_le R hs))
  exact (hc.series 1).fresh ((Native.dense Native.digit (by decide) hu).left d)

theorem compiled_full (he : Tagged e j₀ z) (hm : Matches R j₀ z B P)
    (hc : Compiles (pair e d) (row (table R) B P) g) (hs : R.weight^1 ≤ 4) :
    Compiles (pair (Native.tape e 1) d)
      (full (replacement R B P 1) (initial j₀ z 1) (success z 1)) (Native.fullCost g 1) := by
  have hv := compiled_batch hc hs
  have hu := hv.adjoint (hm.stage hs)
  have hi := he.initial.left d
  have hx := he.success.left d
  have hg := (global_sign e).left d
  rw [Native.source_signs]
  exact Native.Compiles.increase _ (hg.mul ((((hv.mul hi).mul hu).mul hx).mul hv)) (by
    unfold Native.fullCost
    omega)

/-- Every legal tagged implementation, including the alternatives with
unconstrained phases, realizes the original channel on all repetitions. -/
theorem compiled_power (d : Fin D ≃ Reg n) (he : Tagged e j₀ z)
    (hm : Matches R j₀ z B P)
    (hc : Compiles (pair e d.toEmbedding) (row (table R) B P) g)
    (hp : 0 < R.weight) (hs : R.weight^1 ≤ 4) (k : ℕ) :
    Realized d (k*(b+1)) ((simulated R j₀ z hp hs).map^k)
      (k*(b+1)+k*Native.fullCost g 1) := by
  have hu := compiled_full he hm hc hs
  have h := Native.realize_power _ (initial j₀ z 1) d (Native.tape e 1) hu k
  rw [Native.space_eq,Native.space_eq,one_mul] at h
  rw [←hm.physical hp hs]
  exact h

end Qatlib.Papers.LindbladSim16.MainResults.Completion
