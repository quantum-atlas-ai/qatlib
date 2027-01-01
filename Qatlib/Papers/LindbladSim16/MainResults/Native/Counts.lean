/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Native.Power
public import Qatlib.Papers.LindbladSim16.MainResults.Native.Amplify

@[expose] public section

/-!
# Elementary gate and clean work counts for repeated amplified segments

The number a counts the joint row and indicator labels. Gate counts
include writing the input labels, all reflection controls and all
coefficient-dependent matrices.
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


/-- Number of clean auxiliary qubits, retaining all work to the end. -/
def workspace (a k r : ℕ) := k*(r*width a+1)

/-- Elementary gates of the entire k-segment circuit. -/
def gates (n a k r : ℕ) :=
  workspace a k r + k*fullCost (rowCost n (width a)) r

variable {A : Type} [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]

set_option synthInstance.maxSize 4096 in
/-- Unconditional elementary circuit for any product-string row table
in the dilution range. -/
theorem rows_power (R : Rows D J A) (d : Fin D ≃ Reg n)
    (hr : ∀ j a, IsString d (R.gate j a)) (j₀ : J) (z : A)
    (hp : 0 < R.weight) (hs : R.weight^r ≤ 4) (k : ℕ) :
    Realized d (workspace (Fintype.card (J × A)) k r)
      ((simulated R j₀ z hp hs).map^k) (gates n (Fintype.card (J × A)) k r) := by
  have hc := compile_rows d (address j₀ z) (width_pos _) R hr hp j₀ z
  have hu := compile_full R d.toEmbedding j₀ z hc hp hs
  have h := realize_power _ (initial j₀ z r) d (registers j₀ z r) hu k
  rw [space_eq,space_eq] at h
  exact h

set_option synthInstance.maxSize 4096 in
theorem segment_power (L : Lists D m q) (d : Fin D ≃ Reg n)
    (h : ProductLists d L) {t : ℝ} (ht : 0 ≤ t)
    (hs : (L.rows t).weight^r ≤ 4) (k : ℕ) :
    Realized d (workspace (labels m q) k r)
      ((segment L ht hs).map^k) (gates n (labels m q) k r) := by
  have hh := rows_power (L.rows t) d h.gate none (zeroLabel m q) (L.weight_pos ht) hs k
  rw [label_size] at hh
  exact hh

end Qatlib.Papers.LindbladSim16.MainResults.Native
