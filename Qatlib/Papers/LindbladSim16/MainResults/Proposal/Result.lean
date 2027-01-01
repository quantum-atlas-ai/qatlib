/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Proposal.Control

@[expose] public section

/-!
# Ordinary gate cost of both independent draw units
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

open Qatlib.Papers.LindbladSim16.MainResults.Rejection
  (load propose coin_unitary count_unitary category_unitary uniform_compiles repeat_compile)
open Qatlib.Papers.LindbladSim16.MainResults.Draw
  (Budget categorical coin total)

variable (L : Lists D m q) {t : ℝ}

set_option synthInstance.maxSize 4096

/-- Price of a mark on a single jump letter and the corresponding
coefficient label. Neither the time register nor the count is addressed. -/
def markCost (m q : ℕ) :=
  denseCost (width (Fintype.card (Option (Fin m))) + width (Fintype.card (Label m q)))

theorem mark_compiles (t : ℝ) (b h : ℕ) :
    Compiles (pair (jumpCode m b h) (many (small (Label m q)) h))
      (select (fun p : Jump m (2^b) h =>
        Rejection.slots (fun i => Rejection.markLoad L t (p.2.2 i).2)))
      (h*markCost m q) := by
  refine control_slots _ fun i => ?_
  exact from_control (readLabel (Option (Fin m)) b i)
    (Nat.add_pos_left (width_pos _) _) _ (Rejection.markLoad_unitary L t)

/-- Price of one complete conditional proposal. -/
def innerCost (m q b h : ℕ) :=
  (denseCost (width (h+1)+1) + sampleCost (Fintype.card (Label m q)) b h) +
    h*markCost m q

theorem inner_compiles (ht : 0 ≤ t) (hs : ((2^b:ℕ):ℝ)*(t*L.scale) ≤ Real.log 2)
    (h : ℕ) :
    Compiles (recordCode m q b h) (select (Rejection.conditional L t (uniform b)))
      (innerCost m q b h) :=
  control_tensor (drift_compiles L ht hs h) (mark_compiles L t b h)

/-- Both words act on the same physical record, including all live,
count, time and payload bits. They do not include the rejection tests. -/
theorem both (ht : 0 ≤ t) (hs : ((2^b:ℕ):ℝ)*(t*L.scale) ≤ Real.log 2) (h : ℕ) :
    Compiles (recordCode m q b h)
      (Rejection.jumpLoad L t (uniform b) h ⊗ₖ (1 : Matrix (Marked m q (2^b) h) _ ℂ))
      (jumpCost m b h) ∧
    Compiles (recordCode m q b h) (select (Rejection.conditional L t (uniform b)))
      (innerCost m q b h) :=
  ⟨(jump_compiles L ht hs h).left (markedCode m q b h),inner_compiles L ht hs h⟩

end Qatlib.Papers.LindbladSim16.MainResults.Proposal
