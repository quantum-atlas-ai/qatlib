/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Proposal.Layout

@[expose] public section

/-!
# Direct compilation of each unconditioned proposal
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

variable [Fintype I] [DecidableEq I] {w : I → ℝ} {F : ℕ → ℝ} {M : ℝ}

/-- Independent position and payload price, per slot. -/
def packetCost (a b : ℕ) :=
  b*denseCost 1 + denseCost (width a)

/-- Count followed by h independent position and payload draws. -/
def sampleCost (a b h : ℕ) :=
  denseCost (width (h+1)) + h*packetCost a b

/-- Matrix on the count and fixed-size sample, excluding the live bit. -/
def draw (z : I) (w : I → ℝ) (F : ℕ → ℝ) (b h : ℕ) :=
  load (0 : Fin (h+1)) (fun i => F i / total h F) ⊗ₖ
    Rejection.slots (h:=h) (fun _ => uniform b ⊗ₖ load z (categorical z w))

theorem compile_draw (z : I) (hw : ∀ i, 0 ≤ w i) (hb : Budget h F M) (b : ℕ) :
    Compiles (sampleCode I b h) (draw z w F b h) (sampleCost (Fintype.card I) b h) :=
  (dense (countCode h) (width_pos _) (count_unitary hb)).tensor
    (repeat_compile ((uniform_compiles b).tensor
      (dense (small I) (width_pos _) (category_unitary z hw))) h)

theorem compile_trial (z : I) (hw : ∀ i, 0 ≤ w i) (hb : Budget h F M) (b : ℕ) :
    Compiles (trialCode I b h) (propose (uniform b) z w F M h)
      (denseCost 1 + sampleCost (Fintype.card I) b h) :=
  (dense digit (by decide) (coin_unitary hb.coin)).tensor (compile_draw z hw hb b)

variable (L : Lists D m q) {t : ℝ}

/-- One complete jump proposal, before filtering collisions. -/
def jumpCost (m b h : ℕ) :=
  denseCost 1 + sampleCost (Fintype.card (Option (Fin m))) b h

theorem jump_compiles (ht : 0 ≤ t) (hs : ((2^b:ℕ):ℝ)*(t*L.scale) ≤ Real.log 2)
    (h : ℕ) :
    Compiles (jumpCode m b h) (Rejection.jumpLoad L t (uniform b) h)
      (jumpCost m b h) :=
  compile_trial none (Draw.jump_nonneg L t) (Draw.jump_ok L ht hs h) b

end Qatlib.Papers.LindbladSim16.MainResults.Proposal
