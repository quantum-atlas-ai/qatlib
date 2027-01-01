/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Detector.Mix

@[expose] public section

/-!
# Routing both lists to the h occupied fields
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Detector

open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Bitonic (fields ports)
open Qatlib.Papers.LindbladSim16.MainResults.Boolean (Has Constants)
open Qatlib.Papers.LindbladSim16.MainResults.Wires (bits source Net Signals)
open Qatlib.Papers.LindbladSim16.MainResults.Native (digit pair width many)
open Qatlib.Papers.LindbladSim16.MainResults.Proposal
  (small countCode packet sampleCode trialCode jumpCode markedCode recordCode)
open Qatlib.Papers.LindbladSim16.MainResults.Rejection (timeCode)
open Qatlib.Papers.LindbladSim16.MainResults.Draw (Sample Trial keep pass)
open Qatlib.Papers.LindbladSim16.MainResults.Timeline
  (Present stamp mask jumps events level available capacity)

open scoped Classical

variable {I X Y : Type} {h b a m q : ℕ} {A : Signals I}

open Qatlib.Papers.LindbladSim16.MainResults.Conditional (Record Jump Marked good purifier)
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition (Label zeroLabel)
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (bypass)
open Qatlib.Papers.LindbladSim16.MainResults.Meters (letter size Ordered)
open Qatlib.Papers.LindbladSim16.MainResults.Rejection (initialJump initialMarked)

set_option synthInstance.maxSize 4096

/-- Output-facing contents of the second sorting network. -/
def table (i : Raw m q b h) :=
  Events.readout (capacity h) (available h) ⟨0,by positivity⟩ (bypass m q) (events i)

def outputs (m q b h : ℕ) := Timeline.outputs m q h (r:=2^b) ⟨0,by positivity⟩

def facts (m q b h : ℕ) :=
  Events.flags (events (m:=m) (q:=q) (r:=2^b) (h:=h)) h ∪
    fields (letter m q) (table (b:=b) (h:=h))

def ready (m q b h : ℕ) := work m q b h ∪ facts m q b h

theorem sort (m q b h : ℕ) :
    Net (work m q b h) (facts m q b h)
      (Events.price (size m q) b (level h) h) :=
  Events.compute work_constants joint_fields (capacity h) (available h)
    ⟨0,by positivity⟩ (bypass m q)

theorem data_bits :
    bits (Meters.data (outputs m q b h)) ⊆ ready m q b h := by
  refine Boolean.many_bits (e:=letter m q) (x:=outputs m q b h) ?_
  intro j
  exact (Bitonic.read _ (table (m:=m) (q:=q) (b:=b) (h:=h)) j.rev).trans
    (fun _ hx => .inr (.inr hx))

theorem ready_start : start m q b h ⊆ ready m q b h :=
  raw_work.trans Set.subset_union_left

theorem ready_constants : Constants (ready m q b h) :=
  work_constants.mono Set.subset_union_left

theorem outer_ok : outerOK ∈ ready m q b h := .inl (.inl (.inr rfl))

theorem unique : (fun i : Raw m q b h => decide (Events.Unique (events i))) ∈ ready m q b h :=
  .inr (.inl (.inl rfl))

theorem bounded : (fun i : Raw m q b h => decide (Events.live (events i) ≤ h)) ∈ ready m q b h :=
  .inr (.inl (.inr rfl))

end Qatlib.Papers.LindbladSim16.MainResults.Detector
