/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Detector.Signs
public import Qatlib.Papers.LindbladSim16.MainResults.Meters.Result

@[expose] public section

/-!
# A finite ordinary simulator using computed record tests and chronology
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

/-- Exact upper bound on the combined Boolean computation. -/
def price (m q b h : ℕ) :=
  activationCost h + activationCost h +
    (validateCost m b h + (h +
      (Events.price (size m q) b (level h) h + signsCost m q b h)))

/-- All five sign bits and the original chronological lookup table
are computed with a shared charge for the two sorts. -/
theorem network (m q b h : ℕ) :
    Net (start m q b h)
      (Meters.tests m q b h ∪ bits (Meters.data (outputs m q b h))) (price m q b h) := by
  refine (prepare m q b h).chain ?_
  refine Net.chain (validate m q b h) ?_
  refine (masks m q b h).chain ?_
  refine (sort m q b h).chain ?_
  exact (signs m q b h).keep.right (Set.union_subset Set.subset_union_right
    (data_bits.trans Set.subset_union_left))

theorem computes (m q b h : ℕ) : Meters.Computes m q b h (price m q b h) :=
  ⟨outputs m q b h,Timeline.ordered m q h _,network m q b h⟩

end Qatlib.Papers.LindbladSim16.MainResults.Detector
