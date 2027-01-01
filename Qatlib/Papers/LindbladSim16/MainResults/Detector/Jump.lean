/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Detector.Inputs

@[expose] public section

/-!
# Computing the jump validity flag once for every later use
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

/-- Both sets of count comparisons on the input labels. -/
def prefixFlags (m q b h : ℕ) :=
  active (fun i : Raw m q b h => i.1.2) ∪ active (fun i => i.2.1.2)

def base (m q b h : ℕ) := start m q b h ∪ prefixFlags m q b h

def outerOK (i : Raw m q b h) := decide (keep none i.1.2)

def jumpSize (m : ℕ) := width (Fintype.card (Option (Fin m)))

/-- The unmarked jump validation uses a single sorting network. -/
def validateCost (m b h : ℕ) :=
  Events.price (jumpSize m) b (level h) h +
    presentCost (Fintype.card (Option (Fin m))) h + 1

theorem prepare (m q b h : ℕ) :
    Net (start m q b h) (prefixFlags m q b h) (activationCost h + activationCost h) :=
  (activate outer_data (Boolean.constants _)).both (activate inner_data (Boolean.constants _))

theorem base_constants : Constants (base m q b h) :=
  (Boolean.constants (recordCode m q b h)).mono Set.subset_union_left

theorem outer_active :
    active (fun i : Raw m q b h => i.1.2) ⊆ base m q b h :=
  fun _ hx => .inr (.inl hx)

theorem inner_active :
    active (fun i : Raw m q b h => i.2.1.2) ⊆ base m q b h :=
  fun _ hx => .inr (.inr hx)

theorem outer_fields :
    fields (Events.code (small _) b) (fun i : Raw m q b h => jumps i.1) ⊆ base m q b h := by
  unfold jumps
  exact stamp_fields (s:=fun i : Raw m q b h => i.1.2) (small (Option (Fin m)))
    (fun i j => (i.1.2.2 j).2) (outer_data.trans Set.subset_union_left)
    outer_active (fun j => (label_bits outer_data j).trans Set.subset_union_left)

theorem validate (m q b h : ℕ) :
    Has (base m q b h) outerOK (validateCost m b h) := by
  have hc : Constants (base m q b h) := base_constants
  have he := Events.compute hc outer_fields (available h) (available h) ⟨0,by positivity⟩ none
  have hu : Has (base m q b h) (fun i => decide (Events.Unique (jumps i.1)))
      (Events.price (jumpSize m) b (level h) h) :=
    he.right (Set.singleton_subset_iff.mpr (.inl (by simp [Events.flags])))
  have hp := present (outer_data.trans Set.subset_union_left) hc outer_active none
  refine (hu.binary hp Bool.and).iff fun i => ?_
  rw [outerOK,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
  exact (Timeline.jumps_iff _).symm

end Qatlib.Papers.LindbladSim16.MainResults.Detector
