/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Detector.Jump

@[expose] public section

/-!
# The second network receives all marks and both active lists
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

def checked (m q b h : ℕ) := base m q b h ∪ {outerOK}

def work (m q b h : ℕ) :=
  checked m q b h ∪ enabled (fun i : Raw m q b h => i.1.2) outerOK

theorem masks (m q b h : ℕ) :
    Net (checked m q b h) (enabled (fun i : Raw m q b h => i.1.2) outerOK) h :=
  enable (p:=outerOK) (.inr rfl) (outer_active.trans Set.subset_union_left)

theorem base_work : base m q b h ⊆ work m q b h := fun _ h => .inl (.inl h)

theorem raw_work : start m q b h ⊆ work m q b h :=
  fun _ h => base_work (.inl h)

theorem work_constants : Constants (work m q b h) := base_constants.mono base_work

theorem forced_bits (j : Fin h) :
    bits (fun i : Raw m q b h => letter m q (Timeline.forcedLabels i.1.2 i.2.2 j))
      ⊆ work m q b h :=
  Boolean.pair_bits (e:=small _) (f:=small _)
    (x:=fun i : Raw m q b h => Timeline.forcedLabels i.1.2 i.2.2 j)
    ((label_bits outer_data j).trans raw_work) ((mark_bits j).trans raw_work)

theorem extra_bits (j : Fin h) :
    bits (fun i : Raw m q b h => letter m q (Timeline.extraLabels none i.2.1.2 j))
      ⊆ work m q b h :=
  Boolean.pair_bits (e:=small _) (f:=small _)
    (x:=fun i : Raw m q b h => Timeline.extraLabels (none : Option (Fin m)) i.2.1.2 j)
    (Boolean.constant_bits (work_constants (m:=m) (q:=q) (b:=b) (h:=h)) (small (Option (Fin m)) none)) ((label_bits inner_data j).trans raw_work)

theorem joint_fields :
    fields (Events.code (letter m q) b) (events (m:=m) (q:=q) (r:=2^b) (h:=h))
      ⊆ work m q b h := by
  let f := fun i : Raw m q b h => Timeline.forcedLabels i.1.2 i.2.2
  let g := fun i : Raw m q b h => Timeline.extraLabels (none : Option (Fin m)) i.2.1.2
  have hf := masked_fields (letter m q) f (p:=outerOK)
    (outer_data.trans raw_work) Set.subset_union_right forced_bits
  have hg := stamp_fields (letter m q) g (inner_data.trans raw_work)
    (inner_active.trans base_work) extra_bits
  unfold events Timeline.both Timeline.merge
  exact (Bitonic.combine _).trans (Set.union_subset hf hg)

end Qatlib.Papers.LindbladSim16.MainResults.Detector
