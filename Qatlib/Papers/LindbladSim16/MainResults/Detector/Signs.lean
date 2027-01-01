/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Detector.Table

@[expose] public section

/-!
# All rejection and amplification signs as computed Boolean tests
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

def inBits (m q b h : ℕ) := Proposal.recordBits m q b h
def outBits (m b h : ℕ) := Proposal.trialBits (Fintype.card (Option (Fin m))) b h
def innerBits (m q b h : ℕ) :=
  Proposal.trialBits (Fintype.card (Label m q)) b h +
    Native.space (width (Fintype.card (Label m q))) h

def signsCost (m q b h : ℕ) :=
  (((inBits m q b h*2+outBits m b h*2)+innerBits m q b h*2)+1) +
    (presentCost (Fintype.card (Label m q)) h+3)

theorem initial_joint :
    Has (ready m q b h)
      (fun i => decide (i = (initialJump m b h,initialMarked m q b h))) (inBits m q b h*2) :=
  Boolean.equals ready_constants (e:=recordCode m q b h) (x:=id)
    (Set.subset_union_left.trans ready_start) _

theorem initial_outer :
    Has (ready m q b h) (fun i => decide (i.1 = initialJump m b h)) (outBits m b h*2) :=
  Boolean.equals ready_constants (jump_bits.trans ready_start) _

theorem initial_inner :
    Has (ready m q b h) (fun i => decide (i.2 = initialMarked m q b h)) (innerBits m q b h*2) :=
  Boolean.equals ready_constants (marked_bits.trans ready_start) _

theorem pass_bit :
    Has (ready m q b h) (fun i => decide (pass none i.1)) 1 := by
  have he := (Boolean.available (ready_start (m:=m) (q:=q) (b:=b) (h:=h) outer_coin)).binary
    (Boolean.available outer_ok) Bool.and
  refine he.iff fun i => ?_
  simp only [decide_eq_true_eq,Bool.and_eq_true,outerOK]
  rfl

theorem good_bit :
    Has (ready m q b h)
      (fun i => decide (good (purifier i.1) (zeroLabel m q) i.2))
      (presentCost (Fintype.card (Label m q)) h+3) := by
  have hm := present ((inner_data (m:=m) (q:=q) (b:=b) (h:=h)).trans ready_start) ready_constants
    (inner_active.trans (base_work.trans Set.subset_union_left)) (zeroLabel m q)
  have h₁ := hm.binary (Boolean.available (ready_start inner_coin)) (fun x y => y && x)
  have h₂ := (h₁.binary (Boolean.available unique) Bool.and).binary
    (Boolean.available bounded) Bool.and
  refine h₂.iff fun i => ?_
  simp only [decide_eq_true_eq,Bool.and_eq_true]
  simp only [and_assoc]
  exact (Timeline.events_iff i).symm

theorem signs (m q b h : ℕ) :
    Net (ready m q b h) (Meters.tests m q b h) (signsCost m q b h) := by
  have h₀ := Net.both (initial_joint (m:=m) (q:=q) (b:=b) (h:=h)) initial_outer
  have h₁ := ((h₀.both initial_inner).both pass_bit).both good_bit
  refine h₁.right ?_
  intro x hx
  simp only [Meters.tests,Meters.checks,Set.mem_insert_iff,Set.mem_union,
    Set.mem_singleton_iff] at hx ⊢
  tauto

end Qatlib.Papers.LindbladSim16.MainResults.Detector
