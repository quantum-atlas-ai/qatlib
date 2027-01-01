/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Timeline.Result

@[expose] public section

/-!
# Computing active-slot flags and the nonblank prefix test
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

/-- Exactly the signals for the active count prefix. -/
def active (s : I → Sample X (2^b) h) : Signals I :=
  Set.range (fun j : Fin h => fun i => decide (j.val < (s i).1.val))

def activationCost (h : ℕ) := h*(4*Nat.clog 2 (h+1)+1)

def presentCost (a h : ℕ) := h*(width a*2+2)

variable [Fintype X] {s : I → Sample X (2^b) h}
  (hs : bits (fun i => sampleCode X b h (s i)) ⊆ A)

include hs

theorem activate (hc : Constants A) :
    Net A (active s) (activationCost h) := by
  have hh : bits (fun i => countCode h (s i).1) ⊆ A :=
    Boolean.first_bits (e:=countCode h) (f:=many (packet X b) h) (x:=s) hs
  have he := Net.all _ (Boolean.count_lt hc hh)
  rw [Fintype.card_fin] at he
  refine he.right ?_
  rintro _ ⟨j,rfl⟩
  exact Set.mem_iUnion.mpr ⟨j,rfl⟩

theorem slot (j : Fin h) :
    bits (fun i => packet X b ((s i).2 j)) ⊆ A := by
  have hv := Boolean.second_bits (e:=countCode h) (f:=many (packet X b) h) (x:=s) hs
  exact Boolean.read hv (Proposal.Reads.at_index _ j)

theorem label_bits (j : Fin h) : bits (fun i => small X ((s i).2 j).2) ⊆ A :=
  Boolean.second_bits (e:=timeCode b) (f:=small X) (x:=fun i => (s i).2 j) (slot hs j)

theorem position (j : Fin h) : bits (fun i => timeCode b ((s i).2 j).1) ⊆ A :=
  Boolean.first_bits (e:=timeCode b) (f:=small X) (x:=fun i => (s i).2 j) (slot hs j)

theorem present [DecidableEq X] (hc : Constants A) (ha : active s ⊆ A) (z : X) :
    Has A (fun i => decide (Present z (s i))) (presentCost (Fintype.card X) h) := by
  let f := fun i (j : Fin h) =>
    !(decide (j.val < (s i).1.val) && decide (((s i).2 j).2 = z))
  have he (j : Fin h) : Has A (fun i => f i j) (width (Fintype.card X)*2+1) := by
    have hh := Boolean.equals hc (label_bits hs j) z
    have hx := Boolean.available (p:=fun i => decide (j.val < (s i).1.val)) (ha ⟨j,rfl⟩)
    exact hh.binary hx (fun x y => !(y && x))
  have ht := Boolean.every hc f he
  rw [Fintype.card_fin] at ht
  refine ht.iff fun i => ?_
  simp only [decide_eq_true_eq]
  simp [f,Present,imp_iff_not_or]

end Qatlib.Papers.LindbladSim16.MainResults.Detector
