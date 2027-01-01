/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Detector.Stamps
public import Qatlib.Papers.LindbladSim16.MainResults.Meters.Instance

@[expose] public section

/-!
# Raw record signals for the physical Lindblad draws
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

/-- Input record at the dyadic grid size. -/
abbrev Raw (m q b h : ℕ) := Record m q (2^b) h

/-- All bits and constants physically available before the computation. -/
def start (m q b h : ℕ) := source (recordCode m q b h)

/-- Access to each original record. -/
theorem jump_bits :
    bits (fun i : Raw m q b h => jumpCode m b h i.1) ⊆ start m q b h :=
  Boolean.direct (Proposal.Reads.first _ _)

theorem marked_bits :
    bits (fun i : Raw m q b h => markedCode m q b h i.2) ⊆ start m q b h :=
  Boolean.direct (Proposal.Reads.second _ _)

theorem outer_data :
    bits (fun i : Raw m q b h => sampleCode _ b h i.1.2) ⊆ start m q b h :=
  Boolean.second_bits (e:=digit) (f:=sampleCode _ b h)
    (x:=fun i : Raw m q b h => i.1) jump_bits

theorem drift_bits :
    bits (fun i : Raw m q b h => trialCode _ b h i.2.1) ⊆ start m q b h :=
  Boolean.first_bits (e:=trialCode _ b h) (f:=many (small (Label m q)) h)
    (x:=fun i : Raw m q b h => i.2) marked_bits

theorem inner_data :
    bits (fun i : Raw m q b h => sampleCode _ b h i.2.1.2) ⊆ start m q b h :=
  Boolean.second_bits (e:=digit) (f:=sampleCode _ b h)
    (x:=fun i : Raw m q b h => i.2.1) drift_bits

theorem outer_coin : (fun i : Raw m q b h => i.1.1) ∈ start m q b h :=
  Boolean.first_bits (e:=digit) (f:=sampleCode _ b h)
    (x:=fun i : Raw m q b h => i.1) jump_bits ⟨0,rfl⟩

theorem inner_coin : (fun i : Raw m q b h => i.2.1.1) ∈ start m q b h :=
  Boolean.first_bits (e:=digit) (f:=sampleCode _ b h)
    (x:=fun i : Raw m q b h => i.2.1) drift_bits ⟨0,rfl⟩

theorem mark_bits (j : Fin h) :
    bits (fun i : Raw m q b h => small _ (i.2.2 j)) ⊆ start m q b h := by
  have he := Boolean.second_bits (e:=trialCode _ b h) (f:=many (small (Label m q)) h)
    (x:=fun i : Raw m q b h => i.2) marked_bits
  exact Boolean.read he (Proposal.Reads.at_index _ j)

end Qatlib.Papers.LindbladSim16.MainResults.Detector
