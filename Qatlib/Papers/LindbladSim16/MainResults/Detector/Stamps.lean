/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Detector.Active

@[expose] public section

/-!
# Aligning time fields, masks, and payloads in a common signal set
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

theorem digit_bits {p : I → Bool} (hp : p ∈ A) :
    bits (fun i => digit (p i)) ⊆ A := by
  rintro _ ⟨j,rfl⟩
  exact hp

theorem raw_fields {x : I → Fin h → Events.Event (2^b) Y} (e : Y ↪ Reg a)
    (ha : ∀ j, (fun i => (x i j).1) ∈ A)
    (ht : ∀ j, bits (fun i => timeCode b (x i j).2.1) ⊆ A)
    (hy : ∀ j, bits (fun i => e (x i j).2.2) ⊆ A) :
    fields (Events.code e b) x ⊆ A := by
  refine Set.iUnion_subset fun j => ?_
  exact Boolean.pair_bits (x:=fun i => x i j) (digit_bits (ha j))
    (Boolean.pair_bits (x:=fun i => (x i j).2) (ht j) (hy j))

variable [Fintype X] {s : I → Sample X (2^b) h}

theorem stamp_fields (e : Y ↪ Reg a) (y : I → Fin h → Y)
    (hs : bits (fun i => sampleCode X b h (s i)) ⊆ A)
    (ha : active s ⊆ A) (hy : ∀ j, bits (fun i => e (y i j)) ⊆ A) :
    fields (Events.code e b) (fun i => stamp (s i) (y i)) ⊆ A :=
  raw_fields e (fun j => ha ⟨j,rfl⟩) (position hs) hy

/-- Masked slots exclude all jump positions when the jump draw is invalid. -/
def enabled (s : I → Sample X (2^b) h) (p : I → Bool) : Signals I :=
  Set.range (fun j : Fin h => fun i => p i && decide (j.val < (s i).1.val))

omit [Fintype X] in
theorem enable {p : I → Bool} (hp : p ∈ A) (ha : active s ⊆ A) :
    Net A (enabled s p) h := by
  have he (j : Fin h) := Wires.Net.cell (A:=A) hp
    (q:=fun i => decide (j.val < (s i).1.val)) (ha ⟨j,rfl⟩) Bool.and
  have hh := Net.all _ he
  rw [Fintype.card_fin,mul_one] at hh
  refine hh.right ?_
  rintro _ ⟨j,rfl⟩
  exact Set.mem_iUnion.mpr ⟨j,rfl⟩

theorem masked_fields (e : Y ↪ Reg a) (y : I → Fin h → Y) {p : I → Bool}
    (hs : bits (fun i => sampleCode X b h (s i)) ⊆ A)
    (ha : enabled s p ⊆ A) (hy : ∀ j, bits (fun i => e (y i j)) ⊆ A) :
    fields (Events.code e b) (fun i => mask (p i) (stamp (s i) (y i))) ⊆ A :=
  raw_fields e (fun j => ha ⟨j,rfl⟩) (position hs) hy

end Qatlib.Papers.LindbladSim16.MainResults.Detector
