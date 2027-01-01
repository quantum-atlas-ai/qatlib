/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Timeline.Stamp

@[expose] public section

/-!
# Two event lists are disjoint exactly when the merged list has no collisions
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Timeline

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Events (Event Apart Covers live)
open Qatlib.Papers.LindbladSim16.MainResults.Draw
  (Sample Trial used keep output Valid payload pass)
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (Small support support_card)
open scoped Classical

variable {I X Y Z : Type} {n l r h k b d a m q : ℕ}

/-- Every active event in the first list has a different time from
every active event in the second. -/
def DisjointAt (x : Fin n → Event r X) (y : Fin l → Event r X) :=
  ∀ i j, Apart (x i) (y j)

theorem unique_append (x : Fin n → Event r X) (y : Fin l → Event r X) :
    Events.Unique (Fin.append x y) ↔
      Events.Unique x ∧ Events.Unique y ∧ DisjointAt x y := by
  rw [Events.unique_iff,Events.unique_iff,Events.unique_iff,List.ofFn_fin_append,
    List.pairwise_append]
  simp only [List.mem_ofFn]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h i j
    exact h _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  · rintro hd _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact hd i j

theorem live_append (x : Fin n → Event r X) (y : Fin l → Event r X) :
    live (Fin.append x y) = live x + live y := by
  simp [live,List.ofFn_fin_append]

theorem mask_on (x : Fin h → Event r X) : mask true x = x := by
  funext i
  simp [mask]

theorem unique_mask (x : Fin h → Event r X) : Events.Unique (mask false x) := by
  simp [Events.Unique,mask]

theorem live_mask (x : Fin h → Event r X) : live (mask false x) = 0 := by
  simp [Events.live_eq,mask]

theorem apart_mask (x : Fin h → Event r X) (y : Fin n → Event r X) :
    DisjointAt (mask false x) y := by
  simp [DisjointAt,mask,Apart]

end Qatlib.Papers.LindbladSim16.MainResults.Timeline
