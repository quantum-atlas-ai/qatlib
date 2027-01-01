/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Timeline.Good
public import Qatlib.Papers.LindbladSim16.MainResults.Timeline.Locate

@[expose] public section

/-!
# All and only the occupied sites of the joint path occur in the event list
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

open Qatlib.Papers.LindbladSim16.MainResults.Conditional (Fits Input good)
variable [DecidableEq X] [DecidableEq Y] {z : X} {u : Y}
  {s : Sample X r h} {t : Sample Y r h}

/-- Original jump letter paired with its independently drawn mark. -/
def forcedLabels (s : Sample X r h) (f : Fin h → Y) (i : Fin h) :=
  ((s.2 i).2,f i)

/-- Extra terms retain the bypass purifier. -/
def extraLabels (z : X) (t : Sample Y r h) (i : Fin h) :=
  (z,(t.2 i).2)

/-- The validated chronological events before sorting. -/
def both (z : X) (s : Sample X r h) (x : Input Y r h) :=
  merge z s x.1.2 (forcedLabels s x.2) (extraLabels z x.1.2)

theorem fields_iff (s : Sample X r h) (x : Input Y r h) :
    good (output z s) u x ↔
      x.1.1 = true ∧ Present u x.1.2 ∧ Events.Unique (both z s x) ∧
      live (both z s x) ≤ h :=
  good_iff s x _ _

omit [DecidableEq Y] in
theorem site {j : X} {d v : Y} (hd : j ≠ z → d = u) (a : X × Y) :
    ((j ≠ z ∧ (j,v) = a) ∨ (d ≠ u ∧ (z,d) = a)) ↔
      (j,if j=z then d else v) = a ∧ (j,if j=z then d else v) ≠ (z,u) := by
  by_cases hj : j=z
  · simp [hj,and_comm]
  · simp [hj,hd hj]

theorem covers (hs : keep z s) {x : Input Y r h} (hx : good (output z s) u x) :
    Covers (both z s x) (Conditional.joint z u s x) := by
  obtain ⟨⟨_,ht⟩,hf⟩ := hx
  intro i a
  let v := fun i => ((output z s).val i,Conditional.mark u s x.2 i)
  let w := fun i => (z,(output u x.1.2).val i)
  have hj : ∀ l : Fin h, l.val < s.1.val → v (s.2 l).1 = forcedLabels s x.2 l :=
    fun l hl => Prod.ext (at_slot hs l hl) (mark_slot hs x.2 l hl u)
  have hd : ∀ l : Fin h, l.val < x.1.2.1.val → w (x.1.2.2 l).1 = extraLabels z x.1.2 l :=
    fun l hl => Prod.ext rfl (at_slot ht l hl)
  rw [both,merge,decide_eq_true hs,mask_on,in_append,locate hs _ v hj,locate ht _ w hd,
    Conditional.joint,Conditional.combine,dite_eq_left hf]
  exact site (hf.2 i) a

end Qatlib.Papers.LindbladSim16.MainResults.Timeline
