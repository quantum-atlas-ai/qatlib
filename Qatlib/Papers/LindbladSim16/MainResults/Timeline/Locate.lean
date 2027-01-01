/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Timeline.Meet

@[expose] public section

/-!
# Reading original letters from active unordered samples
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

theorem at_slot (hs : keep z s) (j : Fin h) (hj : j.val < s.1.val) :
    (output z s).val (s.2 j).1 = (s.2 j).2 := by
  have hv : Valid z (used s) := hs
  rw [output,hv.decode_val]
  exact hv.read ⟨j.val,hj⟩

omit [DecidableEq X] [DecidableEq Y] in
theorem mark_slot (hs : keep z s) (f : Fin h → Y) (j : Fin h)
    (hj : j.val < s.1.val) (u : Y) :
    Conditional.mark u s f (s.2 j).1 = f j :=
  Conditional.mark_at hs u f ⟨j.val,hj⟩

/-- A live slot at a given time is uniquely determined by the recorded
word. The payload can include a later independent conditional mark. -/
theorem locate (hs : keep z s) (y : Fin h → Z) (v : Fin r → Z)
    (he : ∀ j : Fin h, j.val < s.1.val → v (s.2 j).1 = y j)
    (i : Fin r) (a : Z) :
    (∃ j, stamp s y j = (true,i,a)) ↔ (output z s).val i ≠ z ∧ v i = a := by
  rw [occurs hs]
  simp only [stamp,Prod.mk.injEq,decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,rfl,rfl⟩
    exact ⟨⟨j,hj,rfl⟩,he j hj⟩
  · rintro ⟨⟨j,hj,rfl⟩,ha⟩
    exact ⟨j,hj,rfl,(he j hj).symm.trans ha⟩

/-- Any port in the concatenated list belongs to a specific half. -/
theorem in_append (x : Fin n → Z) (y : Fin l → Z) (z : Z) :
    (∃ j, Fin.append x y j = z) ↔ (∃ j, x j = z) ∨ ∃ j, y j = z := by
  rw [←List.mem_ofFn,List.ofFn_fin_append,List.mem_append,List.mem_ofFn,List.mem_ofFn]

end Qatlib.Papers.LindbladSim16.MainResults.Timeline
