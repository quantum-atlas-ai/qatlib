/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Events.Result
public import Qatlib.Papers.LindbladSim16.MainResults.Draw.Registers

@[expose] public section

/-!
# Interpreting active samples as time-stamped record arrays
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

/-- A payload in the first k slots is active. -/
def stamp (s : Sample X r h) (y : Fin h → Y) (i : Fin h) : Event r Y :=
  (decide (i.val < s.1.val),(s.2 i).1,y i)

/-- Preserve the sampled time and payload while disabling selected slots. -/
def mask (b : Bool) (x : Fin h → Event r Y) (i : Fin h) : Event r Y :=
  (b && (x i).1,(x i).2)

/-- Each active sampled letter must be nonblank. -/
def Present (z : X) (s : Sample X r h) :=
  ∀ i : Fin h, i.val < s.1.val → (s.2 i).2 ≠ z

theorem stamp_unique (s : Sample X r h) (y : Fin h → Y) :
    Events.Unique (stamp s y) ↔ Function.Injective (fun j => (used s j).1) := by
  simp only [Events.Unique,stamp,decide_eq_true_eq]
  constructor
  · intro hf i j he
    let hk := Nat.le_of_lt_succ s.1.isLt
    exact Fin.ext (congrArg (fun u : Fin h => u.val)
      (hf (i.castLE hk) (j.castLE hk) i.isLt j.isLt he))
  · intro h i j hi hj he
    have hh : (⟨i.val,hi⟩ : Fin s.1) = ⟨j.val,hj⟩ := h he
    exact Fin.ext (congrArg (fun v : Fin s.1 => v.val) hh)

theorem stamp_live (s : Sample X r h) (y : Fin h → Y) :
    live (stamp s y) = s.1.val := by
  rw [Events.live_eq]
  simp only [stamp,decide_eq_true_eq]
  let hk := Nat.le_of_lt_succ s.1.isLt
  have he : (∑ _ : Fin s.1, (1:ℕ)) = s.1.val := by simp
  refine Eq.trans ?_ he
  symm
  refine Fintype.sum_of_injective (Fin.castLE hk) (fun i j he =>
    Fin.ext (congrArg (fun i : Fin h => i.val) he)) _ _ ?_ ?_
  · intro i hi
    exact ite_eq_right (fun h => hi ⟨⟨i.val,h⟩,rfl⟩)
  · intro i
    exact (ite_eq_left i.isLt).symm

theorem present_iff (z : X) (s : Sample X r h) :
    Present z s ↔ ∀ j, (used s j).2 ≠ z := by
  constructor
  · intro hp j
    exact hp (j.castLE (Nat.le_of_lt_succ s.1.isLt)) j.isLt
  · intro hp i hi
    exact hp ⟨i.val,hi⟩

theorem keep_iff (z : X) (s : Sample X r h) (y : Fin h → Y) :
    keep z s ↔ Events.Unique (stamp s y) ∧ Present z s := by
  rw [stamp_unique,present_iff]
  rfl

end Qatlib.Papers.LindbladSim16.MainResults.Timeline
