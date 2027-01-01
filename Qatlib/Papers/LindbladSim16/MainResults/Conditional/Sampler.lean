/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Conditional.Marks
public import Qatlib.Papers.LindbladSim16.MainResults.Draw.Law

@[expose] public section

/-!
# Disjointness tests recover the full conditional event
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Conditional

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Truncation
  (Small vacant support support_card count_support bit count labels address)
open Qatlib.Papers.LindbladSim16.MainResults.Draw

variable {X Y : Type} {k r h m q D : ℕ}
variable [DecidableEq X] [DecidableEq Y] {z : X} {u : Y}

open scoped Classical

/-- Drift draws plus one indicator mark per proposed jump slot. -/
abbrev Input (Y : Type) (r h : ℕ) := Trial Y r h × (Fin h → Y)

/-- The drift count and positions must fit around the jump sites. -/
def good (j : Small z r h) (u : Y) (x : Input Y r h) :=
  pass u x.1 ∧ Fits j (output u x.1.2)

/-- Joint word decoded from the two physical records. -/
def joint (z : X) (u : Y) (s : Sample X r h) (x : Input Y r h) :=
  combine (output z s) (output u x.1.2) (mark u s x.2)

variable {s : Sample X r h}

theorem joint_iff (hs : keep z s) (x : Input Y r h) (a : Small (z,u) r h) :
    (good (output z s) u x ∧ joint z u s x = a) ↔
      output z s = address a ∧
      (pass u x.1 ∧ output u x.1.2 = extras a) ∧ Matches s x.2 a := by
  rw [good,joint,and_assoc,combine_iff,matches_iff hs]
  tauto

variable [Fintype Y]

/-- The frequency of a joint output factors into an independent
drift-word frequency and the jump-mark product of probabilities. -/
theorem joint_event (hs : keep z s) (a : Small (z,u) r h)
    (v : Trial Y r h → ℝ) (w : X → Y → ℝ) :
    (∑ x : Input Y r h, if good (output z s) u x ∧ joint z u s x = a then
      4 * (v x.1 * marks u w s x.2) else 0) =
    if output z s = address a then
      (∑ t : Trial Y r h, if pass u t ∧ output u t.2 = extras a then 4 * v t else 0) *
        ∏ i ∈ support (output z s), categorical u (w ((output z s).val i)) (a.val i).2
    else 0 := by
  simp only [joint_iff hs]
  by_cases he : output z s = address a
  · rw [ite_eq_left he,←mark_law u w hs a,Fintype.sum_prod_type,Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases ht : pass u t ∧ output u t.2 = extras a
    · by_cases hm : Matches s f a <;> simp [he,ht,hm,mul_assoc]
    · simp [he,ht]
  · simp [he]

end Qatlib.Papers.LindbladSim16.MainResults.Conditional
