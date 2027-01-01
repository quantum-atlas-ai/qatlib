/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Draw.Grouping
public import Qatlib.Papers.LindbladSim16.MainResults.Refinement.Model

@[expose] public section

/-!
# Total acceptance from grouped frequencies
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Draw

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Truncation (Small vacant support support_card count_support)

variable {X Y : Type} {k r h m q D : ℕ}
variable [DecidableEq X] {z : X} {p : Fin k → Fin r × X}

open Qatlib.Papers.LindbladSim16.MainResults.Refinement (Groups)
open scoped Classical

/-- Measurement law after one exact amplification of a quarter event. -/
def accepted (w : X → ℝ) (ok : X → Prop) (x : X) :=
  if ok x then 4 * w x else 0

omit [DecidableEq X] in
theorem accepted_total [Fintype X] [Fintype Y] [DecidableEq Y] {w : X → ℝ} {ok : X → Prop}
    {d : X → Y} {v : Y → ℝ} (he : Groups (accepted w ok) v d) (hv : ∑ y, v y = 1) :
    (∑ x, if ok x then w x else 0) = 1/4 := by
  unfold Groups at he
  have hs : (∑ x, accepted w ok x) = 1 := by
    rw [←hv]
    simp only [←he]
    rw [Finset.sum_comm]
    simp
  have hh : 4 * (∑ x, if ok x then w x else 0) = 1 := by
    rw [←hs,Finset.mul_sum]
    simp [accepted,mul_ite]
  linarith only [hh]

omit [DecidableEq X] in
theorem accepted_groups [Fintype X] [Fintype Y] [DecidableEq Y] {w : X → ℝ}
    {ok : X → Prop} {d : X → Y} {v : Y → ℝ}
    (he : ∀ y, (∑ x, if ok x ∧ d x = y then 4*w x else 0) = v y) :
    Groups (accepted w ok) v d := by
  intro y
  rw [←he y]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : ok x <;> simp [accepted,hx]

omit [DecidableEq X] in
theorem positive_label [Fintype X] [DecidableEq Y] {w : X → ℝ} {d : X → Y} {v : Y → ℝ}
    (h : Groups w v d) (hw : ∀ x, 0 ≤ w x) (x : X) (hx : w x ≠ 0) :
    0 < v (d x) := by
  rw [←h (d x)]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (fun i _ => by split; exact hw i; exact le_rfl) (Finset.mem_univ x))
  rw [ite_eq_left rfl]
  exact (hw x).lt_of_ne (Ne.symm hx)

end Qatlib.Papers.LindbladSim16.MainResults.Draw
