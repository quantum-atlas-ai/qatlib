/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Amortized iteration cost of the capped exponential schedule
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer98.MainResults.Critical

open scoped Classical


variable {N P Q k t : ℕ}



variable {x y q : ℝ}

/-- Upper bound for future iterations in units of the critical width.
The argument is the current real window in those same units. -/
def reserve (x : ℝ) : ℝ :=
  if x ≤ 3/5 then 9/2 - 5/2*x
  else if x ≤ 1 then 13/4 - x/2 else 5/4*x + 3/2

theorem positive (x : ℝ) : 0 < reserve x := by
  unfold reserve
  split_ifs <;> linarith

theorem initial (hp : 0 < x) (hu : x ≤ 1) : reserve x < 9/2 := by
  unfold reserve
  split_ifs <;> linarith

private theorem middle {a b : ℝ} (hx : 0 < x) (hq : 4*x*q ≤ 2*x+1)
    (hp : 0 ≤ a) (hb : 4*x*(b-x/2) ≥ (2*x+1)*a) :
    x/2 + q*a ≤ b := by
  apply le_of_mul_le_mul_left _ (show 0 < 4*x by positivity)
  linarith only [mul_le_mul_of_nonneg_right hq hp,hb]

/-- Each round pays for the full mean charge, irrespective of whether
the terminal measurement succeeds. The remaining budget is multiplied
by the probability of failure. The two inequalities on the next width
allow the cap at any scale at least one. -/
theorem step (hx : 0 < x) (hlo : min (6/5*x) 1 ≤ y) (hhi : y ≤ 6/5*x)
    (hq : 0 ≤ q) (hu : q ≤ 1) (hb : 4*x*q ≤ 2*x+1) :
    x/2 + q*reserve y ≤ reserve x := by
  by_cases hy : y ≤ 3/5
  · have he : y = 6/5*x := le_antisymm hhi
      ((min_le_iff.mp hlo).resolve_right (by linarith))
    have hs := mul_le_of_le_one_left (positive y).le hu
    rw [reserve,ite_eq_left hy] at hs
    rw [reserve,ite_eq_left hy,reserve,ite_eq_left (by linarith : x ≤ 3/5)]
    linarith
  by_cases hx' : x ≤ 3/5
  · have he : y = 6/5*x := le_antisymm hhi
      ((min_le_iff.mp hlo).resolve_right (by linarith))
    have ht : 1/2 ≤ x := by linarith
    rw [reserve,ite_eq_right hy,ite_eq_left (by linarith : y ≤ 1),reserve,ite_eq_left hx']
    apply middle hx hb (by linarith)
    rw [he]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hx'),hx',ht]
  by_cases hyl : y < 1
  · have he : y = 6/5*x := le_antisymm hhi
      ((min_le_iff.mp hlo).resolve_right (by linarith))
    have ht : x ≤ 5/6 := by linarith
    rw [reserve,ite_eq_right hy,ite_eq_left hyl.le,reserve,ite_eq_right hx',ite_eq_left (by linarith : x ≤ 1)]
    apply middle hx hb (by linarith)
    rw [he]
    have hl : 3/5 ≤ x := (lt_of_not_ge hx').le
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr ht),hl,ht]
  have hy' : reserve y ≤ 3/2*x + 3/2 := by
    unfold reserve
    split_ifs <;> linarith
  apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_left hy' hq) _)
  apply middle hx hb (by linarith)
  unfold reserve
  rw [ite_eq_right hx']
  split_ifs with hh
  · have hl : 5/6 ≤ x := by linarith
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh),hl,hh]
  · linarith

end Qatlib.Papers.QSearchBoyer98.MainResults.Critical
