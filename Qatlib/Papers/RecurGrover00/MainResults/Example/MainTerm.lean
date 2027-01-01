/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Example.Observed
public import Qatlib.Papers.RecurGrover00.MainResults.Example.Clock
public import Qatlib.Papers.RecurGrover00.MainResults.Written.Formula

@[expose] public section

/-!
# The actual input substituted in both published leading expressions
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Example

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt cos sin)
variable {w : ℝ}
open Written

/-- Equation (4.16) evaluated on the two-coordinate example. -/
def first (w : ℝ) : ℝ :=
  rhs16 (mass (residual (good (reference w)) (good input))) (pi/2) w
    (k (reference w) input) (l (reference w) input)

/-- Equation (4.17) on exactly the same data. -/
def second (w : ℝ) : ℝ :=
  rhs17 (mass (residual (good (reference w)) (good input))) (pi/2) w
    (k (reference w) input) (l (reference w) input)

private theorem ratio (hu : w < 1) :
    phase (-(pi/2/2)) * l (reference w) input = ((h / sqrt (1-w) : ℝ):ℂ) := by
  have hs := Real.sqrt_pos.mpr (sub_pos.mpr hu)
  apply mul_left_cancel₀ (show (sqrt (1-w):ℂ) ≠ 0 by exact_mod_cast hs.ne')
  rw [← Complex.ofReal_mul (sqrt (1-w)) (h / sqrt (1-w)),mul_div_cancel₀ _ hs.ne']
  rw [← leading hu]
  unfold lead scale
  ring

/-- The leading part of (4.16) exceeds one half by a linear term only. -/
theorem first_value (hw : 0 < w) (hu : w < 1) : first w = 1/(2*(1-w)) := by
  have hs := Real.sqrt_pos.mpr (sub_pos.mpr hu)
  have hh : 0 ≤ h := by unfold h; positivity
  have ht : h ≤ h/sqrt (1-w) := by
    apply (le_div_iff₀ hs).mpr
    apply mul_le_of_le_one_right hh
    simpa using Real.sqrt_le_sqrt (show 1-w ≤ 1 by linarith)
  rw [first,expression16,no_residual hw,zero_add,marked_mean hw,ratio hu,
    collinear ht (by linarith),div_pow,half_sq,Real.sq_sqrt (sub_nonneg.mpr hu.le)]
  have ht' := (sub_pos.mpr hu).ne'
  field_simp

/-- In (4.17) the two real scaled coordinates are both h. -/
theorem second_value (hw : 0 < w) (hu : w < 1) : second w = 1/2 := by
  have hh : 0 ≤ h := by unfold h; positivity
  rw [second,rhs17,no_residual hw,zero_add,marked_mean hw,leading hu,
    collinear le_rfl (by linarith : -h ≤ h),half_sq]

end Qatlib.Papers.RecurGrover00.MainResults.Example
