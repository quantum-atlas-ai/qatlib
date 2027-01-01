/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Example.MainTerm

@[expose] public section

/-!
# A square-root lower bound on each remainder in (4.16) and (4.17)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Example

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt cos sin)
variable {w : ℝ}

/-- The actual peak exceeds the leading expression of (4.17) by at least
one quarter of the square root of the marked weight. -/
theorem lower (hw : 0 < w) (hu : w ≤ 1/2) : 1/2 + sqrt w/4 ≤ maximum w := by
  have hl : w < 1 := by linarith
  have hh : 1/2 ≤ h := by
    have : 0 ≤ h := by unfold h; positivity
    nlinarith [half_sq]
  have ht : 1/2 ≤ sqrt (1-w) := by
    apply Real.le_sqrt (by norm_num) (sub_nonneg.mpr hl.le) |>.mpr
    linarith
  have hb := mul_le_mul hh ht (by norm_num) (by linarith : 0 ≤ h)
  have he := mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg w)
  rw [maximum_eq hw hl,squared hw hl,add_le_add_iff_left]
  apply (le_div_iff₀ (by linarith : 0 < 1-w/2)).mpr
  linarith only [he,mul_nonneg hw.le (Real.sqrt_nonneg w)]

/-- The defect is present in both formulas, independently of the
replacement of the unmarked normalization by its limiting value. -/
theorem errors (hw : 0 < w) (hu : w ≤ 1/64) :
    sqrt w/8 ≤ maximum w - first w ∧ sqrt w/4 ≤ maximum w - second w := by
  have hl : w < 1 := by linarith
  have hp := lower hw (by linarith)
  have hm : sqrt w ≤ 1/8 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by norm_num,by linarith⟩
  have hk := mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg w)
  rw [Real.mul_self_sqrt hw.le] at hk
  have hfirst : first w ≤ 1/2 + w := by
    rw [first_value hw hl,div_le_iff₀ (by linarith : 0 < 2*(1-w))]
    nlinarith
  rw [second_value hw hl]
  constructor <;> linarith

end Qatlib.Papers.RecurGrover00.MainResults.Example
