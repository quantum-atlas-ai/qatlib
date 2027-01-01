/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.MeanRule.Smoothing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A truncated linear test for small intervals

If a sum differs from the remaining sum by at most one, enlarging
the target interval twice leaves a linear test at both points. This
avoids any smoothness assumption on the law of the sum.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.Smooth

/-- The truncated linear test extends two units beyond the target band. -/
def clip (T x : ℝ) := min (T+2) (max (-(T+2)) x)

/-- The test is nondecreasing on the entire line. -/
theorem clip_mono (T : ℝ) : Monotone (clip T) :=
  fun _ _ h => min_le_min le_rfl (max_le_max le_rfl h)

/-- Exact test value on the enlarged interval. -/
theorem clip_eq {T x : ℝ} (h : |x| ≤ T+2) : clip T x = x := by
  rw [clip,max_eq_right (abs_le.mp h).1,min_eq_right (abs_le.mp h).2]

/-- The absolute test value is bounded by its clipping level. -/
theorem clip_bound {T : ℝ} (hT : 0 ≤ T) (x : ℝ) : |clip T x| ≤ T+2 := by
  rw [abs_le]
  exact ⟨le_min (by linarith) (le_max_left _ _),min_le_left _ _⟩

/-- Moving by a bounded summand maps a target hit into a hit of the
once-enlarged interval for the remaining sum. -/
theorem inside (T x : ℝ) {z : ℝ} (hz : |z| ≤ 1) :
    band T (z+x) ≤ band (T+1) x := by
  by_cases h : |z+x| ≤ T
  · have hh : |x| ≤ T+1 := by
      have e := abs_sub (z+x) z
      rw [add_sub_cancel_left] at e
      exact e.trans (add_le_add h hz)
    rw [band,band,ite_eq_left h,ite_eq_left hh]
  rw [band,ite_eq_right h]
  exact band_nonneg _ _

/-- An exact square when the remaining sum lies near zero, and a
nonnegative contribution elsewhere. -/
theorem crossing (T x : ℝ) {z : ℝ} (hz : |z| ≤ 1) :
    z^2 * band (T+1) x ≤ z * (clip T (z+x)-clip T x) := by
  by_cases h : |x| ≤ T+1
  · have hh : |z+x| ≤ T+2 := (abs_add_le _ _).trans
      ((add_le_add hz h).trans_eq (by ring))
    rw [band,ite_eq_left h,clip_eq hh,clip_eq (by linarith : |x| ≤ T+2)]
    exact le_of_eq (by ring)
  rw [band,ite_eq_right h,mul_zero]
  rcases le_total z 0 with h'|h'
  · exact mul_nonneg_of_nonpos_of_nonpos h' (sub_nonpos.mpr
      (clip_mono T (add_le_of_nonpos_left h')))
  exact mul_nonneg h' (sub_nonneg.mpr (clip_mono T (le_add_of_nonneg_left h')))

end Qatlib.Papers.QAOACSP16.MainResults.Smooth
