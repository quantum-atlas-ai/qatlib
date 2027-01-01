/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Values
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A global tangent inequality in the squared-slope chart

The odd polynomial is compared at z and x by putting w=√(x/z).
Its quadratic remainder in w has a fixed sign on the whole chart.
The logarithm inequality then yields the required power-weight bound.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles

namespace Shape

variable {F : Shape} {z : ℝ} (r : F.Root z) (h : F.Valid)
include r h

/-- The quadratic remainder in the square root of the slope is
nonpositive on the chart. -/
theorem tangent {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ F.Z) :
    F.A x - F.A z ≤ F.sensitivity z * (1 - Real.sqrt (x/z)) := by
  let w := Real.sqrt (x/z)
  have he : z*w^2 = x := by
    unfold w
    rw [Real.sq_sqrt (div_nonneg hx r.pos.le),mul_div_cancel₀ _ r.pos.ne']
  have h₁ : 2*z*w ≤ x+z := by
    nlinarith only [mul_nonneg r.pos.le (sq_nonneg (w-1)),he]
  have h₂ : F.d*(x+2*z*w+3*z) ≤ F.b := by
    have h' : x+2*z*w+3*z ≤ 6*F.Z := by linarith only [h₁,hb,r.small]
    exact (mul_le_mul_of_nonneg_left h' h.dpos).trans_eq
      (by ring : F.d * (6*F.Z) = 6*F.d*F.Z) |>.trans h.slope
  have hf : 0 ≤ z * (w-1)^2 * (F.b - F.d*(x+2*z*w+3*z)) :=
    mul_nonneg (mul_nonneg r.pos.le (sq_nonneg _)) (sub_nonneg.mpr h₂)
  change F.A x - F.A z ≤ F.sensitivity z * (1-w)
  rw [← he] at hf ⊢
  unfold A sensitivity
  linarith only [hf]

/-- Global logarithmic comparison for all positive slope values on
the chart, including potential competing stationary points. -/
theorem log_tangent {x : ℝ} (hx : 0 < x) (hb : x ≤ F.Z) (ha : 0 < F.A x) :
    2 * (Real.log (F.A x) - Real.log (F.A z)) ≤
      -F.elasticity z * (Real.log x - Real.log z) := by
  have hs := Real.log_le_sub_one_of_pos (div_pos ha r.poly)
  rw [Real.log_div ha.ne' r.poly.ne'] at hs
  have hr := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (div_pos hx r.pos))
  rw [Real.log_sqrt (div_pos hx r.pos).le,Real.log_div hx.ne' r.pos.ne'] at hr
  have hh : F.A x/F.A z - 1 ≤ F.elasticity z * (1-Real.sqrt (x/z)) := by
    unfold elasticity
    have := r.poly
    rw [div_mul_eq_mul_div,div_sub_one this.ne']
    exact div_le_div_of_nonneg_right (tangent r h hx.le hb) this.le
  linarith only [hh,hs,mul_le_mul_of_nonneg_left hr (r.elasticity_nonneg h)]

end Shape

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles
