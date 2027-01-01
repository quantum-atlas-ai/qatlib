/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Shape
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Stationary slope and candidate chart coordinates

Use x=sin²(2β), y=1−x, t=4γ² and z=x exp(−t)/y. The stationarity
conditions determine t and x from z. One scalar equation remains.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles

namespace Shape

variable (F : Shape)

/-- Twice the product of the slope variable and the negative polynomial derivative. -/
def sensitivity (z : ℝ) := 2*z*(F.b-2*F.d*z)

/-- Negative logarithmic derivative of the squared polynomial. -/
def elasticity (z : ℝ) := F.sensitivity z / F.A z

/-- Reciprocal of the candidate damping parameter. -/
def u (z : ℝ) := 1 - F.elasticity z

/-- Candidate damping parameter. -/
def T (z : ℝ) := 1 / F.u z

/-- Candidate squared mixer sine. -/
def X (z : ℝ) := F.u z / F.q

/-- Candidate squared mixer cosine. -/
def Y (z : ℝ) := 1 - F.X z

/-- Residual of the remaining scalar stationarity equation. -/
def equation (z : ℝ) := z * (F.q - F.u z) * Real.exp (F.T z) - F.u z

/-- At a stationary slope the square of the coefficient is this
quantity divided by twice the interaction size. -/
def peak (z : ℝ) := F.T z * z * F.Y z ^ (F.k+1) * F.A z ^ 2

/-- A root inside the chart at which all logarithms used for the
comparison have positive arguments. -/
structure Root (F : Shape) (z : ℝ) : Prop where
  /-- The slope is positive. -/
  pos : 0 < z
  /-- The slope lies in the chart. -/
  small : z ≤ F.Z
  /-- The odd polynomial factor is positive. -/
  poly : 0 < F.A z
  /-- The reciprocal damping parameter is positive. -/
  denom : 0 < F.u z
  /-- The remaining scalar equation holds at this slope. -/
  eq : F.equation z = 0

variable {F} (h : F.Valid)
include h

/-- A positive margin between the interaction size and one. -/
theorem more : 1 < F.q := by
  have hp : (0:ℝ) < F.k := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) h.kmin)
  unfold q
  linarith

/-- The odd polynomial decreases on the entire chart. -/
theorem decreasing {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ F.Z) : F.A y ≤ F.A x := by
  have hn : 0 ≤ F.b - F.d*(x+y) := by
    have he := mul_le_mul_of_nonneg_left (show x+y ≤ 6*F.Z by linarith [h.zpos]) h.dpos
    linarith only [he,h.slope]
  unfold A
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) hn]

/-- The upper endpoint certifies nonnegativity throughout the chart. -/
theorem A_nonneg {z : ℝ} (hz : z ≤ F.Z) : 0 ≤ F.A z :=
  h.last.trans (decreasing h hz le_rfl)

/-- The sensitivity is nonnegative throughout the chart. -/
theorem sensitivity_nonneg {z : ℝ} (hz : 0 ≤ z) (hl : z ≤ F.Z) :
    0 ≤ F.sensitivity z := by
  have he := mul_le_mul_of_nonneg_left (show 2*z ≤ 6*F.Z by linarith [h.zpos]) h.dpos
  exact mul_nonneg (by positivity) (by linarith only [he,h.slope] : 0 ≤ F.b-2*F.d*z)

/-- The numerator of the elasticity is increasing on the chart. -/
theorem increasing {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ F.Z) :
    F.sensitivity x ≤ F.sensitivity y := by
  have hn : 0 ≤ F.b - 2*F.d*(x+y) := by
    have he := mul_le_mul_of_nonneg_left (show 2*(x+y) ≤ 6*F.Z by linarith [h.zpos]) h.dpos
    linarith only [he,h.slope]
  unfold sensitivity
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) hn]

/-- The candidate reciprocal damping is nonincreasing wherever the
polynomial is positive. -/
theorem u_antitone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ F.Z)
    (ha : 0 < F.A y) : F.u y ≤ F.u x := by
  unfold u elasticity
  apply sub_le_sub_left
  exact div_le_div₀ (sensitivity_nonneg h (hx.trans hxy) hy) (increasing h hxy hy)
    ha (decreasing h hxy hy)

end Shape

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles
