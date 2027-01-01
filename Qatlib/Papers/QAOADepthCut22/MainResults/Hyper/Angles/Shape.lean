/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Response
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A real polynomial chart for the first angular lobe

For q=3 to 6, the imaginary part of a complex q-th power is a real
factor times a quadratic polynomial in the squared slope. Large slopes
will be bounded without this chart.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles

open Message Message.OneLayer

/-- Parameters of the odd part of a binomial of degree k+1. -/
structure Shape where
  /-- Interaction size minus one. -/
  k : ℕ
  /-- Coefficient subtracted at first order in the squared slope. -/
  b : ℝ
  /-- Nonnegative quadratic coefficient. -/
  d : ℝ
  /-- End of the small-slope chart. -/
  Z : ℝ

namespace Shape

variable (F : Shape)

/-- Interaction size as a real number. -/
def q : ℝ := F.k + (1:ℝ)

/-- Polynomial after removing one imaginary factor and k real factors. -/
def A (z : ℝ) := F.q - F.b * z + F.d * z^2

/-- Sufficient shape conditions for the first-lobe estimate. -/
structure Valid (F : Shape) : Prop where
  /-- Only arity at least three is treated in this chart. -/
  kmin : 2 ≤ F.k
  /-- Positive endpoint of the chart. -/
  zpos : 0 < F.Z
  /-- The linear coefficient is nonnegative. -/
  bpos : 0 ≤ F.b
  /-- The quadratic coefficient is nonnegative. -/
  dpos : 0 ≤ F.d
  /-- Concavity needed after taking the square root of the slope variable. -/
  slope : 6 * F.d * F.Z ≤ F.b
  /-- Polynomial is still nonnegative at the right endpoint. -/
  last : 0 ≤ F.A F.Z
  /-- Identity on all complex inputs with the indicated squared slope. -/
  formula : ∀ (w : ℂ) (z : ℝ), w.im^2 = z*w.re^2 →
    (w^(F.k+1)).im = w.im * w.re^F.k * F.A z

/-- Size is always positive. -/
theorem q_pos : 0 < F.q := by unfold q; positivity

/-- Actual scaled coefficient, with both real angles unrestricted. -/
def value (β γ : ℝ) := (infiniteValue F.k (angle β) (angle γ)).re

/-- Polynomial value controlling the square of the response when the
slope belongs to the first chart. -/
def model (t x y z : ℝ) := t * Real.exp (-t) * x * y^F.k * (F.A z)^2

/-- Squaring removes only the sign of the measured coefficient. -/
theorem value_sq (β γ : ℝ) :
    2 * F.q * (F.value β γ)^2 = 4 * γ^2 * ((phasor β γ ^ (F.k+1)).im)^2 := by
  rw [value,response,div_pow,Real.sq_sqrt (by positivity)]
  unfold q
  field_simp
  ring

/-- The two real branch coordinates of the response. -/
theorem coordinates (β γ : ℝ) :
    (phasor β γ).re = Real.cos (2*β) ∧
    (phasor β γ).im = Real.sin (2*β) * decay γ := by
  simp [phasor,-Complex.ofReal_cos,-Complex.ofReal_sin]

/-- The square of the imaginary factor includes the full damping exponent. -/
theorem imag_sq (β γ : ℝ) :
    (phasor β γ).im^2 = Real.exp (-(4*γ^2)) * Real.sin (2*β)^2 := by
  rw [(coordinates _ _).2,mul_pow,decay,sq (Real.exp _),← Real.exp_add]
  rw [show -2*γ^2 + -2*γ^2 = -(4*γ^2) by ring,mul_comm]

/-- Direct connection between the physical response and its first-lobe model. -/
theorem model_eq (h : F.Valid) (β γ z : ℝ)
    (hz : Real.exp (-(4*γ^2)) * Real.sin (2*β)^2 = z * Real.cos (2*β)^2) :
    2 * F.q * (F.value β γ)^2 =
      F.model (4*γ^2) (Real.sin (2*β)^2) (Real.cos (2*β)^2) z := by
  have he : (phasor β γ).im^2 = z * (phasor β γ).re^2 := by
    rw [imag_sq,(coordinates _ _).1,hz]
  rw [F.value_sq,h.formula _ z he,mul_pow,mul_pow,imag_sq,(coordinates _ _).1,
    pow_right_comm _ F.k 2]
  unfold model
  ring

end Shape

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles
