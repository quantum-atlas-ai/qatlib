/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Equal.Terms
public import Qatlib.Papers.RecurGrover00.MainResults.Profile.Physical

@[expose] public section

/-!
# Scaled coordinates and the exact transfer term
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Equal

open Word Modes
open Real (pi sqrt sin cos)
variable {β w : ℝ}

/-- Scale a sector mean by its reference norm. -/
def scale (w : ℝ) (x : ℂ) : ℂ := sqrt w * x

/-- The sum of the two scaled marked coefficients. -/
def transfer (β w : ℝ) (x y : ℂ) : ℂ :=
  scale w (z₁ β β w x y + z₂ β β w x y)

/-- The unmarked mean with its leading rotation and exact sector weight. -/
def lead (β w : ℝ) (y : ℂ) : ℂ := phase (-(β/2)) * scale (1-w) y

/-- Express the exact transfer in terms of the two bounded initial coordinates. -/
theorem transfer_eq (hw : 0 < w) (hu : w < 1) (hs : 0 < sin (β/2)) (x y : ℂ) :
    (radius β w:ℂ) * transfer β w x y =
      cos (β/2) * (sqrt w:ℂ) * scale w x + sqrt (1-w) * lead β w y := by
  unfold transfer lead scale
  have hk : (sqrt w : ℂ)^2 = w := by exact_mod_cast Real.sq_sqrt hw.le
  have hl : (sqrt (1-w) : ℂ)^2 = 1 - w := by
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr hu.le)
  rw [← mul_assoc, sum hw hu hs x y]
  linear_combination -(cos (β/2)*x)*hk - (phase (-(β/2))*y)*hl

/-- Recover each coefficient without dividing by the square root of w. -/
theorem recover_both (hw : 0 < w) (hu : w < 1) (hs : 0 < sin (β/2)) (x y : ℂ) :
    2 * scale w (z₁ β β w x y) = transfer β w x y + scale w x ∧
    2 * scale w (z₂ β β w x y) = transfer β w x y - scale w x := by
  have h := difference hw hu hs x y
  unfold transfer scale
  constructor
  · linear_combination (sqrt w : ℂ)*h
  · linear_combination -(sqrt w : ℂ)*h

/-- Modulus of a scaled projected mean. -/
theorem scale_norm (w : ℝ) (x : ℂ) : ‖scale w x‖ = sqrt w * ‖x‖ := by
  rw [scale,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- The leading phase does not change the norm of the unmarked component. -/
theorem lead_norm (β w : ℝ) (y : ℂ) : ‖lead β w y‖ = sqrt (1-w) * ‖y‖ := by
  rw [lead,norm_mul,scale_norm,phase_norm,one_mul]

end Qatlib.Papers.RecurGrover00.MainResults.Equal
