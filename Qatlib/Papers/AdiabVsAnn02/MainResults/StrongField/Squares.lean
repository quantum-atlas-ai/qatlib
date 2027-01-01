/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Shifts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A decomposition into two nonnegative forms with the same mixed coefficient
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

variable {d s : ℝ}

namespace Frame

variable (F : Frame d s)

/-- Single downward shift, dominated by its ordinary-bit coordinate. -/
def down (U V W : ℝ) :=
  F.L*F.t*(U+F.α*W+F.δ*V)^2 + F.N/2*W^2

/-- Single upward shift, dominated by its root coordinate. -/
def up (U V W : ℝ) :=
  F.R*F.t*(V+F.ε*(U+F.β*W))^2 + F.N/2*W^2

/-- Expansion retaining the downward coefficients separately. -/
theorem down_eq (U V W : ℝ) :
    F.down U V W = F.L*F.t*U^2 + F.R*F.u*V^2 +
      (F.L*F.t*F.α^2+F.N/2)*W^2 + 2*F.L*F.t*F.α*U*W +
      2*F.k*U*V + 2*F.k*F.α*V*W := by
  unfold down
  linarith only [congrArg (· * V^2) F.δ_sq,congrArg (· * U * V) F.δ_eq,
    congrArg (· * F.α * V * W) F.δ_eq]

/-- Expansion retaining the upward coefficients separately. -/
theorem up_eq (U V W : ℝ) :
    F.up U V W = F.L*F.u*U^2 + F.R*F.t*V^2 +
      (F.L*F.u*F.β^2+F.N/2)*W^2 + 2*F.L*F.u*F.β*U*W +
      2*F.k*U*V + 2*F.k*F.β*V*W := by
  unfold up
  linarith only [congrArg (· * (U+F.β*W)^2) F.ε_sq,congrArg (· * U * V) F.ε_eq,
    congrArg (· * F.β * V * W) F.ε_eq]

/-- Adding the two directions recovers the original form. Both
directions carry exactly half of the mixed UV coefficient. -/
theorem squares (U V W : ℝ) : F.down U V W + F.up U V W = F.gram U V W := by
  rw [F.down_eq,F.up_eq]
  unfold gram N
  linarith only [congrArg (F.L*U^2 * ·) F.sum_weights,congrArg (F.R*V^2 * ·) F.sum_weights,
    congrArg (· * U * W) F.shifts_b,congrArg (· * V * W) F.shifts_e]

/-- The downward square controls its leading combination. -/
theorem down_le (U V W : ℝ) :
    F.L*F.t*(U+F.α*W+F.δ*V)^2 ≤ F.down U V W :=
  le_add_of_nonneg_right (mul_nonneg (half_pos F.N_pos).le (sq_nonneg W))

/-- The upward square controls its leading combination. -/
theorem up_le (U V W : ℝ) :
    F.R*F.t*(V+F.ε*(U+F.β*W))^2 ≤ F.up U V W :=
  le_add_of_nonneg_right (mul_nonneg (half_pos F.N_pos).le (sq_nonneg W))

end Frame

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
