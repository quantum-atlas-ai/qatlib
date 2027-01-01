/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Weights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact mixed and square coefficients in the two directions
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

variable {d s : ℝ}

namespace Frame

variable (F : Frame d s)

/-- Product of the complementary weights. -/
theorem tu : 4*F.t*F.u = 1-F.m^2 := by
  unfold t u
  ring

/-- The mixed matrix element squared equals the product of the two
assigned diagonal elements. -/
theorem k_sq : F.k^2 = F.L*F.R*F.t*F.u := by
  have h : F.m^2*F.R = (1-s)*F.A := by
    unfold R
    linarith only [congrArg ((1-s) * ·) F.m_sq]
  linarith only [congrArg (F.L*F.R * ·) F.tu,congrArg (F.L * ·) h,
    congrArg (F.L * ·) F.schur_A,congrArg (· ^ 2) F.k_eq]

/-- The first square produces the mixed matrix coefficient. -/
theorem δ_eq : F.L*F.t*F.δ = F.k :=
  mul_div_cancel₀ _ (mul_pos F.L_pos F.t_pos).ne'

/-- The second square produces the same mixed coefficient. -/
theorem ε_eq : F.R*F.t*F.ε = F.k :=
  mul_div_cancel₀ _ (mul_pos F.R_pos F.t_pos).ne'

/-- The first square contributes the smaller root diagonal. -/
theorem δ_sq : F.L*F.t*F.δ^2 = F.R*F.u := by
  apply mul_left_cancel₀ (mul_pos F.L_pos F.t_pos).ne'
  linarith only [congrArg (· ^ 2) F.δ_eq,F.k_sq]

/-- The second square contributes the smaller leaf diagonal. -/
theorem ε_sq : F.R*F.t*F.ε^2 = F.L*F.u := by
  apply mul_left_cancel₀ (mul_pos F.R_pos F.t_pos).ne'
  linarith only [congrArg (· ^ 2) F.ε_eq,F.k_sq]

/-- The two directions combine to a strictly contracting coefficient. -/
theorem ratio : F.δ*F.ε = F.ρ := by
  apply (eq_div_iff F.t_pos.ne').mpr
  apply mul_left_cancel₀ (mul_pos F.L_pos F.R_pos).ne'
  have h := congrArg₂ (· * ·) F.δ_eq F.ε_eq
  apply mul_left_cancel₀ F.t_pos.ne'
  linarith only [h,F.k_sq]

/-- Simple uniform bound for the mixed matrix element. -/
theorem k_le : F.k ≤ 5*(1-s)/2 := by
  have h₁ := mul_le_of_le_one_right F.H_nonneg F.h_le
  linarith only [show F.k=(1-s)*F.H*F.h/2 from rfl,
    mul_le_mul_of_nonneg_left (h₁.trans F.H_le) F.c_pos.le]

/-- The first mixed coefficient vanishes proportionally to the
remaining transverse field. -/
theorem δ_le : F.δ ≤ 55*(1-s) := by
  have h₁ := mul_le_mul F.L_lower F.t_lower (by norm_num) F.L_pos.le
  linarith only [mul_le_mul_of_nonneg_right h₁ F.δ_nonneg,F.k_le,F.δ_eq]

/-- The second mixed coefficient stays bounded through the final window. -/
theorem ε_le : F.ε ≤ 5 := by
  have h₁ := mul_le_mul (F.strong.le.trans F.d_le) F.t_lower (by norm_num) F.S_pos.le
  have h₂ := mul_le_mul_of_nonneg_left h₁ F.c_pos.le
  have h₃ := F.ε_eq
  unfold R at h₃
  apply le_of_mul_le_mul_left _ F.c_pos
  linarith only [mul_le_mul_of_nonneg_right h₂ F.ε_nonneg,h₃,F.k_le]

end Frame

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
