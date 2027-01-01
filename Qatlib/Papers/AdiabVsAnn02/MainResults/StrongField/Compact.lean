/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Margin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform bounds up to the endpoint on all normalized one-site parameters
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

variable {d s : ℝ}

namespace Frame

variable (F : Frame d s)

/-- The longitudinal coefficient cannot exceed twice the normalized
root splitting. -/
theorem H_le_S : F.H ≤ 2*F.S := by
  have h := F.Δ_pos
  unfold Δ at h
  have hu : F.r ≤ F.S := F.r_le.trans (F.strong.le.trans F.d_le)
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) F.S_pos.le)
  linarith only [h,mul_le_mul_of_nonneg_left hu F.S_pos.le,sq_nonneg F.S]

private theorem polarized : F.Q^2*(1+F.P) ≤ 4*(1-F.P) := by
  have h₁ : F.Q*F.r ≤ 2*(1-F.P) := by
    apply le_of_mul_le_mul_left _ F.S_pos
    have hh := mul_le_mul_of_nonneg_right F.H_le_S (sub_nonneg.mpr F.p_lt.le)
    linarith only [hh,F.back]
  have h₂ := pow_le_pow_left₀ (mul_nonneg F.q_nonneg F.r_pos.le) h₁ 2
  apply le_of_mul_le_mul_right _ (sub_pos.mpr F.p_lt)
  linarith only [h₂,congrArg (F.Q^2 * ·) F.leaf_unit]

/-- Even near the terminal point the root polarization stays away
from the fully polarized direction. -/
theorem Q_le : F.Q ≤ 4/5 := by
  by_contra! h
  have hp : 4/5 < F.P := h.trans_le F.ordered
  have h₁ : (4/5:ℝ)^2*(1+4/5) ≤ F.Q^2*(1+F.P) :=
    mul_le_mul (pow_le_pow_left₀ (by norm_num) h.le 2) (by linarith) (by norm_num)
      (sq_nonneg _)
  linarith only [h₁,F.polarized,hp]

/-- The root transverse component has a positive lower bound. -/
theorem h_lower : 1/2 ≤ F.h := by
  apply le_of_sq_le_sq _ F.h_pos.le
  linarith only [F.root_unit,pow_le_pow_left₀ F.q_nonneg F.Q_le 2]

/-- A bound on the largest normalized root splitting. -/
theorem S_le : F.S ≤ 2*d := by
  linarith only [F.root_transverse,mul_le_mul_of_nonneg_left F.h_lower F.S_pos.le]

/-- The dimensionless longitudinal coefficient is uniformly bounded. -/
theorem H_le : F.H ≤ 5 := by
  linarith only [F.p_lt,F.response,mul_le_mul_of_nonneg_left F.Q_le F.H_nonneg]

/-- The leaf splitting dominates the transverse coefficient. -/
theorem c_le : 1-s ≤ F.L :=
  F.leaf_transverse.symm.trans_le (mul_le_of_le_one_right F.L_pos.le F.r_le)

/-- The leaf splitting stays positive in the limit of zero transverse field. -/
theorem L_lower : 1/11 ≤ F.L := by
  linarith only [F.longitudinal,F.c_le,mul_le_mul_of_nonneg_left F.H_le F.L_pos.le]

/-- The ordinary-bit splitting does not exceed the initial splitting. -/
theorem L_le : F.L ≤ 1 := by
  have h₁ : F.L*F.P ≤ s := by
    rw [F.response,← mul_assoc]
    have hs : F.L*F.H = s/2 := by linarith only [F.longitudinal]
    rw [hs]
    linarith only [mul_nonneg F.time.1 F.q_nonneg,F.time.1]
  have h₂ := pow_le_pow_left₀ (mul_nonneg F.L_pos.le F.P_nonneg) h₁ 2
  have h₃ := congrArg (· ^ 2) F.leaf_transverse
  apply le_of_sq_le_sq _ zero_le_one
  linarith only [h₂,h₃,congrArg (F.L^2 * ·) F.leaf_unit,mul_nonneg F.time.1 F.c_pos.le]

/-- Quantitative vanishing of the ordinary-bit transverse component. -/
theorem r_le_c : F.r ≤ 11*(1-s) := by
  linarith only [F.leaf_transverse,mul_le_mul_of_nonneg_right F.L_lower F.r_pos.le]

end Frame

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
