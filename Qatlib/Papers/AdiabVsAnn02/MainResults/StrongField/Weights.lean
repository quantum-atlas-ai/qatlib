/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Gram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Complementary weights for opposite shifts of the excitation index

The smaller weight may vanish. Its use never requires division by that
weight or by the interaction coefficient.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

variable {d s : ℝ}

namespace Frame

variable (F : Frame d s)

/-- Relative square root of the first Schur pivot. -/
def m := Real.sqrt (F.A / F.S)

/-- Larger weight, assigned to a downward ordinary-bit shift. -/
def t := (1+F.m)/2

/-- Smaller weight, assigned to an upward ordinary-bit shift. -/
def u := (1-F.m)/2

/-- Contraction ratio of the two-step recurrence. -/
def ρ := F.u/F.t

/-- Mixed coefficient in the first square. -/
def δ := F.k/(F.L*F.t)

/-- Mixed coefficient in the second square. -/
def ε := F.k/(F.R*F.t)

/-- The relative square root is well-defined and does not vanish. -/
theorem m_pos : 0 < F.m := Real.sqrt_pos.mpr (div_pos F.A_pos F.S_pos)

/-- Original pivot reconstructed from its relative square root. -/
theorem m_sq : F.m^2 * F.S = F.A := by
  rw [m,Real.sq_sqrt (div_pos F.A_pos F.S_pos).le,div_mul_cancel₀ _ F.S_pos.ne']

/-- The normalized square root never exceeds one. -/
theorem m_le : F.m ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  apply le_of_mul_le_mul_right _ F.S_pos
  simpa [F.m_sq] using F.A_le

/-- The lower bound remains strictly positive for every fixed
supercritical multiplier even if the path point depends on the size. -/
theorem m_lower : d^2-1 ≤ (4*d+1)*(2*d)*F.m := by
  have hd := zero_lt_one.trans F.strong
  have hm : F.m^2 ≤ F.m := by nlinarith only [F.m_pos,F.m_le]
  have h := mul_le_mul hm F.S_le F.S_pos.le F.m_pos.le
  rw [F.m_sq] at h
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 4*d+1 by positivity)
  linarith only [F.pivot,h']

/-- The main weight has a fixed lower bound. -/
theorem t_lower : 1/2 ≤ F.t := by unfold t; linarith only [F.m_pos]

/-- The main weight is positive. -/
theorem t_pos : 0 < F.t := lt_of_lt_of_le (by norm_num) F.t_lower

/-- The secondary weight is nonnegative, with zero allowed. -/
theorem u_nonneg : 0 ≤ F.u := div_nonneg (sub_nonneg.mpr F.m_le) (by norm_num)

/-- The two weights form a partition of one. -/
theorem sum_weights : F.t+F.u = 1 := by unfold t u; ring

/-- The difference of the weights equals the normalized square root. -/
theorem sub_weights : F.t-F.u = F.m := by unfold t u; ring

/-- The two-step recurrence coefficient is nonnegative. -/
theorem ρ_nonneg : 0 ≤ F.ρ := div_nonneg F.u_nonneg F.t_pos.le

/-- The loss in the two-step recurrence dominates the normalized
square root. -/
theorem ρ_bound : F.ρ ≤ 1-F.m := by
  have h₁ : F.t ≤ 1 := by linarith only [F.sum_weights,F.u_nonneg]
  apply (div_le_iff₀ F.t_pos).mpr
  linarith only [F.sub_weights,mul_le_of_le_one_right F.m_pos.le h₁]

/-- The physical root splitting is positive away from the endpoint. -/
theorem R_pos : 0 < F.R := mul_pos F.c_pos F.S_pos

/-- The mixed transition strength has the convention of a nonnegative
off-diagonal in the rotated coordinates. -/
theorem k_nonneg : 0 ≤ F.k :=
  div_nonneg (mul_nonneg (mul_nonneg F.c_pos.le F.H_nonneg) F.h_pos.le) (by norm_num)

/-- Main branch mixed coefficient is nonnegative. -/
theorem δ_nonneg : 0 ≤ F.δ := div_nonneg F.k_nonneg (mul_pos F.L_pos F.t_pos).le

/-- Secondary branch mixed coefficient is nonnegative. -/
theorem ε_nonneg : 0 ≤ F.ε := div_nonneg F.k_nonneg (mul_pos F.R_pos F.t_pos).le

end Frame

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
