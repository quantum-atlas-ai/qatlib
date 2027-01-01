/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A strict determinant margin for the ordered stationary frame

The identity below uses the multiplier d in the unscaled Hamiltonian.
The lower bound degenerates at one, as expected for the critical case.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

variable {d s : ℝ}

namespace Frame

variable (F : Frame d s)

/-- Determinant after removing the leaf pivot and dividing by the
remaining interpolation fraction. -/
def Δ : ℝ := F.S^2 + F.S*F.r - F.H^2

/-- A transverse component of a unit vector is at most one. -/
theorem r_le : F.r ≤ 1 := by
  nlinarith only [F.leaf_unit,sq_nonneg F.P]

/-- The root transverse component is at most one. -/
theorem h_le : F.h ≤ 1 := by
  nlinarith only [F.root_unit,sq_nonneg F.Q]

/-- Normalizing by the transverse fraction makes the root splitting
at least the external multiplier. -/
theorem d_le : d ≤ F.S := by
  exact F.root_transverse.symm.trans_le (mul_le_of_le_one_right F.S_pos.le F.h_le)

/-- A cancellation of the potentially small bias factor. -/
theorem bias : F.H*F.h^2 = F.P*(1+F.Q) := by
  rw [F.response]
  linarith only [congrArg (F.H * ·) F.root_unit]

private theorem cancel_bias : F.S*F.Q*(1+F.P) = F.H*F.r := by
  apply mul_right_cancel₀ F.r_pos.ne'
  calc
    _ = F.S*F.r*F.Q*(1+F.P) := by ring
    _ = F.H*(1-F.P)*(1+F.P) := by rw [F.back]
    _ = _ := by linarith only [congrArg (F.H * ·) F.leaf_unit]

/-- The stationary equations relate the determinant exactly to the
excess of the squared multiplier over one. -/
theorem determinant_identity :
    (F.P-F.Q)*F.Δ = F.H*(d^2-1) := by
  have h₁ : F.S^2 * (F.P-F.Q-F.H*F.h^2) = -F.S*F.H*F.r := by
    rw [F.bias]
    linarith only [congrArg (F.S * ·) F.cancel_bias]
  have h₂ : F.S*F.r*(F.P-F.Q-F.H) = -F.H*(1-F.P)*(F.H+1) := by
    calc
      _ = -(F.S*F.r*F.Q)*(F.H+1) := by rw [F.response]; ring
      _ = _ := by rw [F.back]; ring
  unfold Δ
  linarith only [h₁,h₂,congrArg (F.H * ·) F.response,
    congrArg (fun z => F.H*z^2) F.root_transverse]

include F in
/-- The bound is strict at every fixed supercritical multiplier. -/
theorem excess : 0 < d^2-1 := by nlinarith only [F.strong]

/-- The determinant has a uniform margin, including the initial
point where both longitudinal polarizations vanish. -/
theorem margin : d^2-1 ≤ F.Δ := by
  rcases F.H_nonneg.eq_or_lt with h|h
  · unfold Δ
    rw [← h]
    have hp := zero_lt_one.trans F.strong
    linarith only [pow_le_pow_left₀ hp.le F.d_le 2,mul_nonneg F.S_pos.le F.r_pos.le]
  have h₀ : 0 < (F.P-F.Q)*F.Δ := F.determinant_identity.symm ▸ mul_pos h F.excess
  have h₁ := pos_of_mul_pos_right h₀ (sub_nonneg.mpr F.ordered)
  have h₂ : F.P-F.Q ≤ F.H := by
    rw [F.response]
    linarith only [mul_nonneg h.le F.q_nonneg,F.q_nonneg]
  apply le_of_mul_le_mul_left _ h
  rw [← F.determinant_identity]
  exact mul_le_mul_of_nonneg_right h₂ h₁.le

/-- The normalized two-coordinate block is nonsingular. -/
theorem Δ_pos : 0 < F.Δ := F.excess.trans_le F.margin

end Frame

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
