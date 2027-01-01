/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Products
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two shifted leaf coordinates and their positive remainder
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

variable {d s : ℝ}

namespace Frame

variable (F : Frame d s)

/-- Difference between the two leaf-coordinate corrections. -/
def z := 2*(F.Q-F.H*F.P*F.h^2)/(F.m*F.h)

/-- Root-excited coefficient paired with a downward leaf shift. -/
def α := F.shift-F.u*F.z

/-- Root-excited coefficient paired with an upward leaf shift. -/
def β := F.shift+F.t*F.z

/-- Diagonal mass remaining after both directions have been squared. -/
def N := F.L+F.R+F.f-F.L*F.t*F.α^2-F.L*F.u*F.β^2

/-- The choice of separation realizes the residual mixed transition. -/
theorem z_eq : F.k*F.m*F.z = (1-s)*F.B := by
  have hz : F.m*F.h*F.z = 2*(F.Q-F.H*F.P*F.h^2) :=
    mul_div_cancel₀ _ (mul_pos F.m_pos F.h_pos).ne'
  unfold k B
  linarith only [congrArg ((1-s)*F.H * ·) hz]

/-- The weighted average realizes the fixed-level root transition. -/
theorem shifts_b : F.L*F.t*F.α + F.L*F.u*F.β = F.b := by
  unfold α β b
  linarith only [congrArg (F.L*F.shift * ·) F.sum_weights]

/-- The unweighted sum realizes the leaf transition with excited root. -/
theorem shifts_e : F.k*F.α + F.k*F.β = F.e := by
  unfold α β
  linarith only [congrArg (F.k*F.z * ·) F.sub_weights,F.z_eq,F.schur_B]

private theorem spread :
    F.L*F.t*F.α^2 + F.L*F.u*F.β^2 = F.L*F.shift^2 + F.L*F.t*F.u*F.z^2 := by
  unfold α β
  linarith only [congrArg (F.L*F.shift^2 * ·) F.sum_weights,
    congrArg (F.L*F.t*F.u*F.z^2 * ·) F.sum_weights]

private theorem variance : F.A*(F.L*F.t*F.u*F.z^2) = (1-s)*F.B^2 := by
  apply mul_left_cancel₀ F.c_pos.ne'
  have hv : F.m^2*F.R = (1-s)*F.A := by
    unfold R
    linarith only [congrArg ((1-s) * ·) F.m_sq]
  have h := congrArg (· ^ 2) F.z_eq
  rw [mul_pow,mul_pow,F.k_sq] at h
  linarith only [h,congrArg (F.L*F.t*F.u*F.z^2 * ·) hv]

/-- The final diagonal mass is the last Schur pivot multiplied
by the remaining transverse fraction. -/
theorem remainder : F.A*F.N = (1-s)*F.Δ := by
  unfold N
  linarith only [congrArg (F.A * ·) F.spread,congrArg (F.A * ·) F.schur_C,
    F.variance,congrArg ((1-s) * ·) F.det]

/-- No term of the diagonal remainder can decrease the shifted sum. -/
theorem N_pos : 0 < F.N := by
  have hh := mul_pos F.c_pos F.Δ_pos
  rw [← F.remainder] at hh
  exact pos_of_mul_pos_right hh F.A_pos.le

end Frame

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
