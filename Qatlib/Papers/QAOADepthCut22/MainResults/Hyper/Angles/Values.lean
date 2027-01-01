/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles.Station
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Coordinates recovered from a positive stationary slope
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles

namespace Shape
namespace Root

variable {F : Shape} {z : ℝ} (r : F.Root z)
include r

/-- Positive damping parameter. -/
theorem T_pos : 0 < F.T z := one_div_pos.mpr r.denom

/-- The product of the damping parameter and its reciprocal is one. -/
theorem reciprocal : F.T z * F.u z = 1 := one_div_mul_cancel r.denom.ne'

/-- Positive squared mixer sine. -/
theorem X_pos : 0 < F.X z := div_pos r.denom F.q_pos

end Root

variable (F : Shape)

/-- The candidate probabilities sum to one. -/
theorem probabilities (z : ℝ) : F.X z + F.Y z = 1 := by unfold Y;ring

/-- Linear relations between the probabilities and the elasticity. -/
theorem weights (z : ℝ) :
    F.q * F.X z = F.u z ∧ F.q * F.Y z = F.k + F.elasticity z := by
  have hx : F.q * F.X z = F.u z := mul_div_cancel₀ _ F.q_pos.ne'
  refine ⟨hx,?_⟩
  rw [Y,mul_sub,hx,q,u]
  ring

namespace Root

variable {F : Shape} {z : ℝ} (r : F.Root z)
include r

/-- Exact slope identity at a root. -/
theorem slope : Real.exp (-F.T z) * F.X z = z * F.Y z := by
  have he := sub_eq_zero.mp r.eq
  have hy : F.q * F.Y z = F.q - F.u z := by rw [Y,mul_sub,mul_one,(F.weights z).1]
  apply mul_left_cancel₀ F.q_pos.ne'
  rw [mul_left_comm F.q _ (F.X z),(F.weights z).1,mul_left_comm F.q z,hy,
    Real.exp_neg,inv_mul_eq_div,div_eq_iff (Real.exp_pos _).ne']
  exact he.symm

/-- The model at these coordinates simplifies without any exponential. -/
theorem peak_eq : F.model (F.T z) (F.X z) (F.Y z) z = F.peak z := by
  unfold model peak
  rw [mul_assoc (F.T z) _ (F.X z),r.slope,pow_succ]
  ring

variable (h : F.Valid)
include h

/-- Nonnegativity of the elasticity at the selected root. -/
theorem elasticity_nonneg : 0 ≤ F.elasticity z :=
  div_nonneg (sensitivity_nonneg h r.pos.le r.small) r.poly.le

/-- The candidate squared cosine is strictly positive. -/
theorem Y_pos : 0 < F.Y z := by
  have hu : F.u z ≤ 1 := sub_le_self _ (r.elasticity_nonneg h)
  exact sub_pos.mpr ((div_lt_one F.q_pos).mpr (hu.trans_lt (more h)))

/-- The stationary score is strictly positive. -/
theorem peak_pos : 0 < F.peak z :=
  mul_pos (mul_pos (mul_pos r.T_pos r.pos) (pow_pos (r.Y_pos h) _)) (pow_pos r.poly _)

end Root
end Shape

end Qatlib.Papers.QAOADepthCut22.MainResults.Hyper.Angles
