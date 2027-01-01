/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The normalized Schur complement of the three excitation coefficients
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

variable {d s : ℝ}

namespace Frame

variable (F : Frame d s)

/-- Root gap per leaf, before the order-one correction. -/
def R := (1-s)*F.S

/-- Coupling of one leaf transition and one root transition. -/
def k := (1-s)*F.H*F.h/2

/-- Ratio of the root transition at a fixed leaf level to the leaf splitting. -/
def shift := F.H*F.P*F.h

/-- Root transition coefficient per leaf excitation. -/
def b := F.L*F.shift

/-- Leaf transition coefficient in the excited root state. -/
def e := (1-s)*F.H*F.Q

/-- Mixed diagonal coefficient in the excitation basis. -/
def f := s*F.P*F.Q

/-- First diagonal of the normalized Schur complement. -/
def A := F.S-F.r*F.H^2*F.h^2

/-- Off-diagonal coefficient of the normalized Schur complement. -/
def B := F.H*(F.Q-F.H*F.P*F.h^2)

/-- Last diagonal of the normalized Schur complement. -/
def C := F.S+F.r*(1+F.H^2*F.h^2)

/-- The stationary relation in squared form. -/
theorem shift_eq : F.P^2 + 2*F.H*F.P*F.Q = F.H^2*F.h^2 := by
  linarith only [congrArg (F.H * ·) F.bias,congrArg (F.P * ·) F.response]

/-- The Schur determinant is exactly the expression bounded by the
strict multiplier excess. -/
theorem det : F.A*F.C-F.B^2 = F.Δ := by
  have h₁ : F.r^2*F.h^2*(1+F.H^2*F.h^2)+(F.Q-F.H*F.P*F.h^2)^2 = 1 := by
    linarith only [F.root_unit,congrArg (F.h^2 * ·) F.shift_eq,
      congrArg (F.h^2 * ·) F.leaf_unit,congrArg (F.H^2*F.h^4 * ·) F.leaf_unit]
  unfold A B C Δ
  linarith only [congrArg (F.H^2 * ·) h₁]

/-- Sum of the two normalized diagonal entries. -/
theorem trace_eq : F.A+F.C = 2*F.S+F.r := by
  unfold A C
  ring

/-- The second diagonal of the Schur complement is strictly positive. -/
theorem C_pos : 0 < F.C := by
  have h₁ := F.S_pos
  have h₂ := F.r_pos
  unfold C
  positivity

/-- The first diagonal of the Schur complement is strictly positive. -/
theorem A_pos : 0 < F.A :=
  pos_of_mul_pos_left (by linarith only [F.Δ_pos,F.det,sq_nonneg F.B]) F.C_pos.le

/-- The normalized Schur pivot does not exceed the root splitting. -/
theorem A_le : F.A ≤ F.S := by
  have h₁ := F.r_pos
  unfold A
  exact sub_le_self _ (by positivity)

/-- The leaf-level square removes exactly the expected last diagonal. -/
theorem schur_C : F.L+F.R+F.f-F.L*F.shift^2 = (1-s)*F.C := by
  unfold C R f shift
  rw [← F.leaf_transverse]
  linarith only [congrArg (F.L * ·) F.shift_eq,
    congrArg (F.L * ·) F.leaf_unit,congrArg (F.L*F.H^2*F.h^2 * ·) F.leaf_unit,
    congrArg (· * F.P * F.Q) F.longitudinal]

/-- The off-diagonal after removing the ordinary-bit contribution. -/
theorem schur_B : F.e-2*F.k*F.shift = (1-s)*F.B := by
  unfold B e k shift
  ring

/-- The first diagonal after removing the ordinary-bit contribution. -/
theorem schur_A : F.R-F.L*(F.r*F.H*F.h)^2 = (1-s)*F.A := by
  unfold R A
  rw [← F.leaf_transverse]
  ring

/-- The normalization of the mixed coupling in leaf units. -/
theorem k_eq : 2*F.k = F.L*(F.r*F.H*F.h) := by
  unfold k
  rw [← F.leaf_transverse]
  ring

end Frame

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
