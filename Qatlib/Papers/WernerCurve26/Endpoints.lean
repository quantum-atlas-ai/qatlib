/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Scalar endpoint reductions for the Werner curve

The two- and three-copy deficit bounds follow from scalar inequalities
at the endpoints and, for the cubic expression, a middle Bernstein
coefficient. These lemmas take all the scalar inequalities as hypotheses.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Papers.WernerCurve26

/-- **Two-body endpoint core (real).**  For `0 ≤ α ≤ 1/2` and real data with
`T ≤ 3F` and `T ≤ 2F + (1/2)Q`, the affine-in-α deficit identity
`φ(α) = (1−2α)φ(0) + 2α·φ(1/2)` gives `(1−2α)(1−α)F ≤ F − αT + α²Q`. -/
theorem two_body_lower_bound_of_endpoints {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    {F T Q : ℝ} (hI : T ≤ 3 * F) (hII : T ≤ 2 * F + (1 / 2) * Q) :
    (1 - 2 * α) * (1 - α) * F ≤ F - α * T + α ^ 2 * Q := by
  have eid : F - α * T + α ^ 2 * Q - (1 - 2 * α) * (1 - α) * F
      = α * ((1 - 2 * α) * (3 * F - T) + 2 * α * (2 * F + (1 / 2) * Q - T)) := by
    ring
  have h1 : 0 ≤ 1 - 2 * α := by linarith
  have h2 : 0 ≤ 3 * F - T := by linarith
  have h3 : 0 ≤ 2 * F + (1 / 2) * Q - T := by linarith
  have hnn : 0 ≤ α * ((1 - 2 * α) * (3 * F - T)
      + 2 * α * (2 * F + (1 / 2) * Q - T)) :=
    mul_nonneg hα0 (add_nonneg (mul_nonneg h1 h2)
      (mul_nonneg (show (0 : ℝ) ≤ 2 * α by linarith) h3))
  linarith

/-- **Three-body endpoint core (real).**  For `0 ≤ α ≤ 1/2` and real data
`F, S₁, S₂, Q` with
`S₁ ≤ 4F`, `4S₁ ≤ 11F + S₂` and `4S₁ ≤ 8F + 2S₂ − Q`,
the Bernstein-basis decomposition of the deficit (in the basis
`(1−t)², 2t(1−t), t²` of `t = 2α`) gives
`(1−2α)(1−α)²F ≤ F − αS₁ + α²S₂ − α³Q`. -/
theorem three_body_lower_bound_of_endpoints {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    {F S₁ S₂ Q : ℝ} (hI : S₁ ≤ 4 * F) (hII : 4 * S₁ ≤ 11 * F + S₂)
    (hIII : 4 * S₁ ≤ 8 * F + 2 * S₂ - Q) :
    (1 - 2 * α) * (1 - α) ^ 2 * F ≤ F - α * S₁ + α ^ 2 * S₂ - α ^ 3 * Q := by
  have eid : 4 * (F - α * S₁ + α ^ 2 * S₂ - α ^ 3 * Q - (1 - 2 * α) * (1 - α) ^ 2 * F)
      = α * (4 * ((1 - 2 * α) ^ 2 * (4 * F - S₁))
        + 2 * ((2 * α) * (1 - 2 * α)) * (11 * F + S₂ - 4 * S₁)
        + ((2 * α) ^ 2) * (8 * F + 2 * S₂ - Q - 4 * S₁)) := by
    ring
  have h1 : 0 ≤ 1 - 2 * α := by linarith
  have h2 : 0 ≤ 11 * F + S₂ - 4 * S₁ := by linarith
  have h3 : 0 ≤ 8 * F + 2 * S₂ - Q - 4 * S₁ := by linarith
  have hnn : 0 ≤ 4 * (F - α * S₁ + α ^ 2 * S₂ - α ^ 3 * Q
      - (1 - 2 * α) * (1 - α) ^ 2 * F) := by
    rw [eid]
    have p1 : 0 ≤ 4 * ((1 - 2 * α) ^ 2 * (4 * F - S₁)) :=
      mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (by linarith))
    have p2 : 0 ≤ 2 * ((2 * α) * (1 - 2 * α)) * (11 * F + S₂ - 4 * S₁) :=
      mul_nonneg (mul_nonneg (by norm_num)
        (mul_nonneg (show (0 : ℝ) ≤ 2 * α by linarith) h1)) h2
    have p3 : 0 ≤ ((2 * α) ^ 2) * (8 * F + 2 * S₂ - Q - 4 * S₁) :=
      mul_nonneg (sq_nonneg _) h3
    exact mul_nonneg hα0 (add_nonneg (add_nonneg p1 p2) p3)
  linarith

/-- The scalar continuation identity in MacCormack and Bao's continuation proposition.
The coefficients are the partial-trace square sums of orders zero through three.
The identity can be used with arbitrary real coefficients and parameter. -/
theorem three_body_continuation_identity (α F S₁ S₂ Q : ℝ) :
    F - α * S₁ + α ^ 2 * S₂ - α ^ 3 * Q
      = (1 - 2 * α) * (1 - α) ^ 2 * F
        + (4 * α * (1 + α) / 3) * (F - S₁ / 2 + S₂ / 4 - Q / 8)
        + α * (1 - 2 * α) * (2 / 3 - α) * (F - Q / 2)
        + 2 * α * (1 - 2 * α) * (F - (S₁ + S₂) / 6 + Q / 4) := by
  ring

end Qatlib.Papers.WernerCurve26
