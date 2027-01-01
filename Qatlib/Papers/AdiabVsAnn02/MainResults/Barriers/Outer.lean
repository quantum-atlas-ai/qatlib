/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Barriers.Well
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The positive tail and the scale of the negative tail

This is an independent estimate of the scalar gap in Eq. (47) of the bush example.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Barriers

open Finset Filter Real Oscillator Hermite Hermite.NumberData
open scoped Topology

variable {n i j k m p : ℕ} {a b h t u v x y z d r E H K L : ℝ}
variable {c f g : ℕ → ℝ} {D : Grid}

/-- Beyond the right end, the exact factorization already has
quadratic coefficient at least a, regardless of position. -/
theorem Well.right_lower (h : Well a t) (ha : 36 ≤ a) :
    Truncated a t (0.39*√a) ((√a)^2) := by
  intro x
  rw [h.factor,sq_sqrt (by linarith : 0 ≤ a)]
  apply le_trans (min_le_right _ _)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold residualAt
  linarith only [mul_nonneg fourth_positive.le (sq_nonneg (x+t)),
    mul_nonneg fourth_positive.le (sq_nonneg t)]

/-- On the positive tail the well stays near the origin. -/
theorem Well.right_upper (h : Well a t) (ha : 36 ≤ a) :
    LocalBound a t (√a) := by
  have hh : 36 ≤ residualAt a t := by
    unfold residualAt
    linarith only [ha,mul_nonneg fourth_positive.le (sq_nonneg t)]
  have ht : t ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_left hh h.1.le,h.2,rates.2.2.2.2.2]
  apply h.localBound
  intro x hx
  have hu : |x+t| ≤ 2.5 := by
    obtain ⟨hl,hr⟩ := abs_le.mp hx
    apply abs_le.mpr
    constructor <;> linarith only [hl,hr,h.1,ht]
  have hv := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hv
  have hp := pow_le_pow_left₀ h.1.le ht 2
  rw [sq_sqrt (by linarith : 0 ≤ a)]
  unfold residualAt
  linarith only [ha,hv,hp,mul_le_mul_of_nonneg_right rates.2.2.2.1 (sq_nonneg t),
    mul_le_mul_of_nonneg_right rates.2.2.2.1 (sq_nonneg (x+t))]

/-- The gap on the entire half-line a ≥ 36 exceeds the proposed value. -/
theorem right_gap (ha : 36 ≤ a) : 0.6 ≤ separation a := by
  obtain ⟨t,h⟩ := well_exists a
  have hr : 6 ≤ √a := by
    nlinarith only [ha,sqrt_nonneg a,sq_sqrt (by linarith : 0 ≤ a)]
  exact outer_gap hr (h.right_lower ha) (h.right_upper ha)

/-- Far to the left the lower well is at least two and a half units
from the origin. -/
theorem Well.far (h : Well a t) (ha : a ≤ -22) : 2.5 ≤ t := by
  by_contra! ht
  have he := h.positive
  unfold residualAt at he
  have hu := pow_le_pow_left₀ h.1.le ht.le 2
  linarith only [ha,he,hu,mul_le_mul_of_nonneg_right rates.2.2.2.1 (sq_nonneg t)]

/-- At the lower well the linear tilt contributes a bounded residual
quadratic term. -/
theorem Well.residual_small (h : Well a t) (ht : 2.5 ≤ t) :
    residualAt a t ≤ 0.25 := by
  linarith only [mul_le_mul_of_nonneg_right ht h.positive.le,h.2,rates.2.2.2.2.2]

/-- The quadratic upper bound on the required half-unit neighborhood
holds with the same constants as on the positive tail. -/
theorem Well.left_upper (h : Well a t) (ht : 2.5 ≤ t) :
    LocalBound a t (2.4*t) := by
  apply h.localBound
  intro x hx
  have hu : |x+t| ≤ 2.2*t := by
    obtain ⟨hl,hr⟩ := abs_le.mp hx
    apply abs_le.mpr
    constructor <;> linarith only [hl,hr,ht]
  have hv := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hv
  linarith only [hv,h.residual_small ht,pow_le_pow_left₀ (by norm_num) ht 2,
    mul_le_mul_of_nonneg_right rates.2.2.2.1 (sq_nonneg (x+t))]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Barriers
