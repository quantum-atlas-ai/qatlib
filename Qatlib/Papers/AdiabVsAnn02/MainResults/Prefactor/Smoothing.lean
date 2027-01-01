/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A uniformly Lipschitz slope correction near a turning point
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor

open Real

variable {u v a b c d p m L : ℝ} {n : ℕ}

/-- Regularized distance from zero. -/
def modulus (d u : ℝ) := √(d^2+u^2)

/-- Smooth slope correction of height d and inverse-distance tail. -/
def bump (d u : ℝ) := d^2/modulus d u

/-- Lower and upper elementary bounds on the regularized distance. -/
theorem modulus_bounds (hd : 0 < d) (u : ℝ) :
    d ≤ modulus d u ∧ |u| ≤ modulus d u ∧ modulus d u ≤ d+|u| := by
  have hz : 0 ≤ d^2+u^2 := by positivity
  refine ⟨(le_sqrt hd.le hz).mpr (le_add_of_nonneg_right (sq_nonneg _)),?_,?_⟩
  · apply (le_sqrt (abs_nonneg _) hz).mpr
    rw [sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  nlinarith only [sq_abs u,mul_nonneg hd.le (abs_nonneg u)]

/-- The regularized distance is strictly positive. -/
theorem modulus_pos (hd : 0 < d) (u : ℝ) : 0 < modulus d u :=
  hd.trans_le (modulus_bounds hd u).1

/-- The regularized distance is one-Lipschitz at every positive scale. -/
theorem modulus_lip (hd : 0 < d) (u v : ℝ) :
    |modulus d u-modulus d v| ≤ |u-v| := by
  have hu := (modulus_bounds hd u).2.1
  have hv := (modulus_bounds hd v).2.1
  have hp := add_pos (modulus_pos hd u) (modulus_pos hd v)
  have he : (modulus d u-modulus d v)*(modulus d u+modulus d v) = (u-v)*(u+v) := by
    unfold modulus
    linarith only [sq_sqrt (by positivity : 0 ≤ d^2+u^2),
      sq_sqrt (by positivity : 0 ≤ d^2+v^2)]
  apply le_of_mul_le_mul_right _ hp
  rw [← abs_of_pos hp,← abs_mul,he,abs_mul,abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hu hv)) (abs_nonneg _)

/-- The smooth correction is positive and bounded by its scale. -/
theorem bump_bounds (hd : 0 < d) (u : ℝ) :
    0 < bump d u ∧ bump d u ≤ d ∧ d^2 ≤ bump d u*(d+|u|) := by
  have hp := modulus_pos hd u
  have hu : 0 < bump d u := div_pos (pow_pos hd 2) hp
  refine ⟨hu,(div_le_iff₀ hp).mpr ?_,?_⟩
  · rw [sq]
    exact mul_le_mul_of_nonneg_left (modulus_bounds hd u).1 hd.le
  apply le_trans _ (mul_le_mul_of_nonneg_left (modulus_bounds hd u).2.2 hu.le)
  rw [bump,div_mul_cancel₀ _ hp.ne']

/-- The Lipschitz bound for the correction is independent of d. -/
theorem bump_lip (hd : 0 < d) (u v : ℝ) : |bump d u-bump d v| ≤ |u-v| := by
  have hu := modulus_pos hd u
  have hv := modulus_pos hd v
  have hh : d^2 ≤ modulus d u*modulus d v := by
    rw [sq]
    exact mul_le_mul (modulus_bounds hd u).1 (modulus_bounds hd v).1 hd.le hu.le
  have he : (bump d u-bump d v)*(modulus d u*modulus d v) =
      d^2*(modulus d v-modulus d u) := by
    unfold bump
    field_simp
  apply le_of_mul_le_mul_right _ (mul_pos hu hv)
  rw [← abs_of_pos (mul_pos hu hv),← abs_mul,he,abs_mul,abs_of_pos (mul_pos hu hv),
    abs_of_nonneg (sq_nonneg _),abs_sub_comm _ (modulus d u),mul_comm (d^2)]
  exact mul_le_mul (modulus_lip hd u v) hh (sq_nonneg _) (abs_nonneg _)

end Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor
