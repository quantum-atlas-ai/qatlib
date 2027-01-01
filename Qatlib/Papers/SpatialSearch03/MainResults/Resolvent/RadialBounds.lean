/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.RegularRadial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Pointwise comparison to a radial logarithmic kernel

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset MeasureTheory TopologicalSpace Filter
open ThetaSums
open scoped ComplexConjugate Topology

variable {n d j : ℕ}


open Real

variable {p : ℕ}

/-- Main radial coefficient, before multiplication by sphere area. -/
def logKernel (p : ℕ) (r : ℝ) := radialFactor ^ p / r

/-- A remainder with a bounded integral from 1/k to a fixed outer radius. -/
def radialRemainder (d p : ℕ) (k r : ℝ) := p * π^2 + (4 * p * d / k) * (r ^ 2)⁻¹

/-- The moment of the regularized symbol pulled back to Euclidean coordinates. -/
def angularMoment (j p : ℕ) (x : Space d) := smooth j (angles x) ^ p

/-- Away from the inner and outer endpoints, multiplication by the
radial Jacobian gives a remainder controlled by a constant and r⁻²/k. -/
theorem annular_compare [NeZero d] (hd : d = 2*p) {x : Space d} (hx : x ∈ cell d)
    (hl : ((2:ℝ)^j)⁻¹ < ‖x‖) (hu : ‖x‖ ≤ 1/4) :
    |angularMoment j p x - logKernel p ‖x‖ / ‖x‖^(d-1)| ≤
      radialRemainder d p (2^j) ‖x‖ / ‖x‖^(d-1) := by
  have hk : 0 < (2:ℝ)^j := by positivity
  have hr := lt_trans (inv_pos.mpr hk) hl
  have h1 : 1 ≤ (2:ℝ)^j * ‖x‖ := by
    rw [mul_comm]
    exact (div_le_iff₀ hk).mp (by rw [one_div];exact hl.le)
  have he : 4*d / (((2:ℝ)^j)^2 * ‖x‖^2) ≤ 4*d / ((2:ℝ)^j * ‖x‖) := by
    rw [← mul_pow]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have h2 := (smooth_radial_error hx hr j).trans
    (add_le_add (mul_le_mul_of_nonneg_left
      (show ‖x‖^2 ≤ ‖x‖ by nlinarith) (sq_nonneg π)) he)
  have h3 := (powers_difference (mul_nonneg (sq_nonneg _) (smooth_nonneg _ _))
    (smooth_radial hx hr j) radial_range.1 radial_range.2 p).trans
      (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  rw [mul_pow,← pow_mul,← hd] at h3
  have h4 : ‖x‖^d = ‖x‖^(d-1)*‖x‖ := by
    rw [← pow_succ, Nat.sub_add_cancel (NeZero.pos d)]
  apply le_of_mul_le_mul_left _ (pow_pos hr d)
  rw [← abs_of_pos (pow_pos hr d),← abs_mul,abs_of_pos (pow_pos hr d),mul_sub]
  have ht (z : ℝ) : ‖x‖^d * (z / ‖x‖^(d-1)) = z * ‖x‖ := by
    rw [h4]
    field_simp
  rw [ht,ht,logKernel,div_mul_cancel₀ _ hr.ne',angularMoment]
  refine h3.trans_eq ?_
  unfold radialRemainder
  field_simp

/-- The smoothing cap controls the innermost ball at the finite grid scale. -/
theorem inner_cap [NeZero d] (hd : d = 2*p) (j : ℕ) (x : Space d) :
    angularMoment j p x ≤ ((2:ℝ)^j)^d := by
  apply (pow_le_pow_left₀ (smooth_nonneg j (angles x)) (smooth_cap j (angles x)) p).trans_eq
  rw [← pow_mul,← hd]

/-- Outside the fixed quarter-radius ball the smooth inverse powers are
bounded uniformly in the dyadic resolution. -/
theorem outer_cap [NeZero d] {x : Space d} (hx : x ∈ cell d)
    (hr : 1/4 ≤ ‖x‖) (j p : ℕ) : angularMoment j p x ≤ 16^p := by
  apply pow_le_pow_left₀ (smooth_nonneg _ _)
  have h := smooth_radial hx (by linarith) j
  have h1 := pow_le_pow_left₀ (by norm_num) hr 2
  nlinarith [mul_le_mul_of_nonneg_right h1 (smooth_nonneg j (angles x))]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
