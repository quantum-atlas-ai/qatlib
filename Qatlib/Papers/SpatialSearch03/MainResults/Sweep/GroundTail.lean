/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.Endpoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The initial state is uniformly close to the instantaneous ground vector

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
This is an independent analysis of the varying-rate proposal in section V.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Sweep

open Finset Filter Resolvent
open Qatlib.Foundations.PureStateMath
open scoped Topology ComplexConjugate

variable {d n : ℕ} [NeZero n] {y : ℝ}

open Qatlib.Foundations.PureStateMath.BornBridge

/-- Squared mass before normalization separates into the zero mode and
the nonzero spectrum. -/
theorem scale_split (n d : ℕ) [NeZero n] (y : ℝ) :
    lengthScale n d y ^ 2 = 1 + ∑ m ∈ rest n d, kernel m y ^ 2 := by
  rw [lengthScale_sq,← add_sum_erase _ _ (mem_univ 0),kernel_origin,one_pow,rest]

/-- The squared width bounds the tail of the unnormalized resolvent. -/
theorem scale_tail (n d : ℕ) [NeZero n] (y : ℝ) :
    (y^2)^2 * (lengthScale n d y ^ 2 - 1) ≤ width n d ^ 2 := by
  rw [scale_split,add_sub_cancel_left,width_sq,mul_sum]
  refine sum_le_sum fun m hm => ?_
  rw [← mul_pow]
  have h : y^2*kernel m y ≤ (energy m)⁻¹ := by
    rw [← one_div,le_div_iff₀ (rest_pos hm)]
    linarith [kernel_identity m y,(kernel_range m y).1]
  exact pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (kernel_range _ _).1.le) h _

/-- A volume-independent initial-state error from a width-dependent starting
coordinate. Larger rates have the same guarantee. -/
theorem ground_initial (w : V n d) {L : ℝ} (hl : 0 < L) (hw : 0 < width n d)
    (hy : L*width n d ≤ y^2) :
    ‖toEuclidean_fromVec (ground w y - Uniform (V n d))‖ ≤ 2/L := by
  have hk : 1 ≤ lengthScale n d y := by
    apply (sq_le_sq₀ zero_le_one (lengthScale_pos n d y).le).mp
    rw [one_pow,scale_split]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
  have hu := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hy 2)
    (sub_nonneg.mpr (one_le_pow₀ (n:=2) hk))
  have he : L^2*(lengthScale n d y ^ 2-1) ≤ 1 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < width n d^2)
    linarith [hu.trans (scale_tail n d y)]
  have hq : 1 - (lengthScale n d y)⁻¹ ≤ lengthScale n d y ^ 2 - 1 := by
    rw [sub_le_comm,← one_div,le_div_iff₀ (lengthScale_pos n d y)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg (lengthScale n d y)),
      mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ lengthScale n d y + 1 by positivity)]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [ground_distance_sq,div_pow,le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hq (sq_nonneg L)]

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
