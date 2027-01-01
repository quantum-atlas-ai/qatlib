/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.PlanarNumerics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A certified geometric enclosure of the planar series

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

open Filter
open scoped Topology

variable {d n r : ℕ}

open Real

theorem limitWinding_nonneg (k : ℕ) : 0 ≤ limitWinding k := by
  cases k with
  | zero => simp [limitWinding]
  | succ k =>
    have hp : 1 ≤ π * ((k+1:ℕ):ℝ) :=
      one_le_mul_of_one_le_of_one_le (by linarith [pi_pos,Real.two_le_pi])
        (by exact_mod_cast Nat.succ_pos k)
    exact mul_nonneg (by positivity) (windingFactor_pos hp).le

theorem exp_period_lower (k : ℕ) :
    509 * (510:ℝ)^k ≤ exp (2*(π*((k+1:ℕ):ℝ))) - 1 := by
  have he : 2*(π*((k+1:ℕ):ℝ)) = ((k+1:ℕ):ℝ) * (2*π) := by ring
  rw [he,exp_nat_mul]
  have hh := pow_le_pow_left₀ (by norm_num) exp_two_pi_interval.1.le (k+1)
  rw [pow_succ] at hh
  have hu : 1 ≤ (510:ℝ)^k := one_le_pow₀ (by norm_num)
  linarith

theorem limitWinding_geometric (k : ℕ) :
    limitWinding (k+1) ≤ (π*509)⁻¹ * (1/510:ℝ)^k := by
  have hl : 1 ≤ ((k+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos k
  have hp := mul_le_mul_of_nonneg_left hl pi_pos.le
  rw [mul_one] at hp
  have hh := exp_period_lower k
  have hu : 0 < (509:ℝ)*510^k := by positivity
  have h := mul_le_mul (inv_anti₀ pi_pos hp) (inv_anti₀ hu hh)
    (inv_nonneg.mpr (hu.le.trans hh)) (inv_pos.mpr pi_pos).le
  refine h.trans_eq ?_
  rw [mul_inv,mul_inv,one_div,inv_pow,mul_assoc]

theorem windingConstant_lower : 0.000591 < windingConstant := by
  have hs := limitWinding_summable.sum_le_tsum {1} (fun k _ => limitWinding_nonneg k)
  rw [sum_singleton,limitWinding,Nat.cast_one,mul_one,windingFactor] at hs
  refine lt_of_lt_of_le ?_ hs
  have he := exp_two_pi_interval
  have hh : 0 < exp (2*π)-1 := by linarith
  refine lt_of_lt_of_le ?_ (mul_le_mul (inv_anti₀ pi_pos pi_lt_d6.le)
    (inv_anti₀ hh (show exp (2*π)-1 ≤ 538 by linarith [he.2]))
    (by norm_num) (by positivity))
  norm_num

theorem windingConstant_upper : windingConstant < 0.000627 := by
  have hs := (summable_nat_add_iff 1).mpr limitWinding_summable
  have hh := summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/510) (by norm_num)
  have he := hs.tsum_le_tsum limitWinding_geometric (hh.mul_left ((π*509)⁻¹))
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at he
  rw [windingConstant,limitWinding_summable.tsum_eq_zero_add,
    show limitWinding 0 = 0 by simp [limitWinding],zero_add]
  refine he.trans_lt ?_
  have hu : (3.141592:ℝ)*509 ≤ π*509 := by linarith [pi_gt_d6]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (inv_anti₀ (by norm_num) hu)
    (by norm_num : (0:ℝ) ≤ (1-1/510)⁻¹)) (by norm_num)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
