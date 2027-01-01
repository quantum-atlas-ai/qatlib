/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.LogGrowth
public import Qatlib.Papers.SpatialSearch03.MainResults.ThetaSums.LatticeSum2Bound
public import Qatlib.Papers.SpatialSearch03.MainResults.ThetaSums.LatticeSumBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform lower and upper bounds for the moments in high dimensions

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open ThetaSums
open scoped ComplexConjugate

variable {n d : ℕ} [NeZero n]


variable {γ B L T x : ℝ}

theorem latSum2_ge_first (n d : ℕ) [NeZero n] :
    (4 * (d : ℝ))⁻¹ * latSum1 n d ≤ latSum2 n d := by
  rw [latSum1,latSum2,mul_left_comm, mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun m hm => ?_)
    (inv_nonneg.mpr (volume_pos n d).le)
  rw [sq]
  exact mul_le_mul_of_nonneg_right
    (inv_dispersion_ge_four (NeZero.pos n) (mem_erase.mp hm).1)
    (inv_nonneg.mpr (dispersion_nonneg _))

theorem second_floor (hn : 1 < n) (hd : 0 < d) :
    (4 * (d : ℝ))⁻¹ * (8 * (d : ℝ))⁻¹ ≤ latSum2 n d :=
  (mul_le_mul_of_nonneg_left (latSum1_ge_eighth hn hd) (by positivity)).trans
    (latSum2_ge_first n d)

theorem width_floor (hn : 1 < n) (hd : 0 < d) :
    Real.sqrt ((n : ℝ)^d) ≤ 8 * (d : ℝ) * width n d := by
  have hp : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hb : (8 * (d : ℝ))⁻¹ ^ 2 ≤ latSum2 n d := by
    refine le_trans ?_ (second_floor hn hd)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (by linarith)) (by positivity)
  have h := mul_le_mul_of_nonneg_left hb (volume_pos n d).le
  rw [← width_sq_volume,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at h
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (width_pos hn hd).le)
  rw [Real.sq_sqrt (volume_pos _ _).le,mul_pow,mul_comm]
  exact h

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
