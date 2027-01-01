/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Sweep.TransportBounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Monotonicity and speed of the physical coupling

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

/-- The lattice hopping rate vanishes at the localized endpoint. -/
theorem coupling_zero (n d : ℕ) [NeZero n] : coupling n d 0 = 0 := by simp [coupling]

/-- The coupling is the sum of increasing mode contributions divided by volume. -/
theorem coupling_sum (n d : ℕ) [NeZero n] (y : ℝ) :
    coupling n d y = (∑ m : V n d, y^2 * kernel m y) / (n:ℝ)^d := by
  rw [coupling,depth,← mul_div_assoc,mul_sum]

/-- Varying y from positive values down to zero lowers the physical
coupling strictly. -/
theorem coupling_strict (n d : ℕ) [NeZero n] :
    StrictMonoOn (coupling n d) (Set.Ici 0) := by
  intro x hx y _ hxy
  rw [coupling_sum,coupling_sum]
  apply div_lt_div_of_pos_right _ (volume_pos n d)
  refine sum_lt_sum_of_nonempty univ_nonempty fun m _ => ?_
  rw [kernel,kernel,← div_eq_mul_inv,← div_eq_mul_inv,
    div_lt_div_iff₀ (denominator_pos m x) (denominator_pos m y)]
  have hx' : 0 ≤ x := hx
  nlinarith [sq_lt_sq' (by linarith : -y < x) hxy]

/-- The derivative of the rate can be read from the same normalization
used for the ground profile. -/
theorem coupling_deriv (n d : ℕ) [NeZero n] (y : ℝ) :
    HasDerivAt (coupling n d) (2*y*(lengthScale n d y)^2/(n:ℝ)^d) y := by
  rw [lengthScale_sq,mul_sum,show coupling n d = fun t =>
    (∑ m : V n d, t^2 * kernel m t) / (n:ℝ)^d by funext t;exact coupling_sum n d t]
  apply HasDerivAt.div_const
  refine HasDerivAt.fun_sum fun m _ => ?_
  convert ((hasDerivAt_id' y).fun_pow 2).mul (kernel_deriv m y) using 1
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  rw [logSlope]
  linear_combination 2*y*kernel m y * (kernel_identity m y)

/-- The physical coupling has slope at most twice the parameter. -/
theorem coupling_slope_le (n d : ℕ) [NeZero n] (hy : 0 ≤ y) :
    2*y*(lengthScale n d y)^2/(n:ℝ)^d ≤ 2*y := by
  rw [div_le_iff₀ (volume_pos n d),lengthScale_sq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := sum_le_sum (s:=univ) fun (m : V n d) _ =>
    pow_le_one₀ (n:=2) (kernel_range m y).1.le (kernel_range m y).2
  simpa only [sum_const,card_univ,volume,nsmul_eq_mul,mul_one,Nat.cast_pow] using h

end Qatlib.Papers.SpatialSearch03.MainResults.Sweep
