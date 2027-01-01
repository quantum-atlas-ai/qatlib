/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.LowSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A common inverse-square lattice estimate in the subcritical dimensions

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


variable [NeZero d] {r : ℕ}

/-- The squared reciprocal tails, after division by n⁴, go to zero
uniformly in the side length in dimensions one, two and three. -/
theorem low_tail (hd : d ≤ 3) (hr : r < n) :
    ∑ m ∈ farModes n d r, (energy m)⁻¹ ^ 2 ≤
      (n:ℝ)^4/256 * (217 / ((r:ℝ)+1)) := by
  have h (m : V n d) (hm : m ∈ farModes n d r) :
      (energy m)⁻¹ ^ 2 ≤ (n:ℝ)^4/256 * gfour (maxNorm n m) := by
    have hp := (mem_filter.mp hm).1
    have hl := inv_dispersion_le (NeZero.pos n) (mem_erase.mp hp).1
    refine (pow_le_pow_left₀ (inv_nonneg.mpr (rest_pos hp).le) hl 2).trans_eq ?_
    have hu : 0 < (maxNorm n m : ℝ) :=
      Nat.cast_pos.mpr (maxNorm_pos_of_ne_zero (mem_erase.mp hp).1)
    rw [gfour]
    field_simp
    ring
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (low_layers hd hr) (by positivity)

/-- The finite-size estimate S₂,d ≤ (217/256) n^(4−d) for d ≤ 3. -/
theorem low_second (hd : d ≤ 3) :
    latSum2 n d ≤ (217/256) * (n:ℝ)^(4-d) := by
  have hu : farModes n d 0 = rest n d := by
    unfold farModes
    exact filter_true_of_mem (fun m hm =>
      not_le.mpr (maxNorm_pos_of_ne_zero (mem_erase.mp hm).1))
  have hh := low_tail (n:=n) hd (NeZero.pos n)
  rw [hu,second_sum,Nat.cast_zero,zero_add,div_one] at hh
  apply le_of_mul_le_mul_left _ (volume_pos n d)
  rw [mul_left_comm _ (217/256 : ℝ),← pow_add, Nat.add_sub_of_le (by omega : d ≤ 4)]
  linarith

/-- In dimension three the squared reciprocal moment grows at most
linearly in the side length. -/
theorem third_square_bound (n : ℕ) [NeZero n] : latSum2 n 3 ≤ (217/256)*(n:ℝ) := by
  simpa using low_second (n:=n) (by decide : 3 ≤ 3)

/-- In dimension two the squared reciprocal moment is at most linear in
the number of sites. -/
theorem second_square_bound (n : ℕ) [NeZero n] : latSum2 n 2 ≤ (217/256)*(n:ℝ)^2 :=
  low_second (n:=n) (by decide : 2 ≤ 3)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
