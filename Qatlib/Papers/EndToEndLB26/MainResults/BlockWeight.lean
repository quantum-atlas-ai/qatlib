/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Physical-sector weight in an exact tensor lift

[JenningsEtAl2026], Sec. IV D, Eqs. (33)–(34). At preparation the squared norm
of each successive exact tensor power is multiplied by the squared norm of the
one-particle input. An evolved truncated state need not retain these weights.
[Source](https://arxiv.org/abs/2512.03758v2).
-/

@[expose] public section

noncomputable section
namespace Qatlib.Papers.EndToEndLB26.MainResults

/-- Summing squared pair amplitudes gives the square of the one-block mass,
directly in the position/channel basis. -/
theorem tensor_square_mass {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∑ i, ∑ j, (f i * f j)^2) = (∑ i, (f i)^2)^2 := by
  simp_rw [mul_pow, ← Finset.mul_sum]
  rw [← Finset.sum_mul, pow_two]

/-- Born weight of the physical sector for a first and second tensor block,
expressed in terms of the squared norm of the original population. -/
theorem physical_sector_fraction (r : ℝ) (hr : 0 < r) :
    r / (r + r^2) = 1 / (1+r) := by
  have h : r+r^2 ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg hr (sq_nonneg _))
  have h' : 1+r ≠ 0 := ne_of_gt (add_pos zero_lt_one hr)
  field_simp

/-- Norm squared of the lift through degree n after dividing out the nonzero
first-block norm squared; r is the squared norm of the population vector. -/
def relativeWeight (r : ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, r^k

/-- The highest retained block alone gives this lower bound on the denominator
of the first-sector success probability. -/
theorem top_block_le_weight (r : ℝ) (hr : 0 ≤ r) (k : ℕ) :
    r^k ≤ relativeWeight r (k+1) := by
  unfold relativeWeight
  rw [Finset.sum_range_succ]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => pow_nonneg hr i)

/-- The probability of the first block of a nonzero second-order lift has
denominator one plus the squared norm of the input. -/
theorem second_order_weight (r : ℝ) : relativeWeight r 2 = 1 + r := by
  simp [relativeWeight, Finset.sum_range_succ]

end Qatlib.Papers.EndToEndLB26.MainResults
