/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.LogLayer
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.Schedule
public import Qatlib.Papers.SpatialSearch03.MainResults.ThetaSums.LatticeSum2Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Logarithmic growth of the marginal second moment with both inequalities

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


theorem sum_log_box {r : ℕ} (hr : r ≤ n) :
    (n : ℝ)^4 / logFactor * Real.log r ≤
      ∑ m ∈ positiveBox n 4 r, (energy m)⁻¹ ^ 2 := by
  induction r with
  | zero =>
    rw [Nat.cast_zero,Real.log_zero,mul_zero]
    exact sum_nonneg fun _ _ => sq_nonneg _
  | succ r ih =>
    by_cases h : 0 < r
    · have hi := ih (Nat.le_of_succ_le hr)
      have he := layer_contribution hr h
      rw [layer,sum_sdiff_eq_sub (box_mono n 4 (Nat.le_succ r) hr)] at he
      rw [Nat.cast_succ]
      linarith
    · rw [Nat.eq_zero_of_not_pos h,zero_add,Nat.cast_one,Real.log_one,mul_zero]
      exact sum_nonneg fun _ _ => sq_nonneg _

/-- The marginal moment has an explicit logarithmic lower bound on every finite torus. -/
theorem log_le_latSum2 (n : ℕ) [NeZero n] :
    Real.log n / logFactor ≤ latSum2 n 4 := by
  have h := sum_log_box (n := n) le_rfl
  have h1 := h.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => sq_nonneg _))
  rw [← add_sum_erase _ _ (mem_univ 0),energy_zero,_root_.inv_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_add] at h1
  change (n : ℝ)^4 / logFactor * Real.log n ≤ ∑ m ∈ rest n 4, (energy m)⁻¹ ^ 2 at h1
  rw [← width_sq,width_sq_volume] at h1
  apply le_of_mul_le_mul_left _ (volume_pos n 4)
  exact (le_of_eq (by ring : (n : ℝ)^4 * (Real.log n / logFactor) =
    (n : ℝ)^4 / logFactor * Real.log n)).trans h1

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
