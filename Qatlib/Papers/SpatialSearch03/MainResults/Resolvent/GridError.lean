/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.ResidualSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite quadrature error of the first moment at order n to the power 2−d

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset MeasureTheory TopologicalSpace Filter
open ThetaSums
open scoped ComplexConjugate Topology

variable {n d j : ℕ} [NeZero n] [NeZero d]

/-- Upper end of the size interval used to compare two successive integrals. -/
def cutoff (d j : ℕ) := 4 * (d+1) * 2^j

def budget (d : ℕ) := 1 + shellBudget d

theorem budget_ge (d : ℕ) : 1 ≤ budget d := by
  unfold budget shellBudget shellFactor
  exact le_add_of_nonneg_right (by positivity)

theorem grid_error_upper (hd : 2 ≤ d) (h : 2^j * (d+1) < n) :
    (n : ℝ)^(d-2) * (approxMean d j - latSum1 n d) ≤ 1 := by
  apply le_of_mul_le_mul_left _ (volume_pos n 2)
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hd,mul_one]
  exact approxMean_upper h

theorem grid_error_lower (hd : 2 ≤ d) (h : 2^j * (d+1) < n) (hu : n ≤ cutoff d j) :
    (n : ℝ)^(d-2) * (latSum1 n d - approxMean d j) ≤ shellBudget d := by
  have he := residue_sum (d := d) (j := j) hu
  unfold residue at he
  rw [sum_sub_distrib,mean_sum] at he
  apply le_of_mul_le_mul_left _ (volume_pos n 2)
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hd,mul_sub,approxMean_split h]
  linarith [smooth_nonneg j (point (0 : V n d))]

theorem cutoff_pos (d j : ℕ) : 0 < cutoff d j := by unfold cutoff;positivity

theorem cutoff_succ (d j : ℕ) : cutoff d (j+1) = 2 * cutoff d j := by
  unfold cutoff
  rw [pow_succ]
  ring

theorem next_le (d j : ℕ) : 2^(j+1) * (d+1) < cutoff d j := by
  unfold cutoff
  rw [pow_succ]
  linarith [show 0 < (d+1) * 2^j by positivity]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
