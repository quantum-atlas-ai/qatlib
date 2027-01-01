/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.ReturnGapBound
public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.ReturnSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A decreasing upper bound for both positive series

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

/-- Weight one for the first inverse moment, or 2k+1 for the second. -/
def weightedReturn (d w k : ℕ) := ((w:ℝ)*k+1) * returnMoment d k

/-- The gap above the threshold for the integral under consideration. -/
def dimensionGap (d w : ℕ) := (d:ℝ) - (2+w)

/-- The upper estimate includes the partial sum and a single endpoint term.
Its target is the full series multiplied by the dimension gap. -/
def returnUpper (d w k : ℕ) :=
  dimensionGap d w * (∑ j ∈ range (k+1), weightedReturn d w j) +
    (2*(k:ℝ)+w+1)*weightedReturn d w k

/-- The weighted summands in both series are nonnegative. -/
theorem weightedReturn_nonneg (d w k : ℕ) : 0 ≤ weightedReturn d w k :=
  mul_nonneg (by positivity) (returnMoment_nonneg d k)

/-- Increasing the truncation order subtracts exactly the next weight
times the variance deficit. -/
theorem returnUpper_step (d k : ℕ) {w : ℕ} (hw : w = 0 ∨ w = 2) :
    returnUpper d w k - returnUpper d w (k+1) =
      ((w:ℝ)*(k+1)+1) * returnGap d k := by
  unfold returnUpper
  rw [sum_range_succ _ (k+1)]
  rcases hw with rfl|rfl <;>
    simp only [dimensionGap,weightedReturn,returnGap,Nat.cast_zero,Nat.cast_add,
      Nat.cast_one,Nat.cast_ofNat] <;> ring

/-- The upper estimates decrease with the truncation degree. -/
theorem returnUpper_antitone (d : ℕ) [NeZero d] {w : ℕ} (hw : w = 0 ∨ w = 2) :
    Antitone (returnUpper d w) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [← sub_nonneg,returnUpper_step _ _ hw]
  exact mul_nonneg (by positivity) (returnGap_nonneg d k)

/-- A retained partial sum is already bounded by the upper estimate at
any earlier step. Passing to the integral requires no estimate of decay
of the individual return probabilities. -/
theorem returnUpper_bound [NeZero d] {w : ℕ} {s : ℝ} (hw : w = 0 ∨ w = 2)
    (hs : HasSum (weightedReturn d w) s) (k : ℕ) :
    dimensionGap d w * s ≤ returnUpper d w k := by
  have ht := (hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul (dimensionGap d w)
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop k] with j hj
  exact (le_add_of_nonneg_right (mul_nonneg (by positivity : (0:ℝ) ≤ 2*j+w+1)
    (weightedReturn_nonneg d w j))).trans (returnUpper_antitone d hw hj)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
