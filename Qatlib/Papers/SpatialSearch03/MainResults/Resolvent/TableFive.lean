/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.WalkNumerator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# A strictly positive finite witness against Table I at d = 5

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

/-- The first eighty nonnegative terms already exceed the upper rounding
endpoint of the published value 0.0184 for I₂,₅. The integer comparison
uses the generating-function recurrence and is checked by the Lean kernel. -/
theorem table_five_lower : 0.01845388526 < continuumSecond 5 := by
  have hi : 1845388526 * 10^160 < 100000000000 * returnNumerator 79 5 2 80 := by
    decide +kernel
  have hr : (1845388526:ℝ) * 10^160 < 100000000000 * (returnNumerator 79 5 2 80 : ℝ) := by
    exact_mod_cast hi
  have h := second_return_sum (d:=5) (by decide)
  have hs := h.summable.sum_le_tsum (range 80)
    (fun k _ => mul_nonneg (by positivity) (returnMoment_nonneg _ _))
  rw [h.tsum_eq] at hs
  have he := returnNumerator_eq 5 2 (m:=79) (k:=79) le_rfl
  norm_num only [Nat.cast_ofNat,Nat.reduceAdd,Nat.reduceMul] at he hs
  rw [← he,div_le_iff₀ (by norm_num)] at hs
  linarith

/-- Table I misses the true second moment in dimension five by more
than half a unit in its last printed decimal place. -/
theorem table_five_rounding : 0.00005 < |continuumSecond 5 - 0.0184| := by
  exact lt_of_lt_of_le (by linarith [table_five_lower]) (le_abs_self _)

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
