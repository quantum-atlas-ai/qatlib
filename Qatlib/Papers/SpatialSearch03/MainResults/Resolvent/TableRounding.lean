/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SpatialSearch03.MainResults.Resolvent.TableBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Validated rounding tests for the first two angular integrals

The reference is [ChildsGoldstone2004], [arXiv:quant-ph/0306054v2](https://arxiv.org/abs/quant-ph/0306054v2).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.SpatialSearch03.MainResults.Resolvent

open Finset ThetaSums Filter Real
open scoped Topology

variable {d n r p : ℕ}

/-- A successful first-moment calculation certifies the indicated
last-place rounding interval for the continuum first moment. -/
theorem first_table_test {k a b : ℕ} (hd : 3 ≤ d) (hk : 0 < k) (hb : 0 < b)
    (h : tableTest d 0 1 k a b) :
    |continuum d - (a:ℝ)/b| < 1/(2*(b:ℝ)) := by
  apply tableTest_sound (Or.inl rfl) hd _ hk hb h
  unfold weightedReturn
  simpa using first_return_sum hd

/-- A successful second-moment calculation certifies the indicated
last-place rounding interval for the continuum second moment. -/
theorem second_table_test {k a b : ℕ} (hd : 5 ≤ d) (hk : 0 < k) (hb : 0 < b)
    (h : tableTest d 2 2 k a b) :
    |continuumSecond d - (a:ℝ)/b| < 1/(2*(b:ℝ)) := by
  apply tableTest_sound (Or.inr rfl) hd _ hk hb h
  unfold weightedReturn
  simpa using second_return_sum hd

/-- Check arbitrary lower and upper decimal endpoints instead of a proposed
rounding, for a value whose printed interval has been excluded. -/
theorem second_table_range {k a b c : ℕ} (hd : 5 ≤ d) (hk : 0 < k) (hb : 0 < b)
    (h₁ : a * tableDenominator d 2 2 k + b * correctionCount d 2 k <
      b*(tableCeiling d 2 k + currentCount d 2 k))
    (h₂ : b * tableCeiling d 2 k < c*tableDenominator d 2 2 k) :
    (a:ℝ)/b < continuumSecond d ∧ continuumSecond d < (c:ℝ)/b := by
  have hs : HasSum (weightedReturn d 2) ((2*(d:ℝ))^2*continuumSecond d) := by
    unfold weightedReturn
    simpa using second_return_sum hd
  obtain ⟨ha,hu⟩ := table_interval (Or.inr rfl) hd hs hk
  have hl := Nat.cast_lt (α:=ℝ) |>.mpr h₁
  have hr := Nat.cast_lt (α:=ℝ) |>.mpr h₂
  push_cast at hl hr
  have hd' : 2+2 < d := hd
  have h : 0 < (tableDenominator d 2 2 k : ℝ) := Nat.cast_pos.mpr (tableDenominator_pos hd' 2 k)
  have hb' : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
  rw [div_lt_iff₀ hb',lt_div_iff₀ hb']
  constructor
  · apply lt_of_mul_lt_mul_left _ h.le
    linarith only [hl,mul_le_mul_of_nonneg_left ha hb'.le]
  · apply lt_of_mul_lt_mul_left _ h.le
    linarith only [hr,mul_le_mul_of_nonneg_left hu hb'.le]

end Qatlib.Papers.SpatialSearch03.MainResults.Resolvent
