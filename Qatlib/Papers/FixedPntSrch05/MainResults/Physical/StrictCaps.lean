/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.RoundedCaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Replacing weak ceilings when the inequality is strict

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Real Qatlib.Papers.QuantumSearch05.MainResults
variable {q m n : ℕ} {ε d x : ℝ}

namespace Budget

/-- Least odd-exponent budget for a strict target at demand ≥1. -/
def nextAny (x : ℝ) := ⌊(x-1)/2⌋₊ + 1

/-- Least number of classical tests for a strict target at demand ≥1. -/
def nextClassical (x : ℝ) := ⌊x-1⌋₊ + 1

/-- Least recursive depth for a strict target at demand ≥1. -/
def nextDepth (x : ℝ) := ⌊logb 3 x⌋₊ + 1

/-- Necessity and sufficiency for the strict odd exponent. -/
theorem first_strict (hx : 1 ≤ x) (q : ℕ) :
    nextAny x ≤ q ↔ x < ((2*q+1:ℕ):ℝ) := by
  rw [nextAny,Nat.add_one_le_iff,Nat.floor_lt (by linarith : 0 ≤ (x-1)/2)]
  push_cast
  constructor <;> intro h <;> linarith

/-- Necessity and sufficiency for independent sampling. -/
theorem first_strict_classical (hx : 1 ≤ x) (q : ℕ) :
    nextClassical x ≤ q ↔ x < ((q+1:ℕ):ℝ) := by
  rw [nextClassical,Nat.add_one_le_iff,Nat.floor_lt (sub_nonneg.mpr hx),
    Nat.cast_add,Nat.cast_one,sub_lt_iff_lt_add]

/-- Necessity and sufficiency for powers of three. -/
theorem first_strict_depth (hx : 1 ≤ x) (m : ℕ) :
    nextDepth x ≤ m ↔ x < ((3^m:ℕ):ℝ) := by
  have hp := zero_lt_one.trans_le hx
  have hh : 0 ≤ logb 3 x := by
    rw [Real.logb]
    exact div_nonneg (log_nonneg hx) (log_nonneg (by norm_num))
  rw [nextDepth,Nat.add_one_le_iff,Nat.floor_lt hh,
    logb_lt_iff_lt_rpow (by norm_num) hp,Real.rpow_natCast]
  norm_cast

/-- Exact strict budget conditions for the v1 wording. -/
theorem strict_criteria (he : 0 < ε) (hu : ε < 1) (hd : 0 < d) (hd' : d ≤ ε)
    (q m : ℕ) :
    let x := demand ε d
    (ε^(2*q+1) < d ↔ nextAny x ≤ q) ∧ (ε^(q+1) < d ↔ nextClassical x ≤ q) ∧
      (ε^(3^m) < d ↔ nextDepth x ≤ m) := by
  have hx : 1 ≤ demand ε d := by
    rw [demand,le_div_iff_of_neg (log_neg he hu),one_mul]
    exact log_le_log hd hd'
  simp only [strict he hu hd,first_strict hx,first_strict_classical hx,first_strict_depth hx,and_self]

/-- At strictly smaller initial error no queries are needed with either
threshold convention if the zero budget is permitted. -/
theorem zero_budget (h : ε < d) :
    ε^(2*0+1:ℕ) < d ∧ ε^(0+1:ℕ) < d ∧ ε^(3^0:ℕ) < d := by
  simpa using h

/-- When the tolerance is zero, no nonzero initial error can meet it by
any of the stated finite powers. -/
theorem unreachable (h : 0 < ε) (m : ℕ) : ¬ ε^m ≤ 0 := (pow_pos h m).not_ge

end Budget

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
