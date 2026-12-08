module

import Qatlib.Papers.ThriftyShadow22.MainResults.MomentGrowth
import Mathlib.Tactic.NormNum

/-! # Consumers for the fixed-order limiting moments of thrifty Clifford shadows -/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.ThriftyShadow22.MainResults.MomentGrowth

example : limitMoment 2 = 3 := by
  norm_num [limitMoment, factors, Finset.sum_range_succ, Finset.prod_range_succ, Nat.choose]

example (c : ℝ) (hc : 0 < c) (cutoff : ℕ) :
    ∃ n : ℕ, cutoff ≤ 2*(n+1) ∧
      limitMoment (2*(n+1)) < c * (2:ℝ)^(2*(n+1)^2) :=
  no_omega_lower c hc cutoff

example : ¬ ∃ c : ℝ, 0 < c ∧ ∃ cutoff : ℕ, ∀ m : ℕ, cutoff ≤ m →
    c * (2:ℝ)^((m:ℝ)^2/2) ≤ limitMoment m :=
  not_printed_lb
