/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.QueryAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Biased query averages and the boundary cases in the later edition

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
variable {q j n k : ℕ} {ε r f d : ℝ}

namespace Cost

open Filter Topology

/-- Equation (11) of v3 without division. The parameter a is rf. -/
theorem price_identity (a : ℝ) (n : ℕ) :
    4*a*(priceAt a n - 1) = 1 - ((1-2*a)^2)^n := by
  rw [priceAt,add_sub_cancel_left,← clear_denominator]
  ring

/-- The cancelled quotient remains valid at a=1. -/
theorem price_eq {a : ℝ} (h : a ≠ 0) (n : ℕ) :
    priceAt a n = 1 + (1 - (1-2*a)^(2*n))/(4*a) := by
  rw [← sub_eq_iff_eq_add',eq_div_iff (by exact mul_ne_zero (by norm_num) h),
    mul_comm,pow_mul,price_identity]

/-- No marked amplitude means paying the full cap. -/
theorem no_target (n : ℕ) : priceAt 0 n = (n:ℝ)+1 := by
  simp [priceAt,fails,add_comm]

/-- An all-marked input always stops after exactly one query. -/
theorem all_marked (n : ℕ) : priceAt 1 n = 1 := by simp [priceAt]

/-- With a nontrivial joint target the geometric factor is a strict contraction. -/
theorem contraction {a : ℝ} (h₀ : 0 < a) (h₁ : a < 1) : (1-2*a)^2 < 1 := by
  nlinarith

/-- With no success possible the expectations diverge. -/
theorem diverges : Tendsto (priceAt 0) atTop atTop := by
  simp only [show priceAt 0 = (fun n : ℕ => (n:ℝ)+1) from funext no_target]
  exact tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
    tendsto_natCast_atTop_atTop

/-- Limit in the open range for Equation (12) of v3. -/
theorem infinite_price {a : ℝ} (h₀ : 0 < a) (h₁ : a < 1) :
    Tendsto (priceAt a) atTop (𝓝 (1+1/(4*a))) := by
  have hh := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) (contraction h₀ h₁)
  have ht := ((hh.const_sub 1).div_const (4*a)).const_add 1
  rw [show priceAt a = (fun n => 1 + (1 - (1-2*a)^(2*n))/(4*a)) from
    funext (price_eq h₀.ne')]
  simpa only [sub_zero,pow_mul] using ht

/-- Substituting a=1 into the interior limiting formula gives an incorrect
prediction although the finite formula there is exact. -/
theorem endpoint_limit :
    Tendsto (priceAt 1) atTop (𝓝 1) ∧ ¬ Tendsto (priceAt 1) atTop (𝓝 (1+1/(4*1))) := by
  have ht : Tendsto (priceAt 1) atTop (𝓝 1) := by
    rw [show priceAt 1 = fun _ => 1 from funext all_marked]
    exact tendsto_const_nhds
  exact ⟨ht,fun h => (by norm_num : (1:ℝ) ≠ 1+1/(4*1)) (tendsto_nhds_unique ht h)⟩

/-- At any positive bias the expected cost is bounded independently of
the maximum cap. -/
theorem uniform_price {a : ℝ} (ha : 0 < a) (n : ℕ) :
    priceAt a n ≤ 1+1/(4*a) := by
  rw [price_eq ha.ne',pow_mul]
  have hp : 0 ≤ ((1-2*a)^2)^n := pow_nonneg (sq_nonneg _) _
  exact add_le_add_right (div_le_div_of_nonneg_right (sub_le_self _ hp) (by positivity)) _

end Cost

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
