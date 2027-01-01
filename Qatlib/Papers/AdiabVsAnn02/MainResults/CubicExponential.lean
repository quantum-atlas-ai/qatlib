/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.CubicLowerGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two-sided exponential scale of the cubic minimum gap

The physical matrix in Section 4 has a minimum gap squeezed between
two exponentials with linear exponents for each fixed integer q ≥ 3.
The constants have slack and do not specify a common limiting rate
or the instanton action of Eqs. (25) and (26).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling

open Real Filter
open scoped Topology
variable {q n : ℕ}

/-- Two-sided estimates for the actual finite minimum. -/
theorem finite_sandwich (hq : 3 ≤ q) (hn : 10000 ≤ n) :
    exp (-(n:ℝ)*log (lowerBase q)) ≤ symGap q n ∧
      symGap q n ≤ 4*(n:ℝ)^3*exp (-(n:ℝ)/4080051) :=
  ⟨exponential_lower hq (by omega),exponential_bound hq hn⟩

private theorem eventually_small :
    ∀ᶠ n : ℕ in atTop, 4*(n:ℝ)^3*exp (-(n:ℝ)/8160102) ≤ 1 := by
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 3
    (exp_pos (-1/8160102)).le (exp_lt_one_iff.mpr (by norm_num))).const_mul 4
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
  change 4*((n:ℝ)^3*exp (-1/8160102)^n) < 1 at hn
  rw [← exp_nat_mul,show (n:ℝ)*(-1/8160102) = -(n:ℝ)/8160102 by ring,
    ← mul_assoc] at hn
  exact hn.le

/-- For every fixed q ≥ 3 the minimum lies between exponentials
with strictly positive decay constants independent of n. -/
theorem two_sided_exponential (hq : 3 ≤ q) :
    ∀ᶠ n : ℕ in atTop, exp (-(n:ℝ)*log (lowerBase q)) ≤ symGap q n ∧
      symGap q n ≤ exp (-(n:ℝ)/8160102) := by
  filter_upwards [eventually_ge_atTop 10000,eventually_small] with n hn hp
  obtain ⟨hl,hu⟩ := finite_sandwich hq hn
  refine ⟨hl,hu.trans ?_⟩
  rw [show -(n:ℝ)/4080051 = -(n:ℝ)/8160102 + -(n:ℝ)/8160102 by ring,exp_add,← mul_assoc]
  exact mul_le_of_le_one_left (exp_pos _).le hp

/-- The negative log of the finite ordered minimum divided by n is
eventually bounded away from zero and infinity at every fixed q ≥ 3. -/
theorem interval_for_rate (hq : 3 ≤ q) :
    ∀ᶠ n : ℕ in atTop, -log (symGap q n) / n ∈ Set.Icc (1/8160102:ℝ) (log (lowerBase q)) := by
  filter_upwards [eventually_ge_atTop 4,two_sided_exponential hq] with n hn h
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hg := symmetric_positive hq (by omega : 3 ≤ n)
  have hl := log_le_log (exp_pos _) h.1
  have hu := log_le_log hg h.2
  rw [log_exp] at hl hu
  exact ⟨(le_div_iff₀ hp).mpr (by linarith only [hu]),
    (div_le_iff₀ hp).mpr (by linarith only [hl])⟩

end Qatlib.Papers.AdiabVsAnn02.MainResults.Tunneling
