/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SwitchAdiab12.MainResults.RetainedTerms
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# Uniform small-gap bound at the integer minimum

We compare the minimizing lattice point in [ElgartHagedorn2012SwitchAdiab,
(IV.2)] with the trial order floor(−log g). This accounts for rounding
before estimating the exponential. The final error function depends on
the gap and the two uniform Gevrey parameters alone.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.SwitchAdiab12.MainResults.Truncation

open Majorant Weights

open Real Filter
open scoped Topology

/-- A uniform error envelope for the small-gap regime. With L equal to −log g,
its two contributions are 1/L and ρ(4L)^(2α) exp(2−L). -/
def error (α ρ g : ℝ) : ℝ :=
  1 / (-log g) + ρ * (4 * (-log g)) ^ (2 * α) * exp (2 - (-log g))

variable {α ρ g τ : ℝ}

private theorem exp_ratio : (1 : ℝ) / 9 ≤ exp (-2) := by
  have ht : exp 2 ≤ 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    nlinarith [exp_one_lt_three, exp_pos 1]
  rw [exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (exp_pos _) ht

/-- The comparison at the optimal order is bounded by testing the integer
floor of −log g. The exponent 2−L accounts for the entire rounding loss. -/
theorem comparison_le (hα : 1 ≤ α) (hρ : 0 < ρ) (hg : 0 < g) (hτ : 0 < τ)
    (hL : 1 ≤ -log g) (h : threshold α ρ * (g⁻¹) ^ 2 * (-log g) ^ (6 * α) ≤ τ) :
    comparison α ρ g τ (optimal α ρ g τ) ≤
      ρ * (4 * (-log g)) ^ (2 * α) * exp (2 - (-log g)) := by
  let L := -log g
  let N := ⌊L⌋₊
  have hp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hn : 1 ≤ N := (Nat.one_le_floor_iff L).mpr hL
  have hx : index N ≤ 4 * L := by
    have h₁ : (N : ℝ) ≤ L := Nat.floor_le hp.le
    unfold index
    linarith [show 1 ≤ L from hL]
  have hr := (ratio_mono (show 0 ≤ α by linarith) hρ hg hτ
    (index_pos N).le hx).trans ((threshold_ratio hg hτ hp.le h).trans exp_ratio)
  have hi : g⁻¹ = exp L := by rw [show L = -log g from rfl, exp_neg, exp_log hg]
  have hf : L + (N : ℝ) * (-2) ≤ 2 - L := by
    linarith [show L < (N : ℝ) + 1 from Nat.lt_floor_add_one L]
  calc
    _ ≤ comparison α ρ g τ N := minimizes (by linarith) hρ hg hτ N hn
    _ ≤ ρ / g * (4 * L) ^ (2 * α) * exp (-2) ^ N := by
      have hh := index_pos N
      have ht := ratio_pos α hρ hg hτ hh
      unfold comparison
      gcongr
    _ = ρ * (4 * L) ^ (2 * α) * exp (L + (N : ℝ) * (-2)) := by
      rw [div_eq_mul_inv, hi, exp_add, exp_nat_mul]
      ring
    _ ≤ ρ * (4 * L) ^ (2 * α) * exp (2 - L) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr hf) (by positivity)

/-- The scalar envelope tends to zero as positive gaps tend to zero for
every fixed exponent α and radius ρ. -/
theorem error_tendsto (α ρ : ℝ) : Tendsto (error α ρ) (𝓝[>] 0) (𝓝 0) := by
  have hl : Tendsto (fun g : ℝ => -log g) (𝓝[>] 0) atTop :=
    tendsto_neg_atTop_iff.mpr tendsto_log_nhdsGT_zero
  have hr := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * α) 1 zero_lt_one).comp hl
  have ht := hl.inv_tendsto_atTop.add
    (hr.const_mul (ρ * (4 : ℝ) ^ (2 * α) * exp 2))
  rw [mul_zero, add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hl.eventually (eventually_ge_atTop (0 : ℝ))] with g hg
  change (-log g)⁻¹ + ρ * (4 : ℝ) ^ (2 * α) * exp 2 *
    ((-log g) ^ (2 * α) * exp (-1 * (-log g))) = error α ρ g
  rw [error, Real.mul_rpow (by norm_num) hg, sub_eq_add_neg, exp_add, neg_one_mul, one_div]
  ring

end Qatlib.Papers.SwitchAdiab12.MainResults.Truncation
