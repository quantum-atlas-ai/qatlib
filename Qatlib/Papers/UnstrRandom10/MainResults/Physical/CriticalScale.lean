/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.ExponentialMoment
public import Qatlib.Papers.UnstrRandom10.MainResults.Physical.TentBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The Hamming cutoff just above the half-time point

Permuted Hamming weights, after Farhi, Goldstone, Gosset, Gutmann and Shor,
arXiv:1010.0009v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.UnstrRandom10.MainResults.Physical

open Matrix Filter Set Qatlib.Papers.UnstrRandom10.MainResults
variable {n k m : ℕ} {s t a b E : ℝ} {c u v : Bits n → ℝ}
variable {π : Equiv.Perm (Bits n)}


open scoped Topology

/-- The relative slack vanishes without restricting the integer sizes. -/
theorem fraction_limit : Tendsto fraction atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).comp tendsto_natCast_atTop_atTop

/-- The scale is strictly positive for a positive order. -/
theorem fraction_pos (hn : 0 < n) : 0 < fraction n := by
  unfold fraction
  positivity

/-- The square of the relative slack produces the square-root exponent. -/
theorem fraction_sq (hn : 0 < n) : (n:ℝ)*fraction n^2 = Real.sqrt n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold fraction
  rw [← Real.rpow_mul_natCast hp.le,Real.sqrt_eq_rpow]
  conv_lhs => lhs; rw [← Real.rpow_one (n:ℝ)]
  rw [← Real.rpow_add hp]
  norm_num

/-- The set in equation (6), before applying the permutation. -/
def basin (n : ℕ) := cheap n ((1-fraction n)/2)

/-- The actual fraction of allowed inputs, with the zero word counted. -/
theorem basin_density (hn : 0 < n) :
    density (basin n) ≤ Real.exp (-(Real.sqrt n)/2) := by
  have h := cheap_count n (fraction_pos hn).le
  rw [fraction_sq hn,mul_comm ((2:ℝ)^n)] at h
  exact (div_le_iff₀ (by positivity : 0 < (2:ℝ)^n)).mpr h

/-- Number of neighbors used to test for crowding. -/
def quota (n : ℕ) : ℕ := ⌈2*Real.sqrt n⌉₊

/-- A ceiling retains the required exponent. -/
theorem quota_lower (n : ℕ) : 2*Real.sqrt n ≤ (quota n:ℝ) := Nat.le_ceil _

/-- The rounding loses at most another square root. -/
theorem quota_upper (hn : 0 < n) : (quota n:ℝ) ≤ 3*Real.sqrt n := by
  have hu := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*Real.sqrt n)
  have hs : 1 ≤ Real.sqrt n := by
    have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
    simpa using Real.sqrt_le_sqrt hp
  unfold quota
  linarith

end Qatlib.Papers.UnstrRandom10.MainResults.Physical
