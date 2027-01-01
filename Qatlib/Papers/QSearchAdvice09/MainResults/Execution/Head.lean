/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Shallow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A matching contribution from every rank through the cutoff

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Finset Filter Asymptotics
namespace Prior
open Strategy.Unknown
variable {k : ℝ} {m n : ℕ}

theorem full_head (hk : k < -1) (hn : 1 ≤ n) :
    (n:ℝ)^(-(1/k)) ≤ 2 * (cutoff k n : ℝ) := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 ≤ -(1/k) := neg_nonneg.mpr
    (div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith))
  have hm : 1 ≤ cutoff k n := Nat.le_floor (by simpa using Real.one_le_rpow h ha)
  have hf : (1:ℝ) ≤ cutoff k n := by exact_mod_cast hm
  linarith only [hf,(cutoff_bounds hk hn).2.1]

/-- Every rank through the cutoff has unnormalized mass at least 1/n. -/
theorem head_mass (hk : k < -1) (hn : 1 ≤ n) (i : ℕ) (hi : i < cutoff k n) :
    1/(n:ℝ) ≤ ((i:ℝ)+1)^k := by
  have hk0 : k ≠ 0 := by linarith
  have hi' : (i:ℝ)+1 ≤ (cutoff k n:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
  have hc : (cutoff k n:ℝ) ≤ (n:ℝ)^(-(1/k)) := Nat.floor_le (by positivity)
  have h := Real.rpow_le_rpow_of_nonpos (by positivity) (hi'.trans hc)
    (by linarith : k ≤ 0)
  rw [← Real.rpow_mul (by positivity),show -(1/k)*k = -(1:ℝ) by field_simp,
    Real.rpow_neg (by positivity),Real.rpow_one] at h
  simpa only [one_div] using h

theorem mass_one (hk : k < 0) (hn : 1 ≤ n) : 1 ≤ powerLawMass k n := by
  rw [powerLawMass_eq_sumPow]
  exact one_le_sumPow_of_neg hk hn

theorem head_payment (hk : k < -1) (hn : 1 ≤ n) :
    (cutoff k n:ℝ) / Real.sqrt n ≤ 128 * powerLawMass k n * T k n := by
  have hn' : 0 < n := hn
  have hu := mass_one (by linarith : k < 0) hn
  have hs (i : ℕ) (hi : i < cutoff k n) :
      (1 / Real.sqrt n)^2 ≤ ((i:ℝ)+1)^k * powerLawMass k n := by
    rw [div_pow,one_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
    exact (head_mass hk hn i hi).trans (le_mul_of_one_le_right (by positivity) hu)
  have ht (i : ℕ) (hi : i < cutoff k n) :
      1 / Real.sqrt n ≤ ((i:ℝ)+1)^k * Real.sqrt n := by
    rw [div_le_iff₀ (by positivity),mul_assoc,← sq,Real.sq_sqrt (Nat.cast_nonneg n)]
    exact (div_le_iff₀ (by positivity)).mp (head_mass hk hn i hi)
  have he := prefix_payment hn (cutoff_bounds hk hn).1 k
    (fun _ => 1/Real.sqrt n) hs ht
  rw [sum_const,card_range,nsmul_eq_mul,mul_one_div] at he
  exact he

end Prior

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
