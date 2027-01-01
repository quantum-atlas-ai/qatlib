/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Head
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A logarithmic lower bound at the second critical exponent

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Finset Filter Asymptotics
namespace Prior
open Strategy.Unknown
variable {k : ℝ} {m n : ℕ}

/-- At exponent minus two, each rank through the square-root cutoff
pays at least its reciprocal after clearing normalization. -/
theorem harmonic_prefix (hn : 1 ≤ n) :
    harmSum (cutoff (-2) n) ≤ 128 * powerLawMass (-2) n * T (-2) n := by
  have hu := mass_one (by norm_num : (-2:ℝ) < 0) hn
  have he (i : ℕ) : ((i:ℝ)+1)^(-(2:ℝ)) = (1/((i:ℝ)+1))^2 := by
    rw [Real.rpow_neg (by positivity),Real.rpow_two,one_div,inv_pow]
  have hs (i : ℕ) (_ : i < cutoff (-2) n) : (1/((i:ℝ)+1))^2 ≤
      ((i:ℝ)+1)^(-(2:ℝ)) * powerLawMass (-2) n := by
    rw [he]
    exact le_mul_of_one_le_right (sq_nonneg _) hu
  have ht (i : ℕ) (hi : i < cutoff (-2) n) :
      1/((i:ℝ)+1) ≤ ((i:ℝ)+1)^(-(2:ℝ)) * Real.sqrt n := by
    have hx : (i:ℝ)+1 ≤ Real.sqrt n := by
      have hf : (i:ℝ)+1 ≤ (cutoff (-2) n:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
      have hc : (cutoff (-2) n:ℝ) ≤ (n:ℝ)^(-(1/(-2:ℝ))) := Nat.floor_le (by positivity)
      rw [show -(1/(-2:ℝ)) = 1/2 by norm_num,← Real.sqrt_eq_rpow] at hc
      exact hf.trans hc
    rw [he]
    exact le_trans (le_of_eq (show 1/((i:ℝ)+1) =
      (1/((i:ℝ)+1))^2 * ((i:ℝ)+1) by field_simp))
      (mul_le_mul_of_nonneg_left hx (sq_nonneg _))
  exact prefix_payment hn (cutoff_bounds (by norm_num : (-2:ℝ) < -1) hn).1 (-2)
    (fun i => 1/((i:ℝ)+1)) hs ht

theorem harmonic_log (hn : 1 ≤ n) :
    Real.log n ≤ 2 * harmSum (cutoff (-2) n) := by
  have hn' : 0 < n := hn
  have hc := (cutoff_bounds (by norm_num : (-2:ℝ) < -1) hn).2.1
  rw [show -(1/(-2:ℝ)) = 1/2 by norm_num,← Real.sqrt_eq_rpow] at hc
  have h := (Real.log_le_log (by positivity) hc).trans (log_succ_le_harm _)
  rw [Real.log_sqrt (Nat.cast_nonneg n)] at h
  linarith

end Prior

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
