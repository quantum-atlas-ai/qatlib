/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Conjugate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact squares of the four couplings before the asymptotic expansion

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Foundations.WalkReduction


namespace Basis

open Matrix BasisExact CubicSpectrum
variable {n γ lam : ℝ}

/-- Marked-to-uniform coupling in the approximate adjacency. -/
def small (n : ℝ) := 3 * Real.sqrt 6 / Real.sqrt n

/-- The retained correction in the second coupling from the mark. -/
def outer (n : ℝ) := Real.sqrt (3*n) - 3 * Real.sqrt 3 / (2*Real.sqrt n)

/-- Positive magnitude of the r' to r'' term in Figure 7a. -/
def cross (n : ℝ) := 2 * Real.sqrt (2*n) - 13 * Real.sqrt 2 / Real.sqrt n

/-- Square of the exact small coupling. -/
theorem first_sq (hn : 6 ≤ n) : (full n 0 1)^2 = 54*(n-3)/(n^2+2) := by
  change (3*Real.sqrt 2 * Real.sqrt (3*(n-3)) / Real.sqrt (n^2+2))^2 = _
  rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by linarith),
    Real.sq_sqrt (by positivity)]
  ring

/-- Square of the exact second coupling from the mark. -/
theorem outer_sq (hn : 6 ≤ n) : (full n 0 3)^2 = 3*(n-3)*(n^2-16)/(n^2+2) := by
  change (Real.sqrt (3*(n-3))*Real.sqrt (n-4)*Real.sqrt (n+4)/Real.sqrt (n^2+2))^2 = _
  rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt (by linarith),Real.sq_sqrt (by linarith),
    Real.sq_sqrt (by linarith),Real.sq_sqrt (by positivity)]
  ring

/-- The small coupling discarded at r is nonzero, and its square is rational. -/
theorem omitted_sq (hn : 6 ≤ n) : (full n 1 3)^2 = 18*(n^2-16)/(n^2+2)^2 := by
  change (-3*Real.sqrt 2*Real.sqrt (n-4)*Real.sqrt (n+4)/(Real.sqrt (n^2+2))^2)^2 = _
  rw [Real.sq_sqrt (by positivity),div_pow,mul_pow,mul_pow,mul_pow,
    Real.sq_sqrt (by norm_num),Real.sq_sqrt (by linarith),Real.sq_sqrt (by linarith)]
  ring

/-- Square of the coupling between the other two unmarked basis columns. -/
theorem cross_sq (hn : 6 ≤ n) : (full n 2 3)^2 = 8*(n-5)*(n^2+2)/(n+4)^2 := by
  change (-2*Real.sqrt 2*Real.sqrt (n-5)*Real.sqrt (n^2+2)/(Real.sqrt (n+4))^2)^2 = _
  rw [Real.sq_sqrt (by linarith),div_pow,mul_pow,mul_pow,mul_pow,
    Real.sq_sqrt (by norm_num),Real.sq_sqrt (by linarith),Real.sq_sqrt (by positivity)]
  ring

/-- In contrast to the decoupled leading matrix, this entry does not vanish. -/
theorem not_decoupled (hn : 6 ≤ n) : full n 1 3 ≠ 0 := by
  have h : 0 < n^2-16 := by nlinarith
  have hh : 0 < (full n 1 3)^2 := by rw [omitted_sq hn]; positivity
  exact fun he => by rw [he] at hh; norm_num at hh

/-- The two large couplings admit useful forms with a single square root
in the denominator. -/
theorem factor (hn : 6 ≤ n) :
    outer n = Real.sqrt 3*(2*n-3)/(2*Real.sqrt n) ∧
    cross n = Real.sqrt 2*(2*n-13)/Real.sqrt n := by
  have hp : 0 < n := by linarith
  rw [outer,cross,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3),
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  constructor <;> field_simp <;> rw [Real.sq_sqrt hp.le]
  ring

/-- Squared magnitudes of the three terms retained in Figure 7a. -/
theorem retained_sq (hn : 6 ≤ n) :
    (small n)^2 = 54/n ∧ (outer n)^2 = 3*(2*n-3)^2/(4*n) ∧
    (cross n)^2 = 2*(2*n-13)^2/n := by
  have hp : 0 ≤ n := by linarith
  rw [small,(factor hn).1,(factor hn).2]
  simp only [div_pow,mul_pow,Real.sq_sqrt hp,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6),
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

end Basis

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
