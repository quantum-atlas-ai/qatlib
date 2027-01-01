/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.JohnsonWalk16.MainResults.Physical.Radicals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform rational bounds for the squared coupling errors

We study the continuous-time search of [Wong2016].
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.JohnsonWalk16.MainResults.Physical

open Qatlib.Foundations.WalkReduction


namespace Basis

open Matrix BasisExact CubicSpectrum
variable {n γ lam : ℝ}

/-- The signs of the exact off-diagonal entries used below. -/
theorem signs (hn : 16 ≤ n) :
    0 ≤ full n 0 1 ∧ 0 ≤ full n 0 3 ∧ 0 ≤ -(full n 2 3) := by
  change 0 ≤ 3*Real.sqrt 2 * Real.sqrt (3*(n-3)) / Real.sqrt (n^2+2) ∧
    0 ≤ Real.sqrt (3*(n-3))*Real.sqrt (n-4)*Real.sqrt (n+4)/Real.sqrt (n^2+2) ∧
    0 ≤ -(-2*Real.sqrt 2*Real.sqrt (n-5)*Real.sqrt (n^2+2)/(Real.sqrt (n+4))^2)
  simp only [neg_mul,neg_div,neg_neg]
  constructor
  · positivity
  exact ⟨by positivity,by positivity⟩

/-- Rationalizing the small coupling leaves an error of order one over n squared. -/
theorem first_square_error (hn : 16 ≤ n) :
    |(small n)^2 - (full n 0 1)^2| ≤ 216/n^2 := by
  have hp : 0 < n := by linarith
  have hh : 6 ≤ n := by linarith
  rw [first_sq hh,(retained_sq hh).1,abs_le]
  constructor <;> field_simp <;> nlinarith only [hn,sq_nonneg (n-16)]

/-- The corrected marked coupling has squared error in the entries of order one over n. -/
theorem outer_square_error (hn : 16 ≤ n) :
    |(outer n)^2 - (full n 0 3)^2| ≤ 64/n := by
  have hp : 0 < n := by linarith
  have hh : 6 ≤ n := by linarith
  rw [outer_sq hh,(retained_sq hh).2.1,abs_le]
  constructor <;> field_simp <;> linarith only [hn,sq_nonneg (n-16),sq_nonneg n]

/-- Square comparison for the inverse square-root correction to the r', r'' term. -/
theorem cross_square_error (hn : 16 ≤ n) :
    |(cross n)^2 - (-(full n 2 3))^2| ≤ 512/n := by
  have hp : 0 < n := by linarith
  have hh : 6 ≤ n := by linarith
  rw [neg_sq,cross_sq hh,(retained_sq hh).2.2,abs_le]
  constructor <;> field_simp <;> linarith only [hn,sq_nonneg (n-16),sq_nonneg n]

/-- Omitting the weak r to r'' link costs at most six over n. -/
theorem omitted (hn : 16 ≤ n) : |full n 1 3| ≤ 6/n := by
  have hp : 0 < n := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,omitted_sq (by linarith : 6 ≤ n)]
  field_simp
  linarith only [sq_nonneg n,sq_nonneg (n^2)]

end Basis

end Qatlib.Papers.JohnsonWalk16.MainResults.Physical
