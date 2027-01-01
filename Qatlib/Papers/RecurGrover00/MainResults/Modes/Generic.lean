/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Word.Preparation

@[expose] public section

/-!
# The two spectral coefficients and an exact solution without a matrix inverse
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Modes

/-- The coefficients (3.36) and (3.37) are the same rational function at
the two different roots, with a common denominator. -/
def coefficient (a b p m x y r : ℂ) : ℂ := ((r-a)*x - b*y)/(m-p)

/-- Each spectral root has an eigenvector with first coordinate one.
Its second coordinate is the ratio used in (3.31). -/
theorem eigenvector {a b c d r : ℂ} (hb : b ≠ 0)
    (hr : r^2 - (a+d)*r + (a*d-b*c) = 0) :
    a + b * ((r-a)/b) = r ∧ c + d * ((r-a)/b) = r * ((r-a)/b) := by
  constructor
  · rw [mul_div_cancel₀ _ hb]
    ring
  · field_simp
    linear_combination -hr

/-- Reconstruct the marked component at time zero from the two roots. -/
theorem initial_first (a b p m x y : ℂ) (h : m-p ≠ 0) :
    coefficient a b p m x y m - coefficient a b p m x y p = x := by
  unfold coefficient
  field_simp
  ring

/-- The first step is fixed by the actual input. -/
theorem initial_step (a b p m x y : ℂ) (h : m-p ≠ 0) :
    coefficient a b p m x y m * p - coefficient a b p m x y p * m = a*x + b*y := by
  unfold coefficient
  field_simp
  ring

/-- Exact solution of either coordinate in the two-mode recurrence.
This uses the determinant and trace, allowing a zero off-diagonal entry. -/
theorem solve {a b c d p m : ℂ} (x y : ℕ → ℂ)
    (hs : ∀ t, x (t+1) = a * x t + b * y t ∧ y (t+1) = c * x t + d * y t)
    (ht : a+d = p+m) (hd : a*d - b*c = p*m) (h : m-p ≠ 0) (t : ℕ) :
    x t = coefficient a b p m (x 0) (y 0) m * p^t -
      coefficient a b p m (x 0) (y 0) p * m^t := by
  induction t using Nat.twoStepInduction with
  | zero =>
    simp only [pow_zero,mul_one]
    exact (initial_first _ _ _ _ _ _ h).symm
  | one =>
    simp only [pow_one]
    exact (hs 0).1.trans (initial_step _ _ _ _ _ _ h).symm
  | more t ih it =>
    have hh : x (t+2) = (p+m) * x (t+1) - p*m*x t := by
      rw [← ht,← hd,(hs (t+1)).1,(hs t).1,(hs t).2]
      ring
    rw [hh,ih,it,pow_succ,pow_succ]
    ring

end Qatlib.Papers.RecurGrover00.MainResults.Modes
