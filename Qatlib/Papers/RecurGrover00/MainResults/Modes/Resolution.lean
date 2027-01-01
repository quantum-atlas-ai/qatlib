/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Modes.Generic

@[expose] public section

/-!
# Both branches of the spectral expansion in Eqs. (3.32)–(3.39)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Modes

/-- Recover the unmarked mean, including both eigenvector ratios of (3.31). -/
theorem second_coordinate {a b c d p m : ℂ} (x y : ℕ → ℂ)
    (hs : ∀ t, x (t+1) = a * x t + b * y t ∧ y (t+1) = c * x t + d * y t)
    (ht : a+d = p+m) (hd : a*d - b*c = p*m) (h : m-p ≠ 0) (hb : b ≠ 0) (t : ℕ) :
    y t = (p-a)/b * coefficient a b p m (x 0) (y 0) m * p^t -
      (m-a)/b * coefficient a b p m (x 0) (y 0) p * m^t := by
  have hy : b * y t = x (t+1) - a * x t := by rw [(hs t).1]; ring
  apply mul_left_cancel₀ hb
  rw [hy,solve x y hs ht hd h (t+1), solve x y hs ht hd h t, pow_succ, pow_succ]
  generalize coefficient a b p m (x 0) (y 0) m = r
  generalize coefficient a b p m (x 0) (y 0) p = s
  field_simp
  ring

/-- The eigenvector columns are independent, so the two projected
expressions supply a basis for all initial amplitudes. -/
theorem independent {a b p m : ℂ} (h : m-p ≠ 0) (hb : b ≠ 0) :
    (m-a)/b - (p-a)/b ≠ 0 := by
  rw [← sub_div, sub_sub_sub_cancel_right]
  exact div_ne_zero h hb

/-- For both roots the second row of the eigenvector matrix is the
coordinate ratio obtained from the first row. -/
theorem columns {a b c d p m : ℂ}
    (ht : a+d = p+m) (hd : a*d - b*c = p*m) (hb : b ≠ 0) :
    ∀ r ∈ ({p,m} : Set ℂ), a + b * ((r-a)/b) = r ∧ c + d * ((r-a)/b) = r * ((r-a)/b) := by
  intro r hr
  apply eigenvector hb
  rw [ht,hd]
  rcases hr with he|he
  · rw [he]; ring
  · have : r = m := he
    rw [this]
    ring

end Qatlib.Papers.RecurGrover00.MainResults.Modes
