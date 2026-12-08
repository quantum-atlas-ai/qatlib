/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# Relative errors for the modified dispersion law

[YepezCovariant2011], Eqs. (24a)–(24b), Fig. 1 and Sec. V. With
x=2πℓ/λ, the momentum relative to its continuum value is sin(x)/x,
and the signed mass relative to its reference mass is cos(x).
-/

@[expose] public section

namespace Qatlib.Papers.YepezCovariant

/-- The modified momentum and mass ratios deviate quadratically from
one at positive dimensionless wavenumber. -/
theorem relative_dispersion {x : ℝ} (hx : 0 < x) :
    |1 - Real.sin x / x| ≤ x ^ 2 / 6 ∧ |1 - Real.cos x| ≤ x ^ 2 / 2 := by
  have hs := Real.sin_le hx.le
  have hl := Real.sin_ge_sub_cube hx.le
  constructor
  · rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_one hx).mpr hs))]
    apply (sub_le_comm.mp ?_)
    rw [le_div_iff₀ hx]
    nlinarith
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one x))]
    linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

/-- A wavelength of at least twenty cell lengths gives explicit error
bounds for both normalized observables plotted in Fig. 1. -/
theorem twenty_cell_errors {ℓ wavelength : ℝ} (hℓ : 0 < ℓ) (hw : 20 * ℓ ≤ wavelength) :
    let x := 2 * Real.pi * ℓ / wavelength
    |1 - Real.sin x / x| ≤ Real.pi ^ 2 / 600 ∧ |1 - Real.cos x| ≤ Real.pi ^ 2 / 200 := by
  have hwp : 0 < wavelength := by linarith
  let x := 2 * Real.pi * ℓ / wavelength
  have hx : 0 < x := by dsimp [x]; positivity
  have hc : x ≤ Real.pi / 10 := by
    apply (div_le_iff₀ hwp).mpr
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hw)]
  have he := relative_dispersion hx
  have hp := pow_le_pow_left₀ hx.le hc 2
  exact ⟨he.1.trans (by nlinarith), he.2.trans (by nlinarith)⟩

end Qatlib.Papers.YepezCovariant
