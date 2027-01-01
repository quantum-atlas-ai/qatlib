/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOAOrig14.MainResults.Hamming.Cost
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# An explicit minimizing phase for the finite symmetric cost

Center the exact phase difference at the mean spectator weight m/2.
This uses a real center for both parities, so no integrality of m/2
is necessary. Bound the residual by the squared spin imbalance.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.QAOAOrig14.MainResults.Hamming

open Real

/-- Cost angle for m spectator sites, with the full cubic cost (13)
in the diagonal unitary exp(−iγC). -/
def angle (m : ℝ) := 4 * π / (m * (m + 6))

/-- The exact finite-size phase residual after centering. -/
theorem centered {m : ℝ} (hm : 0 < m) (w : ℝ) :
    angle m * increment m w + π/2 =
      π * (m-2*w) * (6*(m-1)+7*(m-2*w)) / (2*m*(m+6)) := by
  unfold angle increment
  field_simp
  ring

private theorem trig_bound (u : ℝ) :
    (1 + sin u)/2 ≤ (u + π/2)^2/4 := by
  have he := cos_two_mul_eq_one_sub ((u + π/2)/2)
  rw [show 2 * ((u + π/2)/2) = u + π/2 by ring,cos_add_pi_div_two] at he
  linarith only [he, sin_sq_le_sq (x := (u + π/2)/2)]

/-- Pointwise upper bound for the one-site probability integrand. -/
theorem residual_bound {m w : ℝ} (hm : 1 ≤ m) (hw : 0 ≤ w) (hle : w ≤ m) :
    (1 + sin (angle m * increment m w))/2 ≤
      (169 * π^2 / (16 * (m+6)^2)) * (m-2*w)^2 := by
  have hp : 0 < m := by linarith
  have ha : (6*(m-1)+7*(m-2*w))^2 ≤ (13*m)^2 := by
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (show 0 ≤ 13*m by positivity)]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  apply (trig_bound _).trans
  rw [centered hp,div_pow,mul_pow]
  calc
    _ ≤ ((π * (m-2*w))^2 * (13*m)^2 / (2*m*(m+6))^2) / 4 := by
      exact div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha (sq_nonneg _)) (sq_nonneg _))
        (by norm_num)
    _ = _ := by field_simp; ring

end Qatlib.Papers.QAOAOrig14.MainResults.Hamming
