/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Low
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Transfer between the weighted square sum and the centered energy
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Finset Coherent Real

variable {n j : ℕ} {d s : ℝ}

namespace Frame
variable (F : Frame d s) {M : ℝ}

/-- Error factor when the local mixed term is compared at scale M. -/
def errorScale (d M : ℝ) := (M*(3*budget d))^2 + M*(4*budget d)

/-- The comparison factor is nonnegative. -/
theorem errorScale_nonneg (hd : 1 < d) (hM : 0 ≤ M) : 0 ≤ errorScale d M := by
  have h := budget_pos hd
  unfold errorScale
  positivity

/-- A local square bound trading the mixed term for root-excited mass. -/
theorem local_error (hM : 0 ≤ M) (x y : ℝ) :
    |M*F.err x y| ≤ x^2 + errorScale d M*y^2 := by
  have h₀ := budget_pos F.strong
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) F.errorX_bound 2
  rw [sq_abs] at h₁
  have h₂ := mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ M^2*y^2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right F.errorY_bound (sq_nonneg y)) hM
  have h₄ : |M*(F.errorX*x*y)| ≤ x^2+(M*(3*budget d))^2*y^2 := by
    apply abs_le.mpr
    constructor
    · linarith only [h₂,sq_nonneg (x+M*F.errorX*y),sq_nonneg x,
        sq_nonneg (M*F.errorX*y)]
    · linarith only [h₂,sq_nonneg (x-M*F.errorX*y),sq_nonneg x,
        sq_nonneg (M*F.errorX*y)]
  unfold err errorScale
  rw [mul_add]
  apply (abs_add_le _ _).trans
  rw [abs_mul M (F.errorY*y^2),abs_of_nonneg hM,abs_mul F.errorY,
    abs_of_nonneg (sq_nonneg y)]
  linarith only [h₃,h₄]

/-- The finite error comparison remains homogeneous in the input vector. -/
theorem transfer (hM : 0 ≤ M) (n : ℕ) (x y : ℕ → ℝ) :
    |M*(F.price n x y-F.shifted n x y)| ≤
      mass n x + errorScale d M*mass n y := by
  rw [F.price_eq,add_sub_cancel_left,mul_sum,mass,mass,mul_sum,← sum_add_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => F.local_error hM _ _)

/-- For low-energy vectors the discrepancy can be made arbitrarily
small relative to the squared norm by increasing n(1−s). -/
theorem transfer_low (hM : 0 ≤ M) {x y : ℕ → ℝ}
    (he : F.energy n x y ≤ normSq n x y)
    (hn : 4*budget d^2*errorScale d M ≤ (n:ℝ)*(1-s)) :
    |M*(F.price n x y-F.shifted n x y)| ≤ 2*normSq n x y := by
  have h₁ := (mul_le_mul_of_nonneg_right hn (mass_nonneg n y)).trans (F.low he)
  have hp := budget_pos F.strong
  have h₂ : errorScale d M*mass n y ≤ normSq n x y := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*budget d^2 by positivity)
    rw [← mul_assoc]
    exact h₁
  have h₃ : mass n x ≤ normSq n x y := le_add_of_nonneg_right (mass_nonneg n y)
  exact (F.transfer hM n x y).trans (by linarith only [h₂,h₃])

end Frame

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
