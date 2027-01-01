/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia.Regression
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Linear calibration of the two Figure 5 axes

Coordinates are stored in hundredths of a PDF content-stream unit.
The horizontal span 1838.5 to 4516.5 covers 6.1 through 6.8. The
vertical span 5043.9 to 7156.4 covers −3.15 through −2.8.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia

namespace Plot

/-- Horizontal log-size coordinate at the center of a diamond. -/
def abscissa (x : ℕ) := 6.1 + 7*((x:ℝ)-183850)/2678000

/-- Vertical log-gap coordinate at the center of a diamond. -/
def ordinate (y : ℕ) := -3.15 + 7*((y:ℝ)-504390)/4225000

/-- Squared error on the calibrated log-log plot. -/
def residuals (a b : ℝ) : Data → ℝ
  | [] => 0
  | (x,y)::l => (ordinate y - a * abscissa x - b)^2 + residuals a b l

/-- Affine changes of the two axes preserve linearity of the fit. -/
theorem calibration (a b : ℝ) (l : Data) :
    residuals a b l = (7/4225000:ℝ)^2 *
      loss (a*4225/2678) ((a*abscissa 0 + b - ordinate 0)*4225000/7) l := by
  induction l with
  | nil => simp [residuals,loss]
  | cons p l ih =>
    rcases p with ⟨x,y⟩
    rw [residuals,ih,loss,mul_add]
    congr 1
    simp only [abscissa,ordinate,Nat.cast_zero]
    ring

/-- The stated slope gives a least-squares line and no other slope
can yield the same minimum. -/
def BestSlope (l : Data) (a : ℝ) :=
  ∃ b : ℝ, ∀ x y : ℝ, residuals a b l ≤ residuals x y l ∧
    (residuals a b l = residuals x y l → x = a)

/-- Transfer the optimal raw regression to the physical plot coordinates. -/
theorem best {l : Data} {u v : ℝ} (h : ∀ x y : ℝ,
    poly (sums l) u v ≤ poly (sums l) x y ∧
      (poly (sums l) u v = poly (sums l) x y → x = u)) :
    BestSlope l (u*2678/4225) := by
  let a := u*2678/4225
  let b := v*7/4225000 + ordinate 0 - a*abscissa 0
  have ha : a * 4225 / 2678 = u := by unfold a;ring
  have hb : (a*abscissa 0+b-ordinate 0)*4225000/7 = v := by unfold b;ring
  change BestSlope l a
  refine ⟨b,fun x y => ?_⟩
  rw [calibration,calibration,ha,hb,reduce,reduce]
  obtain ⟨hl,he⟩ := h (x*4225/2678) ((x*abscissa 0+y-ordinate 0)*4225000/7)
  have hp : 0 < (7/4225000:ℝ)^2 := by norm_num
  refine ⟨mul_le_mul_of_nonneg_left hl hp.le,fun heq => ?_⟩
  have hx := he (mul_left_cancel₀ hp.ne' heq)
  linarith only [ha,hx]

end Plot

end Qatlib.Papers.AdiabVsAnn02.MainResults.Inertia
