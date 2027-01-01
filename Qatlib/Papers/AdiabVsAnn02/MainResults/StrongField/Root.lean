/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField.Compressed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two root amplitudes and the local occupation identities
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField

open Real Matrix Finset BushGap Tunneling Coherent

variable {n : ℕ} {d s : ℝ}

namespace Frame
variable (F : Frame d s)

/-- Amplitude with the root turned on in the physical convention. -/
def onRoot (x y : ℝ) := left F.Q*x + right F.Q*y

/-- Amplitude with the root off. -/
def offRoot (x y : ℝ) := right F.Q*x - left F.Q*y

private theorem root_unit_sq : left F.Q^2+right F.Q^2 = 1 := by
  obtain ⟨ha,hb⟩ := amplitudes F.root_axis
  linarith only [ha,hb]

/-- Root rotation is involutive in the first coordinate. -/
theorem on_twice (x y : ℝ) :
    F.onRoot (F.onRoot x y) (F.offRoot x y) = x := by
  unfold onRoot offRoot
  linarith only [congrArg (· * x) F.root_unit_sq]

/-- Root rotation is involutive in the second coordinate. -/
theorem off_twice (x y : ℝ) :
    F.offRoot (F.onRoot x y) (F.offRoot x y) = y := by
  unfold onRoot offRoot
  linarith only [congrArg (· * y) F.root_unit_sq]

/-- Preservation of bilinear pairings, also for neighboring layers. -/
theorem root_dot (x y a b : ℝ) :
    F.onRoot x y*F.onRoot a b + F.offRoot x y*F.offRoot a b = x*a+y*b := by
  unfold onRoot offRoot
  linarith only [congrArg (· * (x*a+y*b)) F.root_unit_sq]

/-- The contribution with the physical root on at both endpoints. -/
theorem root_on (x y a b : ℝ) :
    F.onRoot x y*F.onRoot a b =
      (1-F.Q)/2*(x*a+y*b)+F.Q*y*b+F.h/2*(x*b+a*y) := by
  unfold onRoot
  obtain ⟨ha,hb⟩ := amplitudes F.root_axis
  linarith only [congrArg (· * x * a) ha,congrArg (· * y * b) hb,
    congrArg (· * (x*b+a*y)) (left_right F.root_axis F.h_pos.le F.root_unit)]

/-- Rotated diagonal cost of the on branch. -/
theorem root_on_sq (x y : ℝ) :
    (F.onRoot x y)^2 = (1-F.Q)/2*(x^2+y^2)+F.Q*y^2+F.h*x*y := by
  linarith only [F.root_on x y x y]

/-- Rotated diagonal cost of the off branch. -/
theorem root_off_sq (x y : ℝ) :
    (F.offRoot x y)^2 = (1+F.Q)/2*(x^2+y^2)-F.Q*y^2-F.h*x*y := by
  linarith only [F.root_dot x y x y,F.root_on x y x y]

/-- The root-field Dirichlet term in the excitation coordinates. -/
theorem root_diff (x y : ℝ) :
    (F.onRoot x y-F.offRoot x y)^2 =
      (1-F.h)*(x^2+y^2)+2*F.h*y^2-2*F.Q*x*y := by
  unfold onRoot offRoot
  obtain ⟨ha,hb⟩ := amplitudes F.root_axis
  linarith only [congrArg (· * (x^2+y^2+2*x*y)) ha,
    congrArg (· * (x^2+y^2-2*x*y)) hb,
    congrArg (· * (x^2-y^2)) (left_right F.root_axis F.h_pos.le F.root_unit)]

end Frame

end Qatlib.Papers.AdiabVsAnn02.MainResults.StrongField
