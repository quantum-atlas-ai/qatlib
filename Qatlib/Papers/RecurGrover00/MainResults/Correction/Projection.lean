/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Attainment.Frame

@[expose] public section

/-!
# Exact balance for the transfer under any matched rotation
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Correction

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
open Written
variable {β w : ℝ}

/-- Real part of the product of the conjugate of x with y. -/
def dot (x y : ℂ) : ℝ := x.re*y.re+x.im*y.im

/-- Imaginary part of the product of the conjugate of x with y. -/
def wedge (x y : ℂ) : ℝ := x.re*y.im-x.im*y.re

/-- The sum of the squared norms and the real projection determine the
norm term of the symmetric envelope. -/
theorem identity (x v : ℂ) :
    ‖x^2-v^2‖^2 = (‖x‖^2+‖v‖^2)^2 - 4*(dot x v)^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,pow_two,
    Complex.mul_re,Complex.mul_im,dot]
  ring

/-- Projection and norm of the real combination used in the exact transfer. -/
theorem project (x y : ℂ) (a b : ℝ) :
    let v := (a:ℂ)*x+(b:ℂ)*y
    dot x v = a*‖x‖^2 + b*dot x y ∧
    ‖v‖^2 = a^2*‖x‖^2 + b^2*‖y‖^2 + 2*a*b*dot x y := by
  dsimp only
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,dot]
  constructor <;> ring

/-- The exact transfer cannot exceed the total mean energy. -/
theorem contract (x y : ℂ) {a b : ℝ} (hu : a^2+b^2 = 1) :
    ‖(a:ℂ)*x+(b:ℂ)*y‖^2 ≤ ‖x‖^2+‖y‖^2 := by
  have h := sq_nonneg ‖(b:ℂ)*x+((-a:ℝ):ℂ)*y‖
  rw [(project x y b (-a)).2] at h
  rw [(project x y a b).2]
  linear_combination h + (‖x‖^2+‖y‖^2)*hu

end Qatlib.Papers.RecurGrover00.MainResults.Correction
