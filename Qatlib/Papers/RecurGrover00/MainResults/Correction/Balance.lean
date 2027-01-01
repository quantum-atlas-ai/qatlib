/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Correction.Projection

@[expose] public section

/-!
# Necessary and sufficient exact matching, before any small-weight approximation
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Correction

open Word Modes Equal Profile Component
open Qatlib.Foundations.PureStateMath
open Real (pi sqrt sin cos)
open Written
variable {β w : ℝ}

/-- Squaring the equality test for the exact envelope leaves a single
square, with no assumption on the input phases. -/
theorem discriminant (x y : ℂ) {a b : ℝ} (hu : a^2+b^2=1) :
    let v := (a:ℂ)*x+(b:ℂ)*y
    (2*(‖x‖^2+‖y‖^2)-‖x‖^2-‖v‖^2)^2-‖x^2-v^2‖^2 =
      4*(a*‖y‖^2-b*dot x y)^2 := by
  dsimp only
  rw [identity,(project x y a b).1,(project x y a b).2]
  linear_combination -4*(‖x‖^2+‖y‖^2)*‖y‖^2*hu

/-- The exact transfer saturates the available mean energy precisely
when its two coefficients balance the real projection. -/
theorem balanced (x y : ℂ) {a b : ℝ} (hu : a^2+b^2=1) :
    score x ((a:ℂ)*x+(b:ℂ)*y) = ‖x‖^2+‖y‖^2 ↔
      a*‖y‖^2 = b*dot x y := by
  let v := (a:ℂ)*x+(b:ℂ)*y
  have h := discriminant x y hu
  have hf : 0 ≤ 2*(‖x‖^2+‖y‖^2)-‖x‖^2-‖v‖^2 := by
    have hh : ‖v‖^2 ≤ ‖x‖^2+‖y‖^2 := contract x y hu
    linarith [sq_nonneg ‖y‖]
  dsimp only at h
  rw [score_eq]
  constructor
  · intro he
    rw [show 2*(‖x‖^2+‖y‖^2)-‖x‖^2-‖v‖^2 = ‖x^2-v^2‖ by
      unfold v;linarith,sub_self] at h
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h.symm).resolve_left (by norm_num)))
  · intro hz
    rw [hz,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_eq_zero] at h
    have he := (sq_eq_sq₀ hf (norm_nonneg _)).mp h
    unfold v at he
    linarith

end Qatlib.Papers.RecurGrover00.MainResults.Correction
