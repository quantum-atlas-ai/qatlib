/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Modes.Angle
public import Qatlib.Papers.RecurGrover00.MainResults.Modes.System

@[expose] public section

/-!
# Explicit spectral roots of the recurrence in Eqs. (3.28)–(3.30)
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Modes

open Qatlib.Foundations.PureStateMath
open Component Word
open Real (pi sqrt)

variable {M L : Type} [Fintype M] [Fintype L]

/-- The two eigenvalue angles, prior to reducing modulo a full turn. -/
def plus (β γ w : ℝ) : ℝ := pi + ((β+γ)/2 + ω β γ w)

/-- The smaller angular branch in Eq. (3.29). -/
def minus (β γ w : ℝ) : ℝ := pi + ((β+γ)/2 - ω β γ w)

/-- The trace of the actual two-coordinate system. -/
theorem trace (β γ : ℝ) {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1) :
    aa β γ w + dd β w = phase (plus β γ w) + phase (minus β γ w) := by
  let u := (β+γ)/2
  let v := (β-γ)/2
  have huu : 2 * phase u * Real.cos u = phase β * phase γ + 1 := by
    rw [shifted,show u+u = β+γ by unfold u;ring,sub_self,phase_add]
    simp [phase]
  have huv : 2 * phase u * Real.cos v = phase β + phase γ := by
    rw [shifted,show u + v = β by unfold u v;ring,show u-v = γ by unfold u v;ring]
  rw [plus,minus,half_turn,half_turn,← neg_add,← shifted,characteristic β γ hw hu,cosine,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
  change _ = -(2 * phase u * ((w:ℂ)*Real.cos u + (1-w)*Real.cos v))
  unfold aa dd
  linear_combination (w : ℂ) * huu + (1 - w : ℂ) * huv

/-- Determinant of the mean recurrence. -/
theorem determinant (β γ w : ℝ) :
    aa β γ w * dd β w - bb β w * cc β γ w =
      phase (plus β γ w) * phase (minus β γ w) := by
  rw [plus,minus,half_turn,half_turn,neg_mul_neg,← phase_add,
    show (β+γ)/2 + ω β γ w + ((β+γ)/2 - ω β γ w) = β+γ by ring,phase_add]
  unfold aa bb cc dd
  ring

/-- Equation (4.2), including the sign of the imaginary factor. -/
theorem gap (β γ w : ℝ) :
    phase (minus β γ w) - phase (plus β γ w) =
      2 * Complex.I * phase ((β+γ)/2) * Real.sin (ω β γ w) := by
  rw [plus,minus,half_turn,half_turn,sub_eq_add_neg ((β+γ)/2),phase_add,phase_add]
  linear_combination phase ((β+γ)/2) * phase_gap (ω β γ w)

end Qatlib.Papers.RecurGrover00.MainResults.Modes
