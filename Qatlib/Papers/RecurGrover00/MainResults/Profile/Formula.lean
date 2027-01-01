/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RecurGrover00.MainResults.Modes.Actual
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

/-!
# The continuous cosine profile and its real upper envelope
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RecurGrover00.MainResults.Profile

open Word Modes
open Real (pi sqrt)

/-- The constant offset in (3.55). The first argument is the actual
residual mass, so that the formula works beyond full reference support. -/
def average (R w : ℝ) (u v : ℂ) : ℝ := R + w * (‖u‖^2 + ‖v‖^2)

/-- The oscillation magnitude of (3.54). -/
def swing (w : ℝ) (u v : ℂ) : ℝ := 2*w*‖u‖*‖v‖

/-- A consistent phase even when the amplitude of the oscillation is zero. -/
def shift (u v : ℂ) : ℝ := (u.arg - v.arg)/2

/-- The real envelope, not necessarily attained at an integer time. -/
def peak (R w : ℝ) (u v : ℂ) : ℝ := R + w*(‖u‖+‖v‖)^2

/-- The cosine interpolation in (3.53). -/
def value (R w : ℝ) (u v : ℂ) (d t : ℝ) : ℝ :=
  average R w u v - swing w u v * Real.cos (2 * (d*t + shift u v))

/-- A coefficient times an eigenphase is the polar form with arguments added. -/
theorem polar (u : ℂ) (p : ℝ) (t : ℕ) :
    u * phase p^t = (‖u‖:ℂ) *
      Complex.exp (((u.arg + p * t : ℝ):ℂ) * Complex.I) := by
  rw [ramp,Complex.ofReal_add,add_mul,Complex.exp_add,← mul_assoc,
    Complex.norm_mul_exp_arg_mul_I,phase,mul_comm Complex.I]

/-- The two-mode squared norm is exactly the real cosine interpolation. -/
theorem expansion (R w : ℝ) (u v : ℂ) (β γ : ℝ) (t : ℕ) :
    R + w*‖u * phase (plus β γ w)^t - v * phase (minus β γ w)^t‖^2 =
      value R w u v (ω β γ w) t := by
  rw [polar,polar,normSq_phase_diff]
  have hh : u.arg + plus β γ w * t - (v.arg + minus β γ w * t) =
      2 * (ω β γ w * t + shift u v) := by unfold plus minus shift; ring
  rw [hh,value]
  unfold average swing
  ring

/-- The baseline dominates the contrast by a square identity. This proof
does not assume that the opposite extremum occurs at an integer time. -/
theorem bounds {R w : ℝ} (hr : 0 ≤ R) (hw : 0 ≤ w) (u v : ℂ) :
    0 ≤ swing w u v ∧ swing w u v ≤ average R w u v ∧
      peak R w u v = average R w u v + swing w u v := by
  unfold swing average peak
  refine ⟨by positivity, ?_, by ring⟩
  linarith only [hr,mul_nonneg hw (sq_nonneg (‖u‖-‖v‖))]

end Qatlib.Papers.RecurGrover00.MainResults.Profile
