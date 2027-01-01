/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Square
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Regular divided differences for field detuning and finite spin bias
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator

open Real

open Critical Bifurcation BushGap Finset Filter
open scoped Topology

variable {n i j k m p : ℕ} {s a b h u v x y z α β d r e ε δ : ℝ}

/-- Slope under a change of numerator and denominator. -/
def slope (a b c d f : ℝ) := (b-a/d*f)/c

private theorem slope_eq {w q c : ℝ} (hc : c ≠ 0) (hd : d ≠ 0)
    (hn : u-a = b*q) (hm : c-d = w*q) : u/c-a/d = slope a b c d w*q := by
  unfold slope
  field_simp
  linarith only [congrArg (· * d) hn,congrArg (· * a) hm]

/-- Regular divided difference of the length of the two fields. -/
def fieldSlope (s : ℝ) := 2*(s+critical-1)/(length s+length critical)

/-- Coefficient of the time offset in the reduced square. -/
def detuning (s u : ℝ) :=
  -(slope critical 1 (length s) (length critical) (fieldSlope s))*span u+
    slope (1-critical) (-1) (length s) (length critical) (fieldSlope s)*(1-u)

/-- Slope of the order-one finite spin correction in the layer coordinate. -/
def tilt (s u : ℝ) := 3*s/4*slope (s*center) s (radial s u) (radial s center)
  (s^2*(u+center)/(radial s u+radial s center))

/-- Exact linear detuning, without a singular quotient at the critical time. -/
theorem reduced_detuning (s u : ℝ) :
    reduced s u-reduced critical u = detuning s u*(s-critical) := by
  have hs := length_pos s
  have hc := length_pos critical
  have ht : length s-length critical = fieldSlope s*(s-critical) := by
    rw [fieldSlope,div_mul_eq_mul_div,eq_div_iff (by positivity)]
    linarith only [length_sq s,length_sq critical]
  have h₁ := slope_eq hs.ne' hc.ne' (show s-critical = 1*(s-critical) by ring) ht
  have h₂ := slope_eq hs.ne' hc.ne'
    (show (1-s)-(1-critical) = -1*(s-critical) by ring) ht
  unfold reduced detuning first second
  linarith only [congrArg (· * span u) h₁,congrArg (· * (1-u)) h₂]

/-- The exact tilt is linear in the displacement times a regular factor. -/
theorem shift_tilt (hs : s < 1) (u : ℝ) :
    shift s u-shift s center = tilt s u*(u-center) := by
  have hp := (sub_pos.mpr hs).trans_le (radial_lower s u)
  have hc := (sub_pos.mpr hs).trans_le (radial_lower s center)
  have ht : radial s u-radial s center =
      s^2*(u+center)/(radial s u+radial s center)*(u-center) := by
    rw [div_mul_eq_mul_div,eq_div_iff (by positivity)]
    linarith only [radial_sq s u,radial_sq s center]
  have hh := slope_eq hp.ne' hc.ne' (show s*u-s*center = s*(u-center) by ring) ht
  unfold shift tilt bias
  linarith only [congrArg (3*s/4 * ·) hh]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
