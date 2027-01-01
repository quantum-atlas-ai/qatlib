/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicZone
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicDerivative
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Analytic stencil with independently bounded defects in the two exponents

Ground-state and gap estimates for [AdiabVsAnn02],
arXiv:quant-ph/0201031v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation

open Qatlib.Papers.AdiabVsAnn02.MainResults
open Matrix Finset Real Filter Coherent Tunneling Triple ActionRate
open Qatlib.Papers.AdiabVsAnn02.MainResults.Tracking (position factor scale)
open scoped Topology ContDiff
variable {n m k i j q : ℕ} {s t a b c d x y z θ φ u v E C h ε δ κ : ℝ} {f g : ℕ → ℝ}

namespace TunnelingRate

variable {J : Set ℝ} {L M R ζ : ℝ}

/-- Positive ratio with prescribed logarithm through first order. -/
def ratioAt (p d e h : ℝ) := exp (p+h*d+h^2*e)

/-- Retain the sign of the linear amplitude correction in each direction. -/
def increment (q : ℕ) (t a b κ ζ σ x : ℝ) :=
  -(deriv (pitch q t a b) x)/2+σ*(slopeAt q t a b κ x+ζ)

/-- Row quotient with bounded, independently variable second-order errors. -/
def rowAt (q : ℕ) (t a b x κ ζ u v h : ℝ) :=
  middle q t κ x h-forward t κ x h*
    ratioAt (-pitch q t a b x) (increment q t a b κ ζ 1 x) u h-
    backward t κ x h*ratioAt (pitch q t a b x) (increment q t a b κ ζ (-1) x) v h

/-- The tilt gives an explicit first-order difference of prescribed sign. -/
def tiltShift (q : ℕ) (t a b κ ζ x : ℝ) :=
  orderOne q t a b κ+(x-a)*speed q t a b x*ζ

private theorem ratio_deriv (p d e : ℝ) :
    HasDerivAt (ratioAt p d e) (exp p*d) 0 := by
  have hi := hasDerivAt_id' (0:ℝ)
  have he := (((hi.mul_const d).const_add p).add ((hi.pow 2).mul_const e)).exp
  simpa [ratioAt] using! he

/-- Zero mesh gives exactly the bottom energy, independently of all
parameters in the first two corrections. -/
theorem Wing.row_zero (hw : Wing q t a b) (hx : x ∈ lane a b) (κ ζ u v : ℝ) :
    rowAt q t a b x κ ζ u v 0 = bottom q t := by
  have hc := hw.characteristic hx
  unfold ActionRate.onsite bond at hc
  simp only [rowAt,middle,forward,backward,ratioAt,fieldAt,zero_mul,
    zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,sub_zero,mul_one]
  linarith only [hc]

/-- Exact first variation of the analytic row. -/
theorem Wing.row_derivative (hw : Wing q t a b) (hx : x ∈ lane a b) (κ ζ u v : ℝ) :
    HasDerivAt (rowAt q t a b x κ ζ u v) (tiltShift q t a b κ ζ x) 0 := by
  have hp := ratio_deriv (-pitch q t a b x) (increment q t a b κ ζ 1 x) u
  have hm := ratio_deriv (pitch q t a b x) (increment q t a b κ ζ (-1) x) v
  have he := ((mid_derivative q t κ x).sub ((fwd_derivative t κ hx.1).mul hp)).sub
    ((bwd_derivative t κ hx.1).mul hm)
  convert he using 1
  · rfl
  rw [tiltShift,← hw.balance hx κ,← flux_factor]
  simp only [source,increment,ratioAt,forward,backward,fieldAt,bond,zero_mul,mul_zero,
    zero_pow (by decide : 2 ≠ 0),add_zero,sub_zero,mul_one]
  ring

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
