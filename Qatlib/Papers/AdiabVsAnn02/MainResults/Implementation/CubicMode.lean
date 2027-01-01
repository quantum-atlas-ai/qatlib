/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation.CubicTransport
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Action and amplitude normalized at either well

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

/-- Blend of the two reference detunings. -/
def mix (κ u v : ℝ) := (1-κ)*u+κ*v

/-- Log-amplitude derivative, explicitly affine in detuning. -/
def slopeAt (q : ℕ) (t a b κ x : ℝ) :=
  mix κ (transport q t a b 0 x) (transport q t a b 1 x)

/-- The interpolated coefficient satisfies the same transport equation. -/
theorem Wing.balance (hw : Wing q t a b) (hx : x ∈ lane a b) (κ : ℝ) :
    source q t a b κ x+
      bond t x*(exp (pitch q t a b x)-exp (-pitch q t a b x))*slopeAt q t a b κ x =
      orderOne q t a b κ := by
  rw [flux_factor,source_affine q t a b κ,orderOne,source_affine q t a b κ]
  unfold slopeAt mix
  have h₀ := hw.transport_eq hx 0
  have h₁ := hw.transport_eq hx 1
  unfold orderOne at h₀ h₁
  linear_combination (1-κ)*h₀ + κ*h₁

/-- Oriented action with zero integration constant at the starting well. -/
def path (q : ℕ) (t a b x : ℝ) := ∫ y in a..x, pitch q t a b y

/-- Logarithmic amplitude for each of the two reference detunings. -/
def logMode (q : ℕ) (t a b κ x : ℝ) := ∫ y in a..x, transport q t a b κ y

/-- Actual log-amplitude, with its dependence on the selected time. -/
def gain (q : ℕ) (t a b κ x : ℝ) :=
  mix κ (logMode q t a b 0 x) (logMode q t a b 1 x)

/-- Positive comparison profile without the normalization factor.
A tilt ζ will be used to obtain strict comparison inequalities. -/
def wave (q n : ℕ) (t a b κ ζ x : ℝ) :=
  exp (-(n:ℝ)*path q t a b x+gain q t a b κ x+ζ*(x-a))

/-- All ratios are well defined. -/
theorem wave_pos (q n : ℕ) (t a b κ ζ x : ℝ) : 0 < wave q n t a b κ ζ x := exp_pos _

/-- Normalization of the action. -/
theorem path_zero (q : ℕ) (t a b : ℝ) : path q t a b a = 0 := by
  simp [path]

/-- Normalization of the smooth amplitude at every time. -/
theorem gain_zero (q : ℕ) (t a b κ : ℝ) : gain q t a b κ a = 0 := by
  simp [gain,mix,logMode]

private theorem primitive_at {F : ℝ → ℝ} (ha : a ∈ lane a b) (hx : x ∈ lane a b)
    (hf : ∀ y ∈ lane a b, AnalyticAt ℝ F y) :
    HasDerivAt (fun z => ∫ y in a..z, F y) (F x) x := by
  have hc : ContinuousOn F (lane a b) := fun y hy => (hf y hy).continuousAt.continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.mono ((lane_convex a b).uIcc_subset ha hx)).intervalIntegrable
    (hc.stronglyMeasurableAtFilter (lane_open a b) _ hx) (hf x hx).continuousAt

/-- Exact phase derivative on the whole side, including the starting well. -/
theorem Wing.path_derivative (hw : Wing q t a b) (hx : x ∈ lane a b) :
    HasDerivAt (path q t a b) (pitch q t a b x) x :=
  primitive_at hw.center hx (fun _ hy => hw.pitch_analytic hy)

/-- Exact logarithmic derivative at each reference detuning. -/
theorem Wing.log_derivative (hw : Wing q t a b) (hx : x ∈ lane a b) (κ : ℝ) :
    HasDerivAt (logMode q t a b κ) (transport q t a b κ x) x :=
  primitive_at hw.center hx (fun _ hy => hw.transport_analytic hy κ)

/-- Derivative after interpolation of amplitudes. -/
theorem Wing.gain_derivative (hw : Wing q t a b) (hx : x ∈ lane a b) (κ : ℝ) :
    HasDerivAt (gain q t a b κ) (slopeAt q t a b κ x) x :=
  ((hw.log_derivative hx 0).const_mul (1-κ)).add ((hw.log_derivative hx 1).const_mul κ)

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
