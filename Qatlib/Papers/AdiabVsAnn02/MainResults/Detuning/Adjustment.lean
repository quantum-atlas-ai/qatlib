/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.Allocation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Quadratic and inverse-size effects of the edge adjustment
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning

open Real Coherent Tunneling Matrix Finset Triple ActionRate
variable {n i j k q : ℕ} {s t u v : ℝ}

open StrongField (clip)
open Tracking (position factor scale)
variable {x : ℕ → ℝ}
open Filter
open scoped Topology
variable {l : Filter ℕ} {U : Ultrafilter ℕ} {a b : ℝ} {I J : ℕ → ℕ}
  {S : ℕ → ℝ} {X : ℕ → ℕ → ℝ}
variable {L R P : ℕ → ℕ} {θ φ ε δ : ℝ}
variable {p d z α β r : ℝ}

variable {h : ℝ}

/-- Dimensionless change in the quadratic spatial coefficient. -/
def gain (p u : ℝ) := (1-u*(1-p)/(10*adjust p u))/10

/-- Discrepancy due to the one-step shift of the incoming edge. -/
def stepCost (p u h : ℝ) := u*(1-p)/(10*adjust p u*adjust p (u-h))

private theorem basic_adjustment (ha : adjust p u ≠ 0) (hb : adjust p (u-h) ≠ 0) :
    (1-u)*p*adjust p u+u*(1-p)/adjust p (u-h) =
    (1-u)*p+u*(1-p)-gain p u*(u-p)^2+h*stepCost p u h := by
  unfold gain stepCost
  field_simp
  unfold adjust
  ring

/-- The exact change to the binomial tangent caused by adjusting both ratios. -/
theorem assigned_sum (hp : p ∈ Set.Ioo (0:ℝ) 1) (hu : 0 ≤ u) (hh : h ≤ 1) (s : ℝ) :
    forward s p u h+backward s p u h =
    2*(1-s)*fraction h/spread p*
      ((1-u)*p+u*(1-p)-gain p u*(u-p)^2+h*stepCost p u h) := by
  have ha := (adjust_pos hp (show -1 ≤ u by linarith only [hu])).ne'
  have hb := (adjust_pos hp (show -1 ≤ u-h by linarith only [hu,hh])).ne'
  rw [← basic_adjustment ha hb,forward,backward]
  have hr := (spread_pos hp).ne'
  field_simp

/-- At any stationary point, subtracting the unadjusted binomial tangent
leaves just the exact quadratic and cubic terms of the longitudinal cost. -/
theorem exact_tangent (hp : p ∈ Set.Ioo (0:ℝ) 1) (hb : Best 3 s p) (u : ℝ) :
    2*(1-s)+s*gSym 3 u-2*(1-s)/spread p*((1-u)*p+u*(1-p))-V 3 s p =
      s*(curvature p+28/3*(u-p))*(u-p)^2 := by
  have he : V₁ 3 s p = 0 := stationary hp hb
  have h₀ := clear_derivative s hp
  rw [he,mul_zero] at h₀
  have hv : V 3 s p = (1-s)*(2-4*spread p)+s*gSym 3 p := rfl
  have hr := (spread_pos hp).ne'
  rw [hv]
  unfold gSym curvature
  field_simp
  linarith only [congrArg (fun y => (u-p)*y) h₀,congrArg (fun y => 4*(1-s)*y) (spread_sq hp)]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
