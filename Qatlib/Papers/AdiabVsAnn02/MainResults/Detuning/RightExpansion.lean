/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning.Adjustment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Adjusted row sum at the second well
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

/-- Adjusted onsite energy in scaled grid coordinates. -/
def corrected (s p u h : ℝ) :=
  2*(1-s)*fraction h+s*cubic u h-(forward s p u h+backward s p u h)

/-- Spatial coefficient after subtraction of the tangent and adjustment of both bonds. -/
def principal (s p u : ℝ) :=
  s*(curvature p+28/3*(u-p))+2*(1-s)/spread p*gain p u

/-- Coefficient of the entire finite-size discrepancy after spatial subtraction. -/
def remainder (s p u h : ℝ) :=
  s*(3*gSym 3 u-d1 u+h*(d2 u-2*gSym 3 u))-2*(1-s)*fraction h/spread p*stepCost p u h

private theorem longitudinal (u h : ℝ) :
    cubic u h = fraction h*gSym 3 u+h*(3*gSym 3 u-d1 u+h*(d2 u-2*gSym 3 u)) := by
  unfold cubic fraction
  ring

/-- Exact expansion including the displacement of the incoming edge. -/
theorem corrected_expansion (hp : p ∈ Set.Ioo (0:ℝ) 1) (hb : Best 3 s p)
    (hu : 0 ≤ u) (hh : h ≤ 1) :
    corrected s p u h-fraction h*V 3 s p =
      fraction h*principal s p u*(u-p)^2+h*remainder s p u h := by
  rw [corrected,assigned_sum hp hu hh,longitudinal,principal,remainder]
  have he := exact_tangent hp hb u
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [congrArg (fun z => fraction h*z) he]

/-- Value of the quadratic coefficient after clearing the positive scale. -/
theorem principal_center (hp : p ∈ Set.Ioo (0:ℝ) 1) (s : ℝ) :
    spread p*principal s p p =
      spread p*s*curvature p+2*(1-s)*(1-p*(1-p)/10)/10 := by
  have hr := (spread_pos hp).ne'
  rw [principal,gain,adjust,sub_self]
  field_simp
  ring

/-- At the exact center the limiting finite correction has two explicit terms. -/
theorem remainder_center (hp : p ∈ Set.Ioo (0:ℝ) 1) (s : ℝ) :
    remainder s p p 0 = -s*curvature p*(p*(1-p))-2*(1-s)*spread p/10 := by
  have hr := (spread_pos hp).ne'
  have he : 3*gSym 3 p-d1 p = -curvature p*(p*(1-p)) := by
    unfold gSym curvature d1
    ring
  simp only [remainder,he,stepCost,fraction,sub_zero,adjust,sub_self,zero_div,add_zero,zero_mul,mul_one]
  field_simp
  linarith only [congrArg (fun y => 2*(1-s)*y) (spread_sq hp)]

end Qatlib.Papers.AdiabVsAnn02.MainResults.Detuning
