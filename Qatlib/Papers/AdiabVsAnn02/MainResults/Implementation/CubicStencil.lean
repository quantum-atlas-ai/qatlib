/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.ActionRate.Coefficients
public import Qatlib.Papers.AdiabVsAnn02.MainResults.Prefactor.Peak
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact cubic stencil with inverse size as an independent variable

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

/-- Inverse spin count, without the half-cell shift. -/
def step (n : ℕ) : ℝ := 1/(n:ℝ)

/-- Common multiplier in the two hopping coefficients. -/
def fieldAt (t κ h : ℝ) := 2*(1-(t+h*κ))*((1-h)*(1-2*h))

/-- The first correction to the scaled diagonal cost. -/
def costShift (q : ℕ) (x : ℝ) := -4*((q:ℝ)+1)*x*(1-x)-4*x^2

/-- Full diagonal including both finite corrections to the cost. -/
def middle (q : ℕ) (t κ x h : ℝ) :=
  fieldAt t κ h+(t+h*κ)*(gSym q x+h*costShift q x+h^2*(8/3*x))

/-- The right bond viewed as a function of the mesh size. -/
def forward (t κ x h : ℝ) := fieldAt t κ h*√((x+h)*(1-x))

/-- The left bond in the same variables. -/
def backward (t κ x h : ℝ) := fieldAt t κ h*√(x*(1-x+h))

/-- The change of mesh leaves the weight convention exactly j/n. -/
theorem middle_exact (q : ℕ) (hn : 1 ≤ n) (i : ℕ) (t κ : ℝ) :
    middle q t κ (position n i) (step n) =
      scale n*Tunneling.onsite q n i (t+step n*κ) := by
  have he := excess_eq q hn i (t+step n*κ) (fun _ => 0)
  unfold excess at he
  rw [sub_left_inj] at he
  rw [he]
  have hc : cost q n i = gSym q (position n i)+step n*costShift q (position n i)+
      step n^2*(8/3*position n i) := by
    unfold cost position scale cost13 step gSym costShift
    field_simp
    ring
  rw [hc]
  simp only [middle,fieldAt,step,factor,← mul_div_assoc,mul_one]

/-- The outer zero bond is included in the exact expression. -/
theorem forward_exact (hn : 1 ≤ n) (i : ℕ) (t κ : ℝ) :
    forward t κ (position n i) (step n) = nextBond n i (t+step n*κ) := by
  rw [next_position hn]
  simp only [forward,fieldAt,step,factor,← mul_div_assoc,mul_one]

/-- The same assertion at the left boundary. -/
theorem backward_exact (hn : 1 ≤ n) (i : ℕ) (t κ : ℝ) :
    backward t κ (position n i) (step n) = prevBond n i (t+step n*κ) := by
  rw [prev_position hn]
  simp only [backward,fieldAt,step,factor,← mul_div_assoc,mul_one]

/-- Scaled finite driver derivative with respect to the mesh. -/
def fieldShift (t κ : ℝ) := -2*κ-6*(1-t)

/-- First derivative of the middle coefficient. -/
def midShift (q : ℕ) (t κ x : ℝ) :=
  fieldShift t κ+κ*gSym q x+t*costShift q x

/-- First derivative of the right hopping coefficient. -/
def fwdShift (t κ x : ℝ) :=
  fieldShift t κ*√(x*(1-x))+2*(1-t)*(1/(2*√(x*(1-x)))*(1-x))

/-- First derivative of the left hopping coefficient. -/
def bwdShift (t κ x : ℝ) :=
  fieldShift t κ*√(x*(1-x))+2*(1-t)*(1/(2*√(x*(1-x)))*x)

/-- At a zero of the momentum the change in detuning enters through
exactly the slope of the effective potential. -/
theorem shift_slope (q : ℕ) (t κ x : ℝ) :
    midShift q t κ x-fwdShift t κ x-bwdShift t κ x =
    midShift q t 0 x-fwdShift t 0 x-bwdShift t 0 x+κ*Prefactor.drift q x := by
  unfold midShift fwdShift bwdShift fieldShift Prefactor.drift K
  ring

end TunnelingRate

end Qatlib.Papers.AdiabVsAnn02.MainResults.Implementation
