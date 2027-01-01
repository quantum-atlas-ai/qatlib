/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator.Constants
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact algebraic coefficients of the limiting tilted quartic
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator

open Real

open Critical Bifurcation BushGap Finset Filter
open scoped Topology

variable {n i j k m p : ℕ} {s a b h u v x y z α β d r e ε δ : ℝ}
open Coherent Tunneling Matrix
variable {f g c : ℕ → ℝ} {F G : ℕ → ℝ × ℝ} {A B : ℝ × ℝ}
variable {q : Bool} {B₀ E L μ T K R : ℝ}
variable {D : Grid}
variable {l o : ℕ}

private theorem normalized_slopes (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    slope s 1 (length s) (length s) (first s-second s) = second s/length s^2 ∧
    slope (1-s) (-1) (length s) (length s) (first s-second s) = -first s/length s^2 := by
  have ht := length_pos s
  have hc := (fields hs).2.2
  have he : first s+second s = 1/length s := by
    rw [first,second,← add_div,add_sub_cancel]
  have h₁ : 1-first s*(first s-second s) = second s*(first s+second s) := by
    linarith only [hc]
  have h₂ : -1-second s*(first s-second s) = -first s*(first s+second s) := by
    linarith only [hc]
  change (1-first s*(first s-second s))/length s = _ ∧
    (-1-second s*(first s-second s))/length s = _
  rw [h₁,h₂,he]
  constructor <;> field_simp

/-- The divided difference multiplying the scaled time. -/
theorem split_detuning : detuning critical center =
    -(rootAtSplit^3*(rootAtSplit+2)^2*(rootAtSplit^2+2))/(1+rootAtSplit^2) := by
  have hp := root_pos
  have he : fieldSlope critical = first critical-second critical := by
    rw [fieldSlope,first,second]
    have ht := length_pos critical
    rw [← two_mul]
    field_simp
    ring
  rw [detuning,he,(normalized_slopes split_in).1,(normalized_slopes split_in).2,
    center,span_home hp.le,home,split_length,at_split.1,at_split.2]
  field_simp
  ring

private theorem tilt_value (hs : s < 1) (u : ℝ) :
    slope (s*u) s (radial s u) (radial s u) (s^2*(u+u)/(radial s u+radial s u)) =
      s*(1-s)^2/radial s u^3 := by
  have hh := radial_pos hs u
  rw [slope,← two_mul,← two_mul]
  field_simp
  linarith only [congrArg (· * s) (radial_sq s u)]

/-- Limiting kinetic parameter. -/
theorem kinetic_formula :
    kineticRate = rootAtSplit^2/(2*(rootAtSplit+2)*(1+rootAtSplit^2)) := by
  have hp := root_pos
  rw [kineticRate,split_time,center,span_home hp.le]
  field_simp
  ring

/-- Positive quartic parameter. -/
theorem fourth_formula :
    fourthPower = (1+rootAtSplit^2)^6/(64*rootAtSplit^6*(rootAtSplit+2)) := by
  have hp := root_pos
  rw [fourthPower,show (4:ℕ) = 2*2 from rfl,pow_mul,split_factor,split_multiple]
  field_simp
  ring

/-- Quadratic parameter, to be multiplied by the rescaled time offset. -/
theorem second_formula :
    secondPower = -((1+rootAtSplit^2)^2*(rootAtSplit+2)*(rootAtSplit^2+2))/(8*rootAtSplit) := by
  have hp := root_pos
  rw [secondPower,split_multiple,split_factor,split_detuning]
  field_simp
  ring

/-- Linear parameter. Its sign comes from using increasing Hamming weight. -/
theorem first_formula :
    firstPower = -(24*rootAtSplit^2)/((rootAtSplit+2)*(1+rootAtSplit^2)^3) := by
  have hp := root_pos
  rw [firstPower,tilt,tilt_value split_in.2,split_radial,split_time]
  field_simp
  ring

end Qatlib.Papers.AdiabVsAnn02.MainResults.Oscillator
