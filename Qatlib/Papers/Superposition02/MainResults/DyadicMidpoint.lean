/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.Superposition02.MainResults.Superposition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public noncomputable section

/-!
# The midpoint in the uniform-density controlled rotation

For [GroverRudolph2002], p. 1, the uniform density isolates the effect of
using the half-width as an absolute integration endpoint. The same
calculation applies to the half-width endpoint in Herbert, Eq. (7).
The corrected dyadic refinement uses the existing real rotation API.
-/

namespace Qatlib.Papers.Superposition02.MainResults

open Qatlib.Papers.Superposition02.MainResults.ControlledRotation
open scoped BigOperators

/-- The signed integral of unit density, computed in exact rational arithmetic with antiderivative `x`. -/
def flatMass (a b : ℚ) : ℚ := b - a

/-- The exact rational mass agrees with the real interval integral of the unit density,
including reversed endpoints. -/
theorem flat_mass_eq_integral (a b : ℚ) :
    (flatMass a b : ℝ) = ∫ _x in (a : ℝ)..(b : ℝ), (1 : ℝ) := by
  simp [flatMass, intervalIntegral.integral_const]

/-- For the second-layer right parent `[1/2,1]`, the printed half-width is `1/4`
and the signed integral ratio is `-1/2`. -/
theorem printed_half_width_negative_ratio :
    flatMass (1 / 2) ((1 - 1 / 2) / 2) / flatMass (1 / 2) 1 = -1 / 2 := by
  norm_num [flatMass]

/-- No real rotation has a squared left branch factor equal to the printed ratio. -/
theorem printed_ratio_has_no_real_rotation :
    ¬ ∃ c : ℝ, c ^ 2 =
      (↑(flatMass (1 / 2) ((1 - 1 / 2) / 2) / flatMass (1 / 2) 1) : ℝ) := by
  rw [printed_half_width_negative_ratio]
  rintro ⟨c, hc⟩
  push_cast at hc
  nlinarith only [sq_nonneg c, hc]

/-- The corrected midpoint yields two positive quarter masses, a conditional half,
and exact parent mass conservation. -/
theorem midpoint_right_parent_masses :
    let a : ℚ := 1 / 2
    let b : ℚ := 1
    let m := (a + b) / 2
    flatMass a m = 1 / 4 ∧ flatMass m b = 1 / 4 ∧
      flatMass a m / flatMass a b = 1 / 2 ∧ flatMass a m + flatMass m b = flatMass a b := by
  norm_num [flatMass]

/-- The first rotation splits the uniform root into two half-mass parents. -/
def rootAmplitude (parent : Bool) : ℝ :=
  if parent then (rotate (1 / 2) (1 / 2) 1 0).2 else (rotate (1 / 2) (1 / 2) 1 0).1

/-- The two masses cut by the midpoint of the parent selected by the first qubit. -/
def childMasses (parent : Bool) : ℝ × ℝ :=
  let a : ℚ := if parent then 1 / 2 else 0
  let b : ℚ := if parent then 1 else 1 / 2
  let m := (a + b) / 2
  (flatMass a m, flatMass m b)

/-- The amplitude of the two-qubit output for a first-qubit control and a refined second bit.
The second qubit starts at zero in each control block. -/
def midpointAmplitude (parent child : Bool) : ℝ :=
  let (pL, pR) := childMasses parent
  let output := rotate pL pR (rootAmplitude parent) 0
  if child then output.2 else output.1

/-- Applying the corrected controlled rotation to both parents from the uniform root
assigns probability `1/4` to each two-bit outcome. -/
theorem midpoint_controlled_rotation_probability (parent child : Bool) :
    midpointAmplitude parent child ^ 2 = 1 / 4 := by
  have hc₁ := cosTheta_sq (1 / 2) (1 / 2) (by norm_num) (by norm_num)
  have hs₁ := sinTheta_sq (1 / 2) (1 / 2) (by norm_num) (by norm_num)
  have hc₂ := cosTheta_sq (1 / 4) (1 / 4) (by norm_num) (by norm_num)
  have hs₂ := sinTheta_sq (1 / 4) (1 / 4) (by norm_num) (by norm_num)
  norm_num [leftFraction] at hc₁ hs₁ hc₂ hs₂
  cases parent <;> cases child <;>
    norm_num [midpointAmplitude, childMasses, rootAmplitude, flatMass, rotate,
      mul_pow, hc₁, hs₁, hc₂, hs₂]

/-- Summing the exact probabilities of the four corrected outcomes gives one. -/
theorem midpoint_controlled_rotation_conserves_mass :
    (∑ parent : Bool, ∑ child : Bool, midpointAmplitude parent child ^ 2) = 1 := by
  norm_num [midpoint_controlled_rotation_probability]

end Qatlib.Papers.Superposition02.MainResults
