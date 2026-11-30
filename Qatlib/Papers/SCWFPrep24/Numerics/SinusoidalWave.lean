/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The sinusoidal spherical Clebsch wave function

[SuXiongYang2024], Eqs. (1), (2), and (13) of the
[fixed preprint](https://arxiv.org/pdf/2406.04652v1).
Expand the two printed complex components into real amplitude and phase
coordinates. With the current convention of Eq. (2), the printed phases give
`-sin x` in units of hbar. Conjugating the two components gives `sin x`.
-/

@[expose] public section

namespace Qatlib.Papers.SCWFPrep24

noncomputable section

/-- The real part of a component with real amplitude and phase. -/
def realPart (amplitude phase : ℝ → ℝ) (x : ℝ) : ℝ :=
  amplitude x * Real.cos (phase x)

/-- The imaginary part of a component with real amplitude and phase. -/
def imaginaryPart (amplitude phase : ℝ → ℝ) (x : ℝ) : ℝ :=
  amplitude x * Real.sin (phase x)

/-- The component's contribution to the one-dimensional Clebsch velocity, in units of hbar. -/
def phaseCurrent (amplitude phase : ℝ → ℝ) (x : ℝ) : ℝ :=
  realPart amplitude phase x * deriv (imaginaryPart amplitude phase) x -
    imaginaryPart amplitude phase x * deriv (realPart amplitude phase) x

/-- Differentiating the amplitude and phase leaves only the phase derivative in the current. -/
theorem phase_current_eq {amplitude phase : ℝ → ℝ} {x da dp : ℝ}
    (ha : HasDerivAt amplitude da x) (hp : HasDerivAt phase dp x) :
    phaseCurrent amplitude phase x = amplitude x ^ 2 * dp := by
  have hc := ha.mul ((Real.hasDerivAt_cos (phase x)).comp x hp)
  have hs := ha.mul ((Real.hasDerivAt_sin (phase x)).comp x hp)
  unfold phaseCurrent
  rw [show deriv (realPart amplitude phase) x = _ from hc.deriv,
    show deriv (imaginaryPart amplitude phase) x = _ from hs.deriv]
  unfold realPart imaginaryPart
  simp only [Function.comp_apply]
  calc
    _ = amplitude x ^ 2 * dp * (Real.sin (phase x) ^ 2 + Real.cos (phase x) ^ 2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- The first amplitude of the wave in Eq. (13). -/
def firstAmplitude (x : ℝ) : ℝ := Real.sin (x / 2 - Real.pi / 4)

/-- The signed second amplitude of the wave in Eq. (13). -/
def secondAmplitude (x : ℝ) : ℝ := -Real.cos (x / 2 - Real.pi / 4)

/-- The two phases have unit modulus and the squared amplitudes sum to one. -/
theorem sinusoidal_wave_normalized (x : ℝ) :
    firstAmplitude x ^ 2 + secondAmplitude x ^ 2 = 1 := by
  simp [firstAmplitude, secondAmplitude]

private theorem hasDerivAt_angle (x : ℝ) :
    HasDerivAt (fun y : ℝ => y / 2 - Real.pi / 4) (1 / 2) x :=
  ((hasDerivAt_id x).div_const 2).sub_const (Real.pi / 4)

private theorem hasDerivAt_firstAmplitude (x : ℝ) :
    HasDerivAt firstAmplitude (Real.cos (x / 2 - Real.pi / 4) * (1 / 2)) x :=
  (Real.hasDerivAt_sin _).comp x (hasDerivAt_angle x)

private theorem hasDerivAt_secondAmplitude (x : ℝ) :
    HasDerivAt secondAmplitude (-(-Real.sin (x / 2 - Real.pi / 4) * (1 / 2))) x :=
  ((Real.hasDerivAt_cos _).comp x (hasDerivAt_angle x)).neg

private theorem amplitude_difference (x : ℝ) :
    firstAmplitude x ^ 2 - secondAmplitude x ^ 2 = -Real.sin x := by
  unfold firstAmplitude secondAmplitude
  have hangle : 2 * (x / 2 - Real.pi / 4) = x - Real.pi / 2 := by ring
  have hcos := Real.cos_two_mul (x / 2 - Real.pi / 4)
  rw [hangle, Real.cos_sub_pi_div_two] at hcos
  nlinarith [Real.sin_sq_add_cos_sq (x / 2 - Real.pi / 4)]

/-- With Eq. (2), the phases printed in Eq. (13) yield the negative sinusoid. -/
theorem printed_wave_current (x : ℝ) :
    phaseCurrent firstAmplitude id x + phaseCurrent secondAmplitude (fun y => -y) x =
      -Real.sin x := by
  have hminus : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id x).neg
  rw [phase_current_eq (hasDerivAt_firstAmplitude x) (hasDerivAt_id x),
    phase_current_eq (hasDerivAt_secondAmplitude x) hminus]
  linarith [amplitude_difference x]

/-- Conjugating both printed components gives the target positive sinusoid. -/
theorem conjugate_wave_current (x : ℝ) :
    phaseCurrent firstAmplitude (fun y => -y) x + phaseCurrent secondAmplitude id x =
      Real.sin x := by
  have hminus : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id x).neg
  rw [phase_current_eq (hasDerivAt_firstAmplitude x) hminus,
    phase_current_eq (hasDerivAt_secondAmplitude x) (hasDerivAt_id x)]
  linarith [amplitude_difference x]

end

end Qatlib.Papers.SCWFPrep24
