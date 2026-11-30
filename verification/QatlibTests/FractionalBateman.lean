/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.KnotLight13.TorusFamily.FractionalPower
import Qatlib.Papers.KnotLight13.TorusFamily.FractionalTorusLevel
import Mathlib.Tactic.NormNum

/-!
# Consumer checks for principal-power Bateman fields

The two actual seed values are positive at the chosen space-time point.
Nonzero fractional exponents give a nonzero field, while a zero exponent
annihilates it. A separate pair of imaginary values exercises the branch
condition needed after clearing the common denominator.
-/

namespace QatlibTests.FractionalBateman

open Qatlib.Papers.KnotLight13.TorusFamily
open Qatlib.Papers.KnotLight13.TorusFamily
open Qatlib.Papers.KnottedLight08.HopfField (cross3)

/-- The first potential at the sample point lies on the positive real axis. -/
private theorem alpha_branch : rationalAlpha 2 0 0 0 ∈ Complex.slitPlane := by
  left
  norm_num [rationalAlpha, radialAux, Complex.div_re, Complex.normSq_apply]

/-- The second potential at the sample point lies on the positive real axis. -/
private theorem beta_branch : rationalBeta 2 0 0 0 ∈ Complex.slitPlane := by
  left
  norm_num [rationalBeta, radialAux, Complex.div_re, Complex.normSq_apply]

example : HasDerivAt (fun s : ℝ => (s : ℂ) ^ (1 / 2 : ℂ)) (1 / 2 : ℂ) 1 := by
  have hs : (1 : ℂ) ∈ Complex.slitPlane := Or.inl (by norm_num)
  simpa [powerSlope] using
    hasDerivAt_fractional_power (1 / 2) (hasDerivAt_complex_ofReal 1) hs

example :
    fractionalTimePartial rationalAlpha (1 / 2) 2 0 0 0 =
      powerSlope (1 / 2) (rationalAlpha 2 0 0 0) * alphaTimePartial 2 0 0 0 :=
  (alpha_fractional_partials (1 / 2) 2 0 0 0 alpha_branch).2

example :
    fractionalGradient rationalBeta (3 / 2) 2 0 0 0 =
      (fun j => powerSlope (3 / 2) (rationalBeta 2 0 0 0) * betaGradient 2 0 0 0 j) :=
  (beta_fractional_partials (3 / 2) 2 0 0 0 beta_branch).1

example (j : Fin 3) :
    fractionalPowerField (1 / 2) (3 / 2) 2 0 0 0 j = Complex.I *
      (fractionalTimePartial rationalAlpha (1 / 2) 2 0 0 0 *
          fractionalGradient rationalBeta (3 / 2) 2 0 0 0 j -
        fractionalTimePartial rationalBeta (3 / 2) 2 0 0 0 *
          fractionalGradient rationalAlpha (1 / 2) 2 0 0 0 j) :=
  fractional_bateman_component (1 / 2) (3 / 2) 2 0 0 0 alpha_branch beta_branch j

example : fractionalPowerField (1 / 2) (3 / 2) 2 0 0 0 ≠ 0 := by
  intro h
  have hzero := (fractional_power_field_eq_zero_iff (1 / 2) (3 / 2) 2 0 0 0
    alpha_branch beta_branch).mp h
  norm_num at hzero

example : fractionalPowerField 0 (3 / 2) 2 0 0 0 = 0 :=
  (fractional_power_field_eq_zero_iff 0 (3 / 2) 2 0 0 0 alpha_branch beta_branch).mpr (Or.inl rfl)

example (z : ℂ) : (z ^ (2 / 3 : ℂ)) ^ (3 : ℕ) = z ^ (2 : ℕ) := by
  simpa using principal_power_clear_denominator z 2 3 (by decide)

/-- A positive diagonal point of the unit sphere. -/
private noncomputable def radius : ℂ := (Real.sqrt (1 / 2 : ℝ) : ℂ)

example : (radius, radius) ∈ unitTorusKnotLocus 1 1 := by
  apply mem_torus_knot_locus_of_principal_level 1 1 2 (by decide)
  · simp only [radius, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  · rfl

example :
    Complex.I ^ (2 : ℕ) = (-Complex.I) ^ (2 : ℕ) ∧
      Complex.I ^ ((2 : ℂ) / 2) ≠ (-Complex.I) ^ ((2 : ℂ) / 2) := by
  constructor
  · exact (neg_sq Complex.I).symm
  · intro h
    have hi := congrArg Complex.im h
    norm_num [Complex.cpow_one] at hi

example (a b : ℂ) (ha : a ∈ Complex.slitPlane) (hb : b ∈ Complex.slitPlane)
    (h : Complex.log a * 2 = Complex.log b * 3) :
    a ^ (2 / 5 : ℂ) = b ^ (3 / 5 : ℂ) := by
  apply (principal_level_iff_log_winding ha hb 2 3 5 (by decide)).mpr
  exact ⟨0, by simpa using h⟩

end QatlibTests.FractionalBateman
