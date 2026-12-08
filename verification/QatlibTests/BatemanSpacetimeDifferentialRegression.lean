/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.KnotLight13.TorusFamily.SpacetimeDifferential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Positive and negative spacetime examples for the Bateman equation -/

set_option autoImplicit false

namespace QatlibTests

open Qatlib.Papers.KnotLight13.TorusFamily
open Qatlib.Papers.KnotLight13.TorusFamily
open Qatlib.Papers.KnottedLight08.HopfField (cross3 dot3)

example : BatemanCompatibleAt alpha beta 0 := rational_pair_bateman_compatible 0

example : fderiv ℝ alpha (0, 0, 0, 0) (0, 0, 1, 1) = 4 * Complex.I := by
  rw [fderiv_alpha_apply]
  norm_num [alphaGradient, alphaGradientNumerators, alphaZNumerator, alphaTimePartial,
    alphaTNumerator, alphaNumerator, complexDenominator, radialAux]
  ring

example : rationalField 0 0 0 0 = ![-4, 4 * Complex.I, 0] := by
  funext j
  fin_cases j <;> norm_num [rationalField, cross3, alphaGradient, betaGradient,
    alphaGradientNumerators, betaGradientNumerators, alphaXNumerator, alphaYNumerator,
    alphaZNumerator, betaXNumerator, betaYNumerator, betaZNumerator, betaReducedNumerator,
    complexDenominator, radialAux, Complex.I_mul_I]
  all_goals ring_nf
  norm_num [Complex.I_sq]

example : dot3 (rationalField 0 0 0 0) (rationalField 0 0 0 0) = 0 :=
  rational_field_null 0 0 0 0

example (p : Spacetime) :
    Complex.normSq (sphereAlpha p) + Complex.normSq (sphereBeta p) = 1 := sphere_pair_unit p

example :
    ¬ BatemanCompatibleAt sphereAlpha sphereBeta 0 ∧
      (let F := cross3 (spatialColumns (fderiv ℝ sphereAlpha 0))
        (spatialColumns (fderiv ℝ sphereBeta 0))
       dot3 F F = -1) :=
  ⟨sphere_pair_not_bateman_compatible, sphere_pair_cross_square⟩

end QatlibTests
