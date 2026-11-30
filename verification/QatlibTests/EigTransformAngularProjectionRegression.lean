/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.EigTransform26.WeylCalculus.AngularProjection
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.NormNum

/-!
# Exact angular projections for a nonnormal matrix

The ordinary-module consumer checks a Jordan block with a nonzero nilpotent
part. The square retains the off-diagonal entry, and the polynomial uses
both positive powers and a nonzero constant coefficient.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Papers.EigTransform26.Representation
open Qatlib.Papers.EigTransform26.WeylCalculus
open scoped Matrix.Norms.L2Operator

/-- A nonnormal Jordan block whose square has off-diagonal entry two. -/
private def jordan : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]

example : (jordan ^ 2) 0 1 = 2 := by
  norm_num [jordan, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

example : jordan * jordanᴴ ≠ jordanᴴ * jordan := by
  intro h
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  norm_num [jordan, Matrix.mul_apply, Fin.sum_univ_two] at he

example :
    (jordan ^ 2) 0 1 = ((2 / (3 : ℂ)) • ∑ j ∈ Finset.range 3,
      Complex.exp (((Real.pi * j / 3 : ℝ) : ℂ) * Complex.I) ^ 2 •
        chebAngle (hermitianPart jordan) (generatorPart jordan) (Real.pi * j / 3) 2) 0 1 :=
  congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1)
    (pow_eq_discrete_chebyshev_projection jordan (m := 2) (N := 3) (by decide) (by decide))

example :
    jordan ^ 2 = (2 / (Real.pi : ℂ)) • (∫ θ : ℝ in 0..Real.pi,
      Complex.exp ((θ : ℂ) * Complex.I) ^ 2 •
        chebAngle (hermitianPart jordan) (generatorPart jordan) θ 2) :=
  pow_eq_integral_chebyshev_projection jordan (m := 2) (by decide)

example :
    (3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      ∑ m ∈ Finset.range 2, (↑(m + 1) : ℂ) • jordan ^ (m + 1) =
      (3 : ℂ)⁻¹ • ∑ j ∈ Finset.range 3,
        ((3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          ∑ m ∈ Finset.range 2,
            (2 * (↑(m + 1) : ℂ) * Complex.exp (((Real.pi * j / 3 : ℝ) : ℂ) * Complex.I) ^ (m + 1)) •
              chebAngle (hermitianPart jordan) (generatorPart jordan) (Real.pi * j / 3) (m + 1)) := by
  simpa only [ite_true, Nat.succ_ne_zero, ite_false, Nat.cast_ofNat] using
    polynomial_eq_discrete_chebyshev_projection jordan
      (fun k => if k = 0 then 3 else (k : ℂ)) (d := 2) (N := 3) (by decide)

example :
    sSup ((fun θ => ‖angleMatrix (hermitianPart jordan) (generatorPart jordan) θ‖) ''
      Set.Icc 0 Real.pi) = numericalRadius jordan :=
  sSup_angle_norm_eq_numerical_radius jordan

example :
    numericalRadius ((1 / 2 : ℂ) • jordan) ≤ 1 ↔ ∀ θ ∈ Set.Icc 0 Real.pi,
      ‖angleMatrix (hermitianPart ((1 / 2 : ℂ) • jordan))
        (generatorPart ((1 / 2 : ℂ) • jordan)) θ‖ ≤ 1 :=
  numerical_radius_le_one_iff_angle_norm_le_one ((1 / 2 : ℂ) • jordan)
