/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QFieldTheory11.Simulation.FormalBchExpansion
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-!
# Noncommutative BCH regression

Two rational matrix units have a nonzero commutator. Their BCH series has a nonzero
quadratic coefficient, admits the universal Lie expansion, and formally exponentiates
to the given ordered product.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.NoncommutativeBch

open Qatlib.Foundations.FormalLie.BchSeries
open Qatlib.Papers.QFieldTheory11.Simulation
open scoped BigOperators

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℚ

/-- The upper off-diagonal matrix unit. -/
private def x : Mat := !![0, 1; 0, 0]

/-- The lower off-diagonal matrix unit. -/
private def y : Mat := !![0, 0; 1, 0]

/-- The formal exponential recovers the ordered product for these matrix units. -/
private theorem exp_bch_matrix_units :
    formalExp (bch x y) = generatorExp x * generatorExp y :=
  formal_exp_bch x y

/-- The quadratic BCH coefficient has upper-left entry `1/2` for these matrix units. -/
private theorem quadratic_entry : PowerSeries.coeff 2 (bch x y) 0 0 = 1 / 2 := by
  rw [coeff_two_bch]
  norm_num [x, y, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
    smul_eq_mul]

/-- The quadratic term survives, so this input does not reduce to commuting BCH. -/
private theorem quadratic_nonzero : PowerSeries.coeff 2 (bch x y) ≠ 0 := by
  intro h
  have h00 := congrArg (fun M : Mat => M 0 0) h
  rw [quadratic_entry] at h00
  norm_num at h00

/-- The nonzero quadratic coefficient has the same universal bracket formula as every
positive-degree coefficient. -/
private theorem quadratic_is_universal :
    PowerSeries.coeff 2 (bch x y) =
    ∑ w ∈ (universalCoefficient [(1, false), (1, true)] 2).support,
      ((universalCoefficient [(1, false), (1, true)] 2).coeff w / (2 : ℚ)) •
        Qatlib.Papers.CommutLCHS26.MainResults.BCHDynkin.rightBracket
          (w.toList.map fun i => if i then y else x) :=
  coeff_bch_eq_bracket_sum x y 2 (by norm_num)

end QatlibTests.NoncommutativeBch
