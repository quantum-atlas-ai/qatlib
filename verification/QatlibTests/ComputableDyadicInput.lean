/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Foundations.FinitePrecision.ComputableInput.ElementaryEnclosures
import Qatlib.Foundations.FinitePrecision.ComputableInput.SpectralEnclosures
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Strict consumer of certified dyadic inputs

The tests compute signed outputs on concrete rationals and instantiate error certificates
at a non-square radicand, nonzero angle, positive logarithm input, and separated eigenvalues.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.ComputableDyadicInput

open Qatlib.Foundations.FinitePrecision.ComputableInput
open scoped Matrix.Norms.L2Operator

example : (rationalName (2 / 3)).numerator 4 = 10 := by
  norm_num [rationalName, RealName.numerator, roundDown, grid]

example : (integerName (-3)).toRealName.numerator 4 = -48 := by decide

example :
    let z := Complex.mk ((2 / 3 : ℚ) : ℝ) ((-1 / 3 : ℚ) : ℝ)
    ‖Complex.mk ((5 / 8 : ℚ) : ℝ) ((-3 / 8 : ℚ) : ℝ) - z‖ ≤ 2 * radius 4 := by
  have h := (⟨rationalName (2 / 3), rationalName (-1 / 3)⟩ :
    ComplexName (Complex.mk ((2 / 3 : ℚ) : ℝ) ((-1 / 3 : ℚ) : ℝ))).norm_error 4
  dsimp only
  norm_num [rationalName, RealName.numerator, roundDown, grid, decode] at h ⊢
  exact h

example : paidDyadicMul 3 (-3) 5 = (-2, 149) := by decide

example : paidDyadicDiv 3 (-3) 5 = (-5, 164) := by decide

example : sqrtDown 4 2 = 22 := by
  have hs : Nat.sqrt 512 = 22 := by
    have hs' : Nat.sqrt (22 * 22 + 28) = 22 := Nat.sqrt_add_eq 22 (by norm_num)
    norm_num at hs'
    exact hs'
  norm_num [sqrtDown, roundDown, grid, hs]

example : trigDown 4 3 (1 / 2) = (14, 8) := by
  norm_num [trigDown, trigPolynomial, imaginaryPower, Finset.sum_range_succ, roundDown, grid]

example : logDown 4 3 (3 / 4) = -5 := by
  norm_num [logDown, roundDown, grid]

example : (11 / 8 : ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 23 / 16 := by
  have hs : sqrtDown 4 2 = 22 := by
    have hs' : Nat.sqrt 512 = 22 := by
      have hs'' : Nat.sqrt (22 * 22 + 28) = 22 := Nat.sqrt_add_eq 22 (by norm_num)
      norm_num at hs''
      exact hs''
    norm_num [sqrtDown, roundDown, grid, hs']
  have h := sqrt_down_bounds 4 2 (by norm_num)
  norm_num [hs, decode_cast, radius, grid] at h
  exact h

example : (decode 4 (divDown 4 (3 / 4) (-1 / 2)) : ℝ) - (1 / 4) ≤
    (3 / 4 : ℝ) / (-1 / 2) := by
  have h := (div_down_interval 4 (3 / 4) (-1 / 2)
    (x := 3 / 4) (y := -1 / 2) (e := 1 / 16) (f := 0) (A := 1) (g := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  convert h using 1
  all_goals norm_num

example : (decode 8 (trigDown 8 6 (3 / 8)).2 : ℝ) -
    (3 * (1 / 2 : ℝ) ^ 6 + 1 / 16) ≤ Real.sin (2 / 5) := by
  exact (trig_down_interval 8 6 (3 / 8) (x := 2 / 5) (e := 1 / 16)
    (by norm_num) (by norm_num)).2.1

example : Real.log (4 / 5) ≤ (decode 8 (logDown 8 4 (3 / 4)) : ℝ) +
    ((1 / 4 : ℝ) ^ (4 + 1) / (1 - 1 / 4) + (1 / 16) / (1 / 2)) + radius 8 := by
  exact (log_down_interval 8 4 (3 / 4) (x := 4 / 5) (e := 1 / 16)
    (g := 1 / 2) (ρ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2

example : positiveBit (-3 / 8) = false := by
  have h := positive_bit_correct (-3 / 8) (x := -1 / 2) (e := 1 / 8) (g := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  simpa using (show positiveBit (-3 / 8) ≠ true from fun ht => by
    linarith [h.mp ht])

example :
    let a : Fin 2 → ℝ := fun i => if i = 0 then -1 / 2 else 3 / 4
    let b : Fin 2 → ℝ := fun i => if i = 0 then -3 / 8 else 5 / 8
    let D := Matrix.diagonal (fun i => (a i : ℂ)) - Matrix.diagonal (fun i => (b i : ℂ))
    ‖D‖ ≤ 1 / 8 ∧ D.traceNorm ≤ 1 / 4 := by
  dsimp only
  have h := common_basis_norm_errors (1 : Matrix.unitaryGroup (Fin 2) ℂ)
    (fun i => if i = 0 then -1 / 2 else 3 / 4)
    (fun i => if i = 0 then -3 / 8 else 5 / 8) (e := 1 / 8) (by norm_num)
    (fun i => by fin_cases i <;> norm_num)
  simpa [show (2 : ℝ) * 8⁻¹ = (1 / 4 : ℝ) by norm_num] using h

end QatlibTests.ComputableDyadicInput
