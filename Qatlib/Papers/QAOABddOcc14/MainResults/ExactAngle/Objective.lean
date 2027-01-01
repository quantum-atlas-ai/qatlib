/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle.Encoding
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Integral critical and score polynomials

At t = cos γ the score is sin γ times an integer polynomial, up to the fixed
positive denominator. Squaring removes the sign branch for ranking, while
the first polynomial retains the information needed to choose a sign.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle

open scoped BigOperators
open Polynomial Polynomial.Chebyshev Selection Incidence

variable {n D : ℕ} {A : E3Instance n}

/-- Derivative row at frequency j. -/
def slopeRow (j : ℤ) := C j * T ℤ j

/-- Score row at frequency j after removing the common sine. -/
def waveRow (j : ℤ) := U ℤ (j - 1)

/-- Integral derivative as a function of cosine. -/
def slope (D : ℕ) (A : E3Instance n) := table D A slopeRow

/-- Integral coefficient of the common sine in the score. -/
def wave (D : ℕ) (A : E3Instance n) := table D A waveRow

/-- Integer polynomial whose ranking agrees with the squared score. -/
def square (D : ℕ) (A : E3Instance n) := (1 - X ^ 2) * wave D A ^ 2

/-- The common denominator is strictly positive. -/
theorem scale_pos (D : ℕ) : (0 : ℝ) < 2 * rows D := by unfold rows; positivity

private theorem row_slope (j : ℤ) (γ : ℝ) :
    (toReal (slopeRow j)).eval (Real.cos γ) =
      (j : ℝ) * Real.cos (j * γ) := by
  simp [toReal, slopeRow, map_T, T_real_cos]

private theorem row_wave (j : ℤ) (γ : ℝ) :
    (toReal (waveRow j)).eval (Real.cos γ) * Real.sin γ =
      Real.sin (j * γ) := by
  rw [toReal, waveRow, map_U, U_real_cos]
  push_cast
  ring_nf

/-- The transformed score is exact on both positive and negative angles. -/
theorem wave_eval (hb : A.BoundedOccurrence D) (γ : ℝ) :
    (toReal (wave D A)).eval (Real.cos γ) * Real.sin γ =
      2 * (rows D : ℝ) * value A γ := by
  rw [wave, table_eval hb, local_value, mul_assoc, Finset.sum_mul]
  have h (p : Triple n) :
      (𝔼 x : Row A p, signed x * (toReal (waveRow (freq x))).eval (Real.cos γ)) * Real.sin γ =
        𝔼 x : Row A p, signed x * Real.sin (↑(freq x) * γ) := by
    simp only [Fintype.expect_eq_sum_div_card, div_mul_eq_mul_div, Finset.sum_mul,
      mul_assoc, row_wave]
  rw [Finset.sum_congr rfl (fun p _ => h p)]
  ring

/-- The integer derivative evaluates to the original physical derivative
times the common denominator. -/
theorem slope_eval (hb : A.BoundedOccurrence D) (γ : ℝ) :
    (toReal (slope D A)).eval (Real.cos γ) =
      2 * (rows D : ℝ) * (critical A).eval (Real.cos γ) := by
  rw [slope, table_eval hb, critical, eval_mul, eval_C, eval_finsetSum]
  simp only [row_slope, part_eval, mul_assoc]
  ring

/-- The derivative is nonzero on every nonempty input. -/
theorem slope_initial (hb : A.BoundedOccurrence D) :
    (toReal (slope D A)).eval 1 = rows D * (A.numEquations : ℝ) := by
  have h := slope_eval hb 0
  rw [Real.cos_zero, initial] at h
  rw [h]
  ring

/-- Rank absolute gains with the single polynomial in t = cos γ. -/
theorem square_eval (hb : A.BoundedOccurrence D) (γ : ℝ) :
    (toReal (square D A)).eval (Real.cos γ) =
      (2 * (rows D : ℝ) * value A γ) ^ 2 := by
  rw [← wave_eval hb, square, toReal, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_pow,
    eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_pow,
    ← eq_sub_of_add_eq (Real.sin_sq_add_cos_sq γ)]
  unfold toReal
  ring

end Qatlib.Papers.QAOABddOcc14.MainResults.ExactAngle
