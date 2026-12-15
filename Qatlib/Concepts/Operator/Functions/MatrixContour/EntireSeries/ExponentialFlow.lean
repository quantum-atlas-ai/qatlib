/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Operator.Functions.MatrixContour.EntireSeries.MatrixPowerSeries
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Entire exponential and the matrix initial-value equation

The reciprocal-factorial coefficients produce the operator-norm matrix
exponential. Its evaluation along a complex time line solves the
constant-coefficient matrix differential equation with arbitrary
initial matrix data. Uniqueness follows by differentiating the
solution after multiplication by the inverse exponential.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Qatlib.Concepts.MatrixContour.EntireSeries

open NormedSpace Set
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The exponential coefficients converge absolutely at every radius. -/
def exponentialCoefficients : EntireCoefficients where
  coeff n := ((n.factorial : ℂ))⁻¹
  summable_norm_mul_pow r _ := by
    simpa only [norm_inv, Complex.norm_natCast, div_eq_mul_inv, mul_comm] using
      Real.summable_pow_div_factorial r

/-- Evaluating the entire exponential series yields the ordinary
operator-norm matrix exponential. -/
theorem matrix_series_exponential_eq (A : Matrix ι ι ℂ) :
    exponentialCoefficients.matrixValue A = exp A :=
  (congrFun (NormedSpace.exp_eq_tsum ℂ) A).symm

/-- At time zero the exponential flow returns the prescribed initial matrix. -/
theorem matrix_exponential_initial (A X₀ : Matrix ι ι ℂ) :
    exponentialCoefficients.matrixValue ((0 : ℂ) • A) * X₀ = X₀ := by
  rw [matrix_series_exponential_eq, zero_smul, NormedSpace.exp_zero, one_mul]

/-- The entire-series flow is differentiable with derivative given
by left multiplication by its constant generator. -/
theorem hasDerivAt_matrix_exponential_flow (A X₀ : Matrix ι ι ℂ) (t : ℂ) :
    HasDerivAt (fun s : ℂ => exponentialCoefficients.matrixValue (s • A) * X₀)
      (A * (exponentialCoefficients.matrixValue (t • A) * X₀)) t := by
  simpa only [matrix_series_exponential_eq, mul_assoc] using
    (hasDerivAt_exp_smul_const' A t).mul_const X₀

/-- Every globally differentiable solution of the constant-coefficient
matrix equation is the entire exponential flow of its initial data. -/
theorem matrix_exponential_flow_unique (A : Matrix ι ι ℂ)
    (X : ℂ → Matrix ι ι ℂ) (hX : ∀ t, HasDerivAt X (A * X t) t) (t : ℂ) :
    X t = exponentialCoefficients.matrixValue (t • A) * X 0 := by
  let Y (s : ℂ) := exp ((-s) • A) * X s
  have hY (s : ℂ) : HasDerivAt Y 0 s := by
    have hE : HasDerivAt (fun z : ℂ => exp ((-z) • A)) (-(exp ((-s) • A) * A)) s := by
      simpa only [smul_neg, neg_smul, mul_neg] using hasDerivAt_exp_smul_const (-A) s
    have h := hE.mul (hX s)
    convert h using 1
    simp [mul_assoc]
  have hconst : EqOn Y (fun _ => X 0) (univ : Set ℂ) := by
    refine isOpen_univ.eqOn_of_deriv_eq isPreconnected_univ
      (fun s _ => (hY s).differentiableAt.differentiableWithinAt)
      (differentiableOn_const (X 0)) ?_ (mem_univ (0 : ℂ)) ?_
    · intro s _
      rw [(hY s).deriv, deriv_const]
    · simp [Y, NormedSpace.exp_zero]
  have hInv : exp (t • A) * exp ((-t) • A) = 1 := by
    let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℂ _
    have hcomm : Commute (t • A) ((-t) • A) := by
      rw [neg_smul]
      exact (Commute.refl (t • A)).neg_right
    rw [← exp_add_of_commute hcomm, ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  rw [matrix_series_exponential_eq]
  calc
    X t = (exp (t • A) * exp ((-t) • A)) * X t := by rw [hInv, one_mul]
    _ = exp (t • A) * Y t := mul_assoc _ _ _
    _ = _ := by rw [hconst (mem_univ t)]

end Qatlib.Concepts.MatrixContour.EntireSeries
