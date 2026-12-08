/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AncilFreeClfT14.MainResults.CoreModel
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Operator error of a determinant-one synthesis candidate

The Euclidean operator norm of the matrix difference in §7 is computed
from the leading entry and the normalization equation.
-/

set_option autoImplicit false
set_option warningAsError true

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.AncilFreeClfT14.MainResults

namespace Qatlib.Papers.AncilFreeClfT14.MainResults

/-- The Gram matrix of the determinant-one form is the squared
coordinate mass times the identity, including unnormalized entries. -/
theorem ut_gram (u t : ℂ) :
    (UTForm.mat ⟨u,t⟩)ᴴ * UTForm.mat ⟨u,t⟩ =
      ((Complex.normSq u + Complex.normSq t : ℝ) : ℂ) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [UTForm.mat, Matrix.mul_apply, Fin.sum_univ_two] <;>
    apply Complex.ext <;>
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring

/-- The standard Euclidean operator norm of the source matrix form has
square equal to the sum of the two squared moduli. -/
theorem ut_norm_sq (u t : ℂ) :
    ‖UTForm.mat ⟨u,t⟩‖ ^ 2 = Complex.normSq u + Complex.normSq t := by
  have h : ‖(UTForm.mat ⟨u,t⟩)ᴴ * UTForm.mat ⟨u,t⟩‖ = ‖UTForm.mat ⟨u,t⟩‖ ^ 2 :=
    by simpa only [pow_two, Matrix.star_eq_conjTranspose] using CStarRing.norm_star_mul_self (x := UTForm.mat ⟨u,t⟩)
  rw [ut_gram, norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))] at h
  exact h.symm

/-- The rotation is the determinant-one form with zero off-diagonal entry. -/
theorem rz_ut (θ : ℝ) :
    Rz θ = UTForm.mat ⟨Complex.exp (-(θ : ℂ) * Complex.I / 2), 0⟩ := by
  have hc : starRingEnd ℂ (Complex.exp (-(θ : ℂ) * Complex.I / 2)) =
      Complex.exp ((θ : ℂ) * Complex.I / 2) := by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_ofNat,
      neg_mul_neg]
  simp only [Rz, UTForm.mat, map_zero, neg_zero, hc]

/-- Subtraction acts entrywise on the two parameters of the source matrix. -/
theorem ut_sub (U V : UTForm) :
    U.mat - V.mat = UTForm.mat ⟨U.u - V.u, U.t - V.t⟩ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [UTForm.mat, sub_eq_add_neg, add_comm]

/-- The exact squared operator error for the candidate in source (12)
is its leading-entry error plus its off-diagonal squared modulus. -/
theorem rz_error_sq (θ : ℝ) (U : UTForm) :
    ‖Rz θ - U.mat‖ ^ 2 =
      Complex.normSq (U.u - Complex.exp (-(θ : ℂ) * Complex.I / 2)) +
        Complex.normSq U.t := by
  rw [rz_ut, ut_sub, ut_norm_sq]
  dsimp
  rw [zero_sub, Complex.normSq_neg, ← Complex.normSq_neg (U.u - _), neg_sub]


/-- Under the source normalization equation, the approximation tolerance
is equivalent to a half-plane constraint on the leading entry. -/
theorem rz_error_le_iff (θ ε : ℝ) (hε : 0 ≤ ε) (U : UTForm)
    (hU : Complex.normSq U.u + Complex.normSq U.t = 1) :
    ‖Rz θ - U.mat‖ ≤ ε ↔
      1 - ε ^ 2 / 2 ≤ (U.u * starRingEnd ℂ (Complex.exp (-(θ : ℂ) * Complex.I / 2))).re := by
  have hz : Complex.normSq (Complex.exp (-(θ : ℂ) * Complex.I / 2)) = 1 := by
    have harg : -(θ : ℂ) * Complex.I / 2 = ((-(θ / 2) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, ← Complex.sq_norm, Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [← sq_le_sq₀ (norm_nonneg (Rz θ - U.mat)) hε, rz_error_sq, Complex.normSq_sub, hz]
  constructor <;> intro h <;> linarith


end Qatlib.Papers.AncilFreeClfT14.MainResults
