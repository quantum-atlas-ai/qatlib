/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Qatlib.Papers.LinNonlinDE22.MainResults.HomogeneousTaylor
import Qatlib.Papers.LinNonlinDE22.MainResults.PaddedHistory

/-!
# Euclidean consumers of the Taylor and padded-history estimates

A two-dimensional dissipative generator tests the spectral and homogeneous error bounds.
A separate two-slot trajectory tests the Born probability with nonzero approximation error.
-/

set_option autoImplicit false
set_option warningAsError true

open NormedSpace (exp)
open Qatlib.Papers.LinNonlinDE22.MainResults

namespace QatlibTests.LinNonlinDE22TaylorHistory

private abbrev State := EuclideanSpace ℂ (Fin 2)

/-- The scaled generator is minus the identity on two complex amplitudes. -/
private noncomputable def generator : State →L[ℂ] State :=
  algebraMap ℝ (State →L[ℂ] State) (-1)

/-- Both entries of the initial Euclidean state are nonzero. -/
private noncomputable def initial : State := WithLp.toLp 2 fun _ => (1 : ℂ)

/-- The dissipative step is nonzero and saturates the unit spectral-norm limit. -/
private theorem generator_norm : ‖generator‖ = 1 := by
  rw [generator, Algebra.algebraMap_eq_smul_one, norm_smul, norm_one]
  norm_num

/-- Degree five meets the factorial cutoff for two steps at relative tolerance one half. -/
private theorem cutoff : (2 : ℝ) * Real.exp 1 ^ 3 ≤ (1 / 2) * ((6 : ℕ).factorial : ℝ) := by
  have h := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 3
  norm_num [Nat.factorial] at *
  linarith

example : ‖exp generator - taylorStep generator 5‖ ≤ Real.exp 1 / 720 := by
  simpa [Nat.factorial] using norm_exp_sub_taylor_step_le generator 5 generator_norm.le

example : ‖(exp generator - taylorStep generator 5) * exp (-generator)‖ ≤ Real.exp 1 ^ 2 / 720 := by
  simpa [Nat.factorial] using norm_relative_taylor_step_error_le generator 5 generator_norm.le

example : ‖(exp generator ^ 2 - taylorStep generator 5 ^ 2) * exp (-generator) ^ 2‖ ≤
    (Real.exp 1 - 1) * (2 * (Real.exp 1 ^ 2 / 720)) := by
  have h := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 2
  have hm : (2 : ℝ) * (Real.exp 1 ^ 2 / ((6 : ℕ).factorial : ℝ)) ≤ 1 := by
    norm_num [Nat.factorial] at *
    linarith
  simpa [Nat.factorial] using
    norm_relative_taylor_powers_error_le generator 5 2 generator_norm.le hm 2 le_rfl

example : ∀ j : ℕ, j ≤ 2 → ‖taylorStep generator 5 ^ j‖ ≤ (3 : ℝ) / 2 := by
  let _ : NormedAlgebra ℚ (State →L[ℂ] State) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hC (j : ℕ) (_ : j ≤ 2) : ‖exp generator ^ j‖ ≤ 1 := by
    rw [generator, ← NormedSpace.exp_nsmul, ← map_nsmul,
      ← NormedSpace.algebraMap_exp_comm, Algebra.algebraMap_eq_smul_one, norm_smul,
      norm_one, mul_one, ← Real.exp_eq_exp_ℝ, Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_one_iff.mpr
    rw [nsmul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by norm_num)
  intro j hj
  have h := norm_taylor_powers_le generator 5 2 generator_norm.le
    (by norm_num : (1 / 2 : ℝ) ≤ 1) cutoff hC j hj
  have hconst : (1 : ℝ) * (1 + 1 / 2) = 3 / 2 := by norm_num
  simpa only [hconst] using h

example : ‖exp (2 • generator) initial - (taylorStep generator 5 ^ 2) initial‖ ≤
    (1 / 2) * ‖exp (2 • generator) initial‖ :=
  norm_homogeneous_solution_error_le generator initial 5 2 generator_norm.le
    (by norm_num) cutoff 2 le_rfl

example : (1 : ℝ) / 18 ≤ paddedSuccessProbability (m := 2)
    (fun _ => (3 / 2 : ℂ)) (1 / 2 : ℂ) := by
  have hν (r : ℝ) : ‖(r : ℂ)‖ = |r| := Complex.norm_real _
  have h₁ : ‖(1 : ℂ)‖ = 1 := norm_one
  have h₂ : ‖(1 : ℂ) - 3 / 2‖ = 1 / 2 := by
    rw [show (1 : ℂ) - 3 / 2 = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by norm_num, hν]
    norm_num
  have h₃ : ‖(1 : ℂ) - 1 / 2‖ = 1 / 2 := by
    rw [show (1 : ℂ) - 1 / 2 = ((1 / 2 : ℝ) : ℂ) by norm_num, hν]
    norm_num
  simpa [h₁] using padded_success_probability_ge (m := 2) (by decide)
    (fun _ => (1 : ℂ)) (fun _ => (3 / 2 : ℂ)) (1 : ℂ) (1 / 2 : ℂ)
    (M := 1) (δ := 1 / 2) (by simp) (by simp) le_rfl (by simp)
    (by simp [h₂]) (by simpa only [h₁, mul_one] using h₃.le)

#print axioms norm_exp_sub_taylor_step_le
#print axioms norm_relative_taylor_step_error_le
#print axioms norm_relative_taylor_powers_error_le
#print axioms norm_taylor_powers_le
#print axioms norm_homogeneous_solution_error_le
#print axioms padded_success_probability_ge

end QatlibTests.LinNonlinDE22TaylorHistory
