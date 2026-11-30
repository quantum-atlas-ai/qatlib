/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.LinNonunitary25.MainResults.GaussianKernelBounds
import Qatlib.Papers.LinNonunitary25.MainResults.SymmetricNormalization
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Gaussian LCHS and preparation consumers

Exercise the Gaussian kernel with positive width, shift, cutoff and evolution
time on two noncommuting Hermitian matrices, and normalize a perturbed real
two-component state. The kernel itself supplies the continuous factors.
-/

set_option warningAsError true

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
open Qatlib.Papers.LinNonunitary25.MainResults
open Qatlib.Papers.LinNonunitary25.MainResults

noncomputable section

private def kernel (x : ℝ) : ℂ := hatF2 (x : ℂ) 2 1

private def factor (x : ℝ) : ℝ := Real.sqrt ‖kernel x‖

example : Integrable kernel ∧ alphaInfty kernel ≤ Real.exp 1 :=
  gaussian_kernel_integrable_and_mass_le 2 1

example : MemLp factor 2 ∧ (∀ x, ‖factor x‖ * ‖factor x‖ = ‖kernel x‖) ∧
    Real.sqrt (∫ x, (factor x) ^ 2) * Real.sqrt (∫ x, (factor x) ^ 2) = ∫ x, ‖kernel x‖ :=
  symmetric_kernel_factorization_attains_l1 kernel (gaussian_kernel_integrable_and_mass_le 2 1).1

example : (∫ x, ‖kernel x‖) ≤
    Real.sqrt (∫ x, ((2 : ℝ) * factor x) ^ 2) * Real.sqrt (∫ x, (factor x / 2) ^ 2) := by
  obtain ⟨hm, hp, _⟩ :=
    symmetric_kernel_factorization_attains_l1 kernel (gaussian_kernel_integrable_and_mass_le 2 1).1
  change MemLp factor 2 at hm
  change ∀ x, ‖factor x‖ * ‖factor x‖ = ‖kernel x‖ at hp
  refine kernel_factorization_l1_le_l2_product kernel (fun x => 2 * factor x)
    (fun x => factor x / 2) (hm.const_mul 2) ?_ ?_
  · simpa only [div_eq_mul_inv, mul_comm] using hm.const_mul (2⁻¹ : ℝ)
  · intro x
    rw [norm_mul, norm_div, ← hp x]
    norm_num
    ring_nf
    exact sq_abs _

example : (Real.sqrt (2 * Real.pi))⁻¹ *
    (∫ x : ℝ, ‖hatF2 ((x : ℂ) - 8 * Complex.I) 2 1‖) ≤ Real.exp (-3) := by
  have h := (gaussian_kernel_shifted_mass_le 2 1 (by norm_num)).2
  norm_num at h ⊢
  exact h

private def damping : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0

private def mixing : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = j then 0 else 1

example : ‖lchsOperatorInfty kernel (fun _ => damping) (fun _ => mixing) 1 -
    lchsOperator kernel (fun _ => damping) (fun _ => mixing) 8 1‖ ≤ Real.exp (-3) := by
  have hh : damping.IsHermitian ∧ mixing.IsHermitian := by
    constructor <;> apply Matrix.ext <;> intro i j <;>
      fin_cases i <;> fin_cases j <;> simp [damping, mixing, Matrix.conjTranspose_apply]
  have h := gaussian_lchs_spectral_truncation (fun _ => damping) (fun _ => mixing)
    continuous_const continuous_const 1 (by norm_num) (fun _ _ => hh) 2 1 8 (by norm_num)
  norm_num [kernel] at h ⊢
  exact h

private def target : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

private def approximant : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 8]

example : approximant ≠ 0 ∧ ‖‖approximant‖⁻¹ • approximant - target‖ ≤
    2 * Real.sqrt (2 : ℝ) * (1 / 8) := by
  have hs : Real.sqrt (2 : ℝ) ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  refine normalized_vector_error_le_of_coordinate_error 2 approximant target (1 / 8)
    (by norm_num) ((mul_le_mul_of_nonneg_right hs (by norm_num)).trans (by norm_num)) ?_ ?_
  · rw [EuclideanSpace.norm_eq]
    norm_num [target, PiLp.toLp_apply, Fin.sum_univ_two]
  · intro j
    fin_cases j <;> norm_num [approximant, target, PiLp.toLp_apply]

#print axioms kernel_factorization_l1_le_l2_product
#print axioms symmetric_kernel_factorization_attains_l1
#print axioms normalized_vector_error_le_of_coordinate_error
#print axioms gaussian_kernel_integrable_and_mass_le
#print axioms gaussian_kernel_shifted_mass_le
#print axioms gaussian_lchs_spectral_truncation
