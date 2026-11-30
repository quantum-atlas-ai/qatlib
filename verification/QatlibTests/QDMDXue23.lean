/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QDMDXue23.MainResults.EigenvaluePerturbation
import Qatlib.Papers.QDMDXue23.MainResults.ModeFidelity
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# DMD spectrum and fidelity consumer tests

The spectral tests use a two-dimensional nonorthogonal eigenbasis and a nonzero perturbation
of a matrix with distinct eigenvalues. The fidelity tests use two different unit vectors
with absolute overlap `3/5`.
-/

set_option warningAsError true
set_option autoImplicit false

namespace QatlibTests.QDMDXue23

open Qatlib.Papers.QDMDXue23
open Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

/-- A unit-column eigenbasis with nonzero overlap `3/5`. -/
private noncomputable def eigenbasis : Matrix (Fin 2) (Fin 2) ℂ := !![1, 3/5; 0, 4/5]

/-- The Gram matrix for the tilted basis has unit diagonal. -/
private theorem gram_diag (i : Fin 2) : (eigenbasisᴴ * eigenbasis) i i = 1 := by
  fin_cases i <;>
    norm_num [eigenbasis, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, map_ofNat]

/-- Both off-diagonal entries of the Gram matrix have absolute value `3/5`. -/
private theorem gram_off (i j : Fin 2) (h : i ≠ j) :
    ‖(eigenbasisᴴ * eigenbasis) i j‖ ≤ (3/5 : ℝ) := by
  fin_cases i <;> fin_cases j
  all_goals
    first
    | exact (h rfl).elim
    | norm_num [eigenbasis, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        map_ofNat, norm_div]

example : IsUnit eigenbasis ∧
    ‖eigenbasis‖ * ‖eigenbasis⁻¹‖ ≤ Real.sqrt 2 / (1 - (3/5) * (2 - 1)) := by
  simpa using condition_number_le_of_gram_overlap eigenbasis gram_diag gram_off (by norm_num)

/-- The exact reduced operator has eigenvalues `1` and `2` in the chosen eigenbasis. -/
private noncomputable def exactOperator : Matrix (Fin 2) (Fin 2) ℂ := !![1, 3/4; 0, 2]

/-- The sampled operator shifts the second exact eigenvalue by `1/4`. -/
private noncomputable def sampledOperator : Matrix (Fin 2) (Fin 2) ℂ := !![1, 3/4; 0, 9/4]

example : ∃ i : Fin 2, ‖(9/4 : ℂ) - (![1, 2] : Fin 2 → ℂ) i‖ ≤
    (Real.sqrt 2 / (1 - (3/5) * (2 - 1))) * ‖sampledOperator - exactOperator‖ := by
  have hw : exactOperator * eigenbasis = eigenbasis * diagonal (![1, 2] : Fin 2 → ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [exactOperator, eigenbasis, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]
  have hb : (9/4 : ℂ) ∈ spectrum ℂ sampledOperator := by
    rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := (![3, 5] : Fin 2 → ℂ)) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      funext i
      fin_cases i <;>
        norm_num [sampledOperator, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · intro h
      have he := congr_fun h 0
      norm_num at he
  simpa using exists_eigenvalue_dist_le_of_gram_overlap exactOperator sampledOperator eigenbasis ![1, 2]
    gram_diag gram_off (by norm_num) hw (9/4) hb

/-- The first state is the first coordinate unit vector. -/
private def x : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]

/-- The second state has two nonzero coordinates. -/
private noncomputable def y : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![3/5, 4/5]

/-- The first state has Euclidean norm one. -/
private theorem norm_x : ‖x‖ = 1 := by
  norm_num [EuclideanSpace.norm_eq, x, Fin.sum_univ_two]

/-- The second state has Euclidean norm one. -/
private theorem norm_y : ‖y‖ = 1 := by
  norm_num [EuclideanSpace.norm_eq, y, Fin.sum_univ_two, norm_div]

/-- The two unit vectors have absolute overlap `3/5`. -/
private theorem overlap_xy : ‖⟪x, y⟫_ℂ‖ = (3/5 : ℝ) := by
  norm_num [PiLp.inner_apply, RCLike.inner_apply, x, y, Fin.sum_univ_two, norm_div]

example : ∃ θ : ℝ, ‖x - Complex.exp (θ * Complex.I) • (Complex.I • y)‖ ^ 2 = 4/5 := by
  have hy : ‖Complex.I • y‖ = 1 := by simp [norm_smul, norm_y]
  obtain ⟨θ, hθ⟩ := exists_phase_norm_sub_sq_eq x (Complex.I • y) norm_x hy
  refine ⟨θ, ?_⟩
  rw [hθ, inner_smul_right, norm_mul, Complex.norm_I, one_mul, overlap_xy]
  norm_num

example : ∃ θ : ℝ, ‖x - Complex.exp (θ * Complex.I) • y‖ ≤ Real.sqrt (2 * (16/25)) :=
  exists_phase_norm_sub_le_of_sq_overlap x y norm_x norm_y (by rw [overlap_xy]; norm_num)

example : 1 - (2/5 : ℝ) ≤ ‖⟪x, y⟫_ℂ‖ := by
  apply overlap_ge_one_sub_of_phase_norm_sub_sq_le x y norm_x norm_y (θ := 0)
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
  rw [norm_sub_sq (𝕜 := ℂ), norm_x, norm_y]
  change 1 ^ 2 - 2 * (⟪x, y⟫_ℂ).re + 1 ^ 2 ≤ 2 * (2/5)
  norm_num [PiLp.inner_apply, RCLike.inner_apply, x, y, Fin.sum_univ_two, Complex.div_re]

example (θ : ℝ) : 1/5 < ‖x - Complex.exp (θ * Complex.I) • y‖ ^ 2 := by
  by_contra! h
  have hoverlap := overlap_ge_one_sub_of_phase_norm_sub_sq_le x y norm_x norm_y
    (ε := 1/10) (θ := θ) (by linarith)
  rw [overlap_xy] at hoverlap
  norm_num at hoverlap

#print axioms condition_number_le_of_gram_overlap
#print axioms exists_eigenvalue_dist_le_of_gram_overlap
#print axioms exists_phase_norm_sub_sq_eq
#print axioms exists_phase_norm_sub_le_of_sq_overlap
#print axioms overlap_ge_one_sub_of_phase_norm_sub_sq_le

end QatlibTests.QDMDXue23
