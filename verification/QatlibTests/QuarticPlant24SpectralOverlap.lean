/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QuarticPlant24.MainResults.KikuchiSpectralOverlap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Consumer checks for Kikuchi Rayleigh values and cutoff mass

The signed matching has two vertices with opposite spins and a nonzero edge.
The spectral test uses a two-level Hermitian matrix and a vector with equal weight
on both levels, so the cutoff test has a positive and non-unit lower bound.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.QuarticPlant24.MainResults
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

namespace QatlibTests.QuarticPlant24SpectralOverlap

/-- Opposite spins on the two variables of a single clause. -/
private def spins (i : Fin 2) : ℝ := if i = 0 then 1 else -1

/-- A signed edge of magnitude three, supported on the unique two-element clause. -/
private def weights (S : Finset (Fin 2)) : ℝ := if S = Finset.univ then -3 else 0

local instance : Nonempty (KikuchiVertex (Fin 2) 1) :=
  ⟨⟨{0}, by simp⟩⟩

/-- Both spins have square one. -/
private theorem spins_sq (i : Fin 2) : spins i ^ 2 = 1 := by
  unfold spins
  split <;> norm_num

example : ‖plantedVector 1 spins‖ = 1 := norm_planted_vector spins_sq

example : (kikuchiMatrix 1 weights).IsHermitian :=
  is_hermitian_kikuchi_matrix 1 weights

example :
    ⟪plantedVector 1 spins, (kikuchiMatrix 1 weights).toEuclideanLin (plantedVector 1 spins)⟫ = 3 := by
  rw [planted_rayleigh_eq_matching_sum spins_sq]
  have hc : Fintype.card (KikuchiVertex (Fin 2) 1) = 2 := by decide
  have hm : matchingCount 1 (Finset.univ : Finset (Fin 2)) = 2 := by decide
  rw [hc, Finset.sum_eq_single Finset.univ]
  · norm_num [hm, weights, spinParity, Fin.prod_univ_two, spins]
  · intro S _ hS
    simp [weights, hS]
  · simp

/-- Two distinct spectral levels, separated by an eigenvalue gap of two. -/
private def levels : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun i => if i = 0 then 2 else 0

/-- A non-eigenvector carrying equal mass on the two levels. -/
private noncomputable def mixed : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun _ => (Real.sqrt 2)⁻¹

/-- A real diagonal matrix is Hermitian. -/
private theorem levels_hermitian : levels.IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [levels, Matrix.diagonal]

/-- The probe vector has full Euclidean norm one. -/
private theorem mixed_norm : ‖mixed‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]
  norm_num [mixed, Fin.sum_univ_two, inv_pow, Real.sq_sqrt]

/-- The expectation is the average of the eigenvalues two and zero. -/
private theorem mixed_rayleigh : ⟪mixed, levels.toEuclideanLin mixed⟫ = 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, Matrix.toLpLin_apply, WithLp.ofLp_toLp, levels, mixed,
    Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two]
  norm_num
  rw [mul_assoc, ← pow_two, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

example : ∃ i, 1 ≤ levels_hermitian.eigenvalues i := by
  simpa only [mixed_rayleigh] using exists_eigenvalue_ge_rayleigh levels_hermitian mixed mixed_norm

example : (1 : ℝ) / 3 ≤ cutoffMass levels_hermitian (1 / 2) mixed := by
  have hop : ‖levels‖ ≤ 2 := by
    rw [levels, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr (fun i => by split <;> norm_num)
  have hcap (i : Fin 2) : levels_hermitian.eigenvalues i ≤ 2 :=
    (le_abs_self _).trans ((abs_eigenvalue_le_operator_norm levels_hermitian i).trans hop)
  have hmass := cutoff_mass_ge_of_rayleigh levels_hermitian mixed mixed_norm
    (t := 1 / 2) (gap := 1 / 2) (M := 2) (by norm_num) hcap (by rw [mixed_rayleigh]; norm_num)
  convert hmass using 1
  norm_num

#print axioms is_hermitian_kikuchi_matrix
#print axioms norm_planted_vector
#print axioms planted_rayleigh_eq_matching_sum
#print axioms abs_eigenvalue_le_operator_norm
#print axioms exists_eigenvalue_ge_rayleigh
#print axioms cutoff_mass_ge_of_rayleigh

end QatlibTests.QuarticPlant24SpectralOverlap
