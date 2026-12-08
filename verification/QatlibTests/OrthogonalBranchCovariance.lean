module

import Qatlib.Foundations.OrthogonalMean.GramDeficit.OrthogonalBranchCovariance

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Covariance of two successive mixtures of opposite rotations
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.OrthogonalBranchCovariance

open Qatlib.Foundations.OrthogonalMean.GramDeficit
open scoped BigOperators Matrix

/-- Two opposite rotations in the plane spanned by the first and third coordinate axes. -/
private noncomputable def areaRotation (i : Fin 2) : Matrix (Fin 3) (Fin 3) ℝ :=
  if i = 0 then
    !![3 / 5, 0, -4 / 5; 0, 1, 0; 4 / 5, 0, 3 / 5]
  else
    !![3 / 5, 0, 4 / 5; 0, 1, 0; -4 / 5, 0, 3 / 5]

/-- The mean of the two rotations with equal weights. -/
private noncomputable def meanRotation : Matrix (Fin 3) (Fin 3) ℝ :=
  !![3 / 5, 0, 0; 0, 1, 0; 0, 0, 3 / 5]

private theorem areaRotation_orthogonal (i : Fin 2) :
    star (areaRotation i) * areaRotation i = 1 := by
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [areaRotation, Matrix.star_apply, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.one_apply]

private theorem areaRotation_mean :
    (∑ i : Fin 2, (1 / 2 : ℝ) • areaRotation i) = meanRotation := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    norm_num [areaRotation, meanRotation, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply]

/-- Two successive equal mixtures of the opposite rotations accumulate a
covariance of 544/625 in the first coordinate. The second term is
transported by the mean of the first mixture. -/
theorem two_steps_rotation_covariance :
    (∑ j ∈ Finset.range 2, star (meanRotation ^ j) *
      (∑ i : Fin 2, (1 / 2 : ℝ) •
        (star (areaRotation i - meanRotation) * (areaRotation i - meanRotation))) *
      (meanRotation ^ j)) 0 0 = 544 / 625 := by
  have hTotal (_j : ℕ) : (∑ _i : Fin 2, (1 / 2 : ℝ)) = 1 := by
    norm_num [Fin.sum_univ_two]
  have hStep (j : ℕ) :
      meanRotation ^ (j + 1) =
        (∑ i : Fin 2, (1 / 2 : ℝ) • areaRotation i) * meanRotation ^ j := by
    rw [areaRotation_mean, pow_succ']
  have h := orthogonal_product_covariance
    (fun _ => areaRotation) (fun _ _ => (1 / 2 : ℝ)) (fun j => meanRotation ^ j)
    hTotal (fun _ => areaRotation_orthogonal) (pow_zero meanRotation) hStep 2
  have hCov :
      (∑ j ∈ Finset.range 2, star (meanRotation ^ j) *
        (∑ i : Fin 2, (1 / 2 : ℝ) •
          (star (areaRotation i - meanRotation) * (areaRotation i - meanRotation))) *
        (meanRotation ^ j)) = 1 - star (meanRotation ^ 2) * meanRotation ^ 2 := by
    simpa only [areaRotation_mean] using h
  rw [hCov]
  norm_num [meanRotation, pow_two, Matrix.star_apply, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.one_apply, Fin.sum_univ_three]

end QatlibTests.OrthogonalBranchCovariance
