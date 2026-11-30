/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.PrecondQLSA13.MainResults.SparsityBand

/-!
# Consumer checks for the pattern least squares and the spectral disc

A two-by-two fixture with diagonal entries `2` and off-diagonal entries `1` carries the
singleton pattern, the closed-form diagonal coefficient `2/5`, the Frobenius identity, the
disc radius, the condition number bound and the symmetric contraction. A two-entry pattern on a
three-by-three tridiagonal matrix beats the singleton pattern. A three-by-three defect with a
single eigenvalue shows that the symmetric contraction needs its premise: the disc premises
hold, yet the residual operator exceeds the disc radius, while the Frobenius radius still
bounds it.
-/

set_option warningAsError true
set_option autoImplicit false

namespace QatlibTests.SparsityBand

open Qatlib.Papers.PrecondQLSA13.MainResults.SparsityBand
open Matrix
open scoped BigOperators

/-! ### The two-by-two fixture with the singleton pattern -/

/-- The fixture matrix with diagonal entries `2` and off-diagonal entries `1`. -/
private def A2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = j then 2 else 1

/-- The singleton pattern at `k`. -/
private def single (k : Fin 2) : Unit → Fin 2 := fun _ => k

/-- The diagonal coefficient of every row of the fixture: `2 / (4 + 1)`. -/
private noncomputable def coeff : Unit → ℝ := fun _ => 2 / 5

/-- The diagonal preconditioner of the fixture, assembled from the singleton patterns. -/
private noncomputable def M2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun k i => extendPattern (single k) coeff i

/-- The rows of the preconditioner are the extended singleton patterns. -/
private theorem M2_row (k : Fin 2) : M2 k = extendPattern (single k) coeff := rfl

/-- Every row of the fixture is nonzero. -/
private theorem row_ne_zero (k : Fin 2) : ∑ l, (A2 k l) ^ 2 ≠ 0 := by
  fin_cases k <;> norm_num [A2]

/-- The singleton pattern's normal equations hold for the closed-form coefficient `2/5`. -/
private theorem normal2 (k : Fin 2) :
    patternGram A2 (single k) *ᵥ coeff = patternRhs A2 k (single k) := by
  have h := diagonal_normal_equations A2 k (single k) rfl (row_ne_zero k)
  have h' : (fun _ => A2 k k / ∑ l, (A2 k l) ^ 2) = coeff := by
    funext a
    cases a
    fin_cases k <;> norm_num [A2, coeff]
  rw [h'] at h
  exact h

/-- The squared residual of the diagonal coefficient against its identity row is `1/5`. -/
private theorem residual2 (k : Fin 2) :
    residualNormSq A2 (extendPattern (single k) coeff) k = 1 / 5 := by
  rw [normal_equations_residualNormSq A2 k (single k) coeff (normal2 k)]
  fin_cases k <;> norm_num [coeff, single, A2]

/-- The squared residual of the diagonal coefficient against its identity row is `1/5`. -/
private theorem residualM2 (k : Fin 2) : residualNormSq A2 (M2 k) k = 1 / 5 := by
  rw [M2_row k]
  exact residual2 k

/-- The squared residual of the identity coefficient against its identity row is `2`. -/
private theorem identity_residual (k : Fin 2) :
    residualNormSq A2 (extendPattern (single k) (fun _ => 1)) k = 2 := by
  fin_cases k <;>
    norm_num [residualNormSq, residualRow_extendPattern, coeff, single, A2, Fin.sum_univ_two]

/-- The diagonal coefficient beats the identity preconditioner on every row. -/
example (k : Fin 2) :
    residualNormSq A2 (extendPattern (single k) coeff) k <
      residualNormSq A2 (extendPattern (single k) (fun _ => 1)) k := by
  have hle := normal_equations_minimizes A2 k (single k) coeff (normal2 k) (fun _ => 1)
  rw [residual2 k, identity_residual k] at hle ⊢
  exact lt_of_le_of_ne hle (by norm_num)

/-- The residual rows of the diagonal preconditioner are nonzero in every entry. -/
private theorem support2 (k : Fin 2) : residualSupport A2 (M2 k) k = Finset.univ := by
  rw [M2_row k]
  apply Finset.filter_eq_self.mpr
  intro j _
  fin_cases k <;> fin_cases j <;>
    norm_num [residualRow, extendPattern, single, coeff, A2, Fin.sum_univ_two]

/-- At most two entries of each residual row are nonzero. -/
private theorem support2_card (k : Fin 2) : (residualSupport A2 (M2 k) k).card ≤ 2 := by
  rw [support2 k, Finset.card_univ, Fintype.card_fin]

/-- The squared Frobenius norm of `M2 * A2 - 1` is `2/5`: Eq. (10). -/
example : frobeniusSq (M2 * A2 - 1) = 2 / 5 := by
  rw [frobeniusSq_preconditioned]
  simp [residualM2, div_eq_mul_inv]

/-! ### The disc and the condition number on the fixture -/

/-- The vector `(1, 1)` is an eigenvector of `M2 * A2` for the eigenvalue `6/5`. -/
private theorem eigenvector_plus (i : Fin 2) :
    ((M2 * A2) *ᵥ (fun _ => (1 : ℝ))) i = (6 / 5) * (1 : ℝ) := by
  fin_cases i <;>
    norm_num [Matrix.mulVec, dotProduct, Matrix.mul_apply, M2, extendPattern, single, coeff, A2,
      Fin.sum_univ_two]

/-- The complex form of the eigenvector `(1, 1)`. -/
private theorem eigenvector_plusC (i : Fin 2) :
    (∑ l, (((M2 * A2) i l : ℝ) : ℂ) * (fun _ => (1 : ℂ)) l) = (6 / 5 : ℂ) * (fun _ => (1 : ℂ)) i := by
  fin_cases i <;>
    norm_num [Matrix.mul_apply, M2, extendPattern, single, coeff, A2, Fin.sum_univ_two]

/-- The vector `(1, -1)`. -/
private def alt : Fin 2 → ℝ := ![1, -1]

/-- The vector `(1, -1)` is an eigenvector of `M2 * A2` for the eigenvalue `2/5`. -/
private theorem eigenvector_minus (i : Fin 2) : ((M2 * A2) *ᵥ alt) i = (2 / 5) * alt i := by
  fin_cases i <;>
    norm_num [Matrix.mulVec, dotProduct, Matrix.mul_apply, M2, extendPattern, single, coeff, A2,
      alt, Fin.sum_univ_two]

/-- The row deviations of `M2 * A2` are the residuals of the preconditioner rows. -/
private theorem row_dev2 (k : Fin 2) :
    rowDeviationSq (M2 * A2) k ≤ (Real.sqrt (1 / 5)) ^ 2 := by
  have h1 : rowDeviationSq (M2 * A2) k = residualNormSq A2 (M2 k) k := by
    simp only [rowDeviationSq, residualNormSq, rowDeviation_mulVec_left]
  rw [h1, residualM2 k, Real.sq_sqrt (by norm_num)]

/-- The row supports of `M2 * A2` are the residual supports of the preconditioner rows. -/
private theorem row_support2 (k : Fin 2) : (rowDeviationSupport (M2 * A2) k).card ≤ 2 := by
  have h1 : rowDeviationSupport (M2 * A2) k = residualSupport A2 (M2 k) k := by
    simp only [rowDeviationSupport, residualSupport, rowDeviation_mulVec_left]
  rw [h1]
  exact support2_card k

/-- The disc radius is below one. -/
private theorem radius_lt : Real.sqrt 2 * Real.sqrt (1 / 5) < 1 := by
  rw [show Real.sqrt 2 * Real.sqrt (1 / 5) = Real.sqrt ((2 : ℝ) * (1 / 5)) from
    (Real.sqrt_mul (by norm_num) _).symm]
  exact (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)

/-- Eq. (12): the complex eigenvalue `6/5` of `M2 * A2` lies within `√2 √(1/5)` of `1`. -/
example : ‖(6 / 5 : ℂ) - 1‖ ≤ Real.sqrt 2 * Real.sqrt (1 / 5) :=
  preconditioned_eigenvalue_disc M2 A2 (by
    intro h
    have h0 := congrFun h 0
    norm_num at h0) eigenvector_plusC 2 (Real.sqrt (1 / 5)) (Real.sqrt_nonneg _)
    (fun k => by rw [residualM2 k, Real.sq_sqrt (by norm_num)])
    support2_card

/-- The disc bounds the real eigenvalue `6/5` of the fixture. -/
private theorem band_plus : |(6 / 5 : ℝ) - 1| ≤ Real.sqrt 2 * Real.sqrt (1 / 5) :=
  real_eigenvalue_band (B := M2 * A2) (μ := 6 / 5) (v := fun _ => (1 : ℝ))
    (by
      intro h
      have h0 := congrFun h 0
      norm_num at h0)
    (by
      funext i
      rw [eigenvector_plus i]
      simp)
    2 (Real.sqrt (1 / 5)) (Real.sqrt_nonneg _) row_dev2 row_support2

/-- The disc bounds the real eigenvalue `2/5` of the fixture. -/
private theorem band_minus : |(2 / 5 : ℝ) - 1| ≤ Real.sqrt 2 * Real.sqrt (1 / 5) :=
  real_eigenvalue_band (B := M2 * A2) (μ := 2 / 5) (v := alt)
    (by
      intro h
      have h0 := congrFun h 1
      norm_num [alt] at h0)
    (by
      funext i
      rw [eigenvector_minus i]
      simp)
    2 (Real.sqrt (1 / 5)) (Real.sqrt_nonneg _) row_dev2 row_support2

/-- Eq. (12) on the pair of eigenvalues: `6/5` over `2/5` is at most `(1 + ρ) / (1 − ρ)`. -/
example :
    (6 / 5 : ℝ) / (2 / 5) ≤
      (1 + Real.sqrt 2 * Real.sqrt (1 / 5)) / (1 - Real.sqrt 2 * Real.sqrt (1 / 5)) := by
  have h0 := radius_lt
  have h1 := band_minus
  have h2 := band_plus
  rw [abs_le] at h1 h2
  exact Qatlib.Papers.PrecondQLSA13.MainResults.TotalCostShape.eigenBandKappa _ _ _ _
    (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num)

/-- The preconditioned matrix is symmetric. -/
private theorem M2A2_symm : (M2 * A2).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, M2, extendPattern, single, coeff, A2, Fin.sum_univ_two]

/-- Eq. (12) bounds the spectral condition number of the fixture by
`(1 + √2 √(1/5)) / (1 − √2 √(1/5))`. -/
example :
    Finset.sup' Finset.univ Finset.univ_nonempty
        (Matrix.isHermitian_iff_isSymm.mpr M2A2_symm).eigenvalues /
      Finset.inf' Finset.univ Finset.univ_nonempty
        (Matrix.isHermitian_iff_isSymm.mpr M2A2_symm).eigenvalues ≤
      (1 + Real.sqrt 2 * Real.sqrt (1 / 5)) / (1 - Real.sqrt 2 * Real.sqrt (1 / 5)) :=
  preconditioned_condition_number M2 A2 M2A2_symm 2 (Real.sqrt (1 / 5)) (Real.sqrt_nonneg _)
    (fun k => by rw [residualM2 k, Real.sq_sqrt (by norm_num)])
    support2_card radius_lt

/-! ### Contractions on the fixture -/

/-- The residual operator of the fixture contracts every vector by the disc radius. -/
example (v : Fin 2 → ℝ) :
    ∑ i, ((1 - M2 * A2) *ᵥ v) i ^ 2 ≤ (Real.sqrt 2 * Real.sqrt (1 / 5)) ^ 2 * ∑ i, v i ^ 2 :=
  preconditioned_contraction M2 A2 M2A2_symm 2 (Real.sqrt (1 / 5)) (Real.sqrt_nonneg _)
    (fun k => by rw [residualM2 k, Real.sq_sqrt (by norm_num)])
    support2_card v

/-- On the eigenvector `(1, -1)` the residual operator acts by `3/5`: the squared length
of its image is `18/25`. -/
private theorem residual_alt : ∑ i, ((1 - M2 * A2) *ᵥ alt) i ^ 2 = 18 / 25 := by
  norm_num [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, M2,
    extendPattern, single, coeff, A2, alt, Fin.sum_univ_two]

/-- The contraction bound is not vacuous on that vector: `18/25 < 4/5`. -/
example :
    (18 / 25 : ℝ) < (Real.sqrt 2 * Real.sqrt (1 / 5)) ^ 2 * ∑ i, (alt i) ^ 2 := by
  rw [show Real.sqrt 2 * Real.sqrt (1 / 5) = Real.sqrt ((2 : ℝ) * (1 / 5)) from
    (Real.sqrt_mul (by norm_num) _).symm, show (2 : ℝ) * (1 / 5) = 2 / 5 by ring,
    Real.sq_sqrt (by norm_num)]
  norm_num [alt, Fin.sum_univ_two]

/-- The Frobenius radius `2/5` bounds the same instance without symmetry. -/
example (v : Fin 2 → ℝ) :
    ∑ i, ((1 - M2 * A2) *ᵥ v) i ^ 2 ≤ frobeniusSq (M2 * A2 - 1) * ∑ i, v i ^ 2 :=
  frobenius_contraction M2 A2 v

/-! ### A two-entry pattern beats the singleton pattern -/

/-- The three-by-three tridiagonal matrix with diagonal entries `2`. -/
private def A3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    if i = j then 2 else if (j : ℕ) = (i : ℕ) + 1 then 1 else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0

/-- The pattern selecting the first two rows. -/
private def two : Fin 2 → Fin 3 := ![0, 1]

/-- The Gram matrix of the first two rows of `A3`: `5` and `6` on the diagonal, `4` off it. -/
private theorem gram3 (a b : Fin 2) :
    patternGram A3 two a b = if a = 0 then if b = 0 then 5 else 4 else if b = 0 then 4 else 6 := by
  fin_cases a <;> fin_cases b <;> norm_num [patternGram, two, A3, Fin.sum_univ_three]

/-- The right-hand side for the identity row `0` is `(2, 1)`. -/
private theorem rhs3 (a : Fin 2) : patternRhs A3 0 two a = if a = 0 then 2 else 1 := by
  fin_cases a <;> norm_num [patternRhs, two, A3]

/-- The normal-equation solution over the two-entry pattern for the identity row `0`. -/
private noncomputable def c2 : Fin 2 → ℝ := ![4 / 7, -3 / 14]

/-- The two-entry pattern satisfies the normal equations for the identity row `0`. -/
private theorem normal3 : patternGram A3 two *ᵥ c2 = patternRhs A3 0 two := by
  funext a
  fin_cases a <;>
    norm_num [Matrix.mulVec, dotProduct, gram3, rhs3, c2, Fin.sum_univ_two]

/-- The singleton pattern at `0` on `A3`. -/
private theorem singleton3 (i : Fin 3) :
    extendPattern (fun _ : Unit => (0 : Fin 3)) (fun _ => (2 / 5 : ℝ)) i = if i = 0 then 2 / 5 else 0 := by
  fin_cases i <;> simp [extendPattern]

/-- Its squared residual is `1/14`, strictly below the singleton value `1/5`. -/
example :
    residualNormSq A3 (extendPattern two c2) 0 = 1 / 14 ∧
      (1 / 14 : ℝ) < residualNormSq A3 (extendPattern (fun _ : Unit => (0 : Fin 3)) (fun _ => (2 / 5 : ℝ))) 0 := by
  refine ⟨?_, ?_⟩
  · rw [normal_equations_residualNormSq A3 0 two c2 normal3]
    norm_num [c2, two, A3, Fin.sum_univ_two]
  · norm_num [residualNormSq, residualRow, singleton3, A3, Fin.sum_univ_three]

/-! ### A non-symmetric defect: the contraction needs symmetry -/

/-- A nilpotent rank-one defect: every row has squared length `2` and two nonzero entries. -/
private def R3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => if j = 2 then 0 else if i = 1 then -1 else 1

/-- The unit matrix plus the defect. -/
private def B3 : Matrix (Fin 3) (Fin 3) ℝ := 1 + R3

/-- The defect is not symmetric. -/
example : ¬ B3.IsSymm := by
  intro h
  have h01 := Matrix.IsSymm.apply h 0 1
  norm_num [B3, Matrix.add_apply, Matrix.one_apply, R3] at h01

/-- The rows of `B3` deviate from the identity by the rows of the defect. -/
private theorem dev3 (k j : Fin 3) : rowDeviation B3 k j = R3 k j := by
  rcases eq_or_ne k j with h | h
  · simp [h, rowDeviation, B3, Matrix.add_apply]
  · simp [h, Ne.symm h, rowDeviation, B3, Matrix.add_apply]

/-- Every row deviation has squared length `2`. -/
private theorem row_dev3 (k : Fin 3) : rowDeviationSq B3 k = 2 := by
  rw [rowDeviationSq]
  have h : ∀ j, (rowDeviation B3 k j) ^ 2 = (R3 k j) ^ 2 := fun j => by rw [dev3 k j]
  simp only [h]
  fin_cases k <;> norm_num [R3, Fin.sum_univ_three]

/-- Every row deviation has at most two nonzero entries. -/
private theorem support3 (k : Fin 3) : (rowDeviationSupport B3 k).card ≤ 2 := by
  have hsub : rowDeviationSupport B3 k ⊆ ({0, 1} : Finset (Fin 3)) := by
    intro j hj
    simp only [rowDeviationSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with h | h | h
    · simp [h]
    · simp [h]
    · subst h
      rw [dev3 k 2] at hj
      simp [R3] at hj
  calc
    _ ≤ ({0, 1} : Finset (Fin 3)).card := Finset.card_le_card hsub
    _ = 2 := by decide

/-- The vector `(1, -1, 0)` is an eigenvector of `B3` for the eigenvalue `1`. -/
private theorem eigenvector3 (i : Fin 3) :
    (B3 *ᵥ (![1, -1, 0] : Fin 3 → ℝ)) i = (![1, -1, 0] : Fin 3 → ℝ) i := by
  fin_cases i <;>
    norm_num [Matrix.mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sub_apply,
      Matrix.one_apply, dotProduct, B3, Matrix.add_apply, R3, Fin.sum_univ_three]

/-- The disc premises hold for the defect, so its eigenvalue `1` is within the radius `2`. -/
example : |(1 : ℝ) - 1| ≤ Real.sqrt 2 * Real.sqrt 2 :=
  real_eigenvalue_band (B := B3) (μ := 1) (v := ![1, -1, 0])
    (by
      intro h
      have h0 := congrFun h 0
      norm_num at h0)
    (by
      funext i
      rw [eigenvector3 i]
      simp)
    2 (Real.sqrt 2) (Real.sqrt_nonneg _)
    (fun k => by rw [row_dev3 k, Real.sq_sqrt (by norm_num)])
    support3

/-- The residual operator of the defect has squared length `12` on `(1, 1, 0)`. -/
private theorem residual3 :
    ∑ i, ((1 - B3) *ᵥ (![1, 1, 0] : Fin 3 → ℝ)) i ^ 2 = 12 := by
  norm_num [Matrix.mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sub_apply,
    Matrix.one_apply, dotProduct, B3, Matrix.add_apply, R3, Fin.sum_univ_three]

/-- The squared Frobenius norm of `B3 - 1` is `6`. -/
private theorem frob3 : frobeniusSq (B3 - 1) = 6 := by
  norm_num [frobeniusSq, Matrix.sub_apply, Matrix.one_apply, B3, Matrix.add_apply, R3,
    Fin.sum_univ_three]

/-- The Frobenius contraction still bounds the defect on `(1, 1, 0)`: `12 ≤ 6 * 2`. -/
example :
    ∑ i, ((1 - B3) *ᵥ (![1, 1, 0] : Fin 3 → ℝ)) i ^ 2 ≤
      frobeniusSq (B3 - 1) * ∑ i, (![1, 1, 0] : Fin 3 → ℝ) i ^ 2 := by
  rw [residual3, frob3]
  norm_num [Fin.sum_univ_three]

/-- The disc radius squared times the squared length of `(1, 1, 0)` is `8`, strictly below
the squared length `12` of the residual operator applied to it: the symmetric contraction
cannot be extended to non-symmetric matrices. -/
example :
    (Real.sqrt 2 * Real.sqrt 2) ^ 2 * (∑ i, (![1, 1, 0] : Fin 3 → ℝ) i ^ 2) = 8 ∧
      (8 : ℝ) < ∑ i, ((1 - B3) *ᵥ (![1, 1, 0] : Fin 3 → ℝ)) i ^ 2 := by
  have h4 : Real.sqrt 2 * Real.sqrt 2 = 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  refine ⟨?_, ?_⟩
  · rw [h4]
    norm_num [Fin.sum_univ_three]
  · rw [residual3]
    norm_num

#print axioms diagonal_normal_equations
#print axioms normal_equations_residualNormSq
#print axioms normal_equations_minimizes
#print axioms frobeniusSq_preconditioned
#print axioms real_eigenvalue_band
#print axioms preconditioned_condition_number
#print axioms symmetric_contraction
#print axioms preconditioned_contraction
#print axioms frobenius_contraction

end QatlibTests.SparsityBand
