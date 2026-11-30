/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.CarlemanODE.DissipLift.RescaledQuadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rescaled quadratic lift consumer

A two-coordinate field has a genuinely time-varying linear coefficient and
nonzero forcing and quadratic terms. The order-three lift exercises both
off-diagonals, the truncation pattern, and the uniform Loewner bound.
-/

open Matrix Qatlib.Concepts.CarlemanODE.DissipLift
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QatlibTests.CarlemanDissipativeLift

private abbrev W := TensorWord (Fin 2)

private def zeroWord (n : ℕ) : W n := fun _ => 0

private noncomputable def field : QuadraticField (Fin 2) where
  constant _ := Matrix.single (zeroWord 1) (zeroWord 0) 1
  linear t := ((-(3 + t ^ 2) : ℝ) : ℂ) • 1
  quadratic _ := Matrix.single (zeroWord 1) (zeroWord 2) 1

/-- A rectangular coordinate matrix unit has Euclidean operator norm one. -/
private theorem norm_matrix_unit {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (i : m) (j : n) :
    ‖(Matrix.single i j (1 : ℂ))‖ = 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (Matrix.single i j (1 : ℂ))
  rw [Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, mul_one,
    ← Matrix.diagonal_single, Matrix.l2_opNorm_diagonal] at h
  have hj : ‖(Pi.single (M := fun _ : n => ℂ) j 1)‖ = 1 := by rw [Pi.norm_single, norm_one]
  rw [hj] at h
  nlinarith [norm_nonneg (Matrix.single i j (1 : ℂ))]

/-- The varying linear coefficient has margin at least three at every real time. -/
private theorem linear_margin (t : ℝ) :
    field.linear t + (field.linear t)ᴴ ≤ (-6 : ℂ) • 1 := by
  apply Matrix.le_iff.mpr
  have heq : (-6 : ℂ) • (1 : Matrix (W 1) (W 1) ℂ) -
      (field.linear t + (field.linear t)ᴴ) = ((2 * t ^ 2 : ℝ) : ℂ) • 1 := by
    simp only [field, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal, ← add_smul, ← sub_smul]
    congr 1
    push_cast
    ring
  rw [heq]
  exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by positivity))

/-- The positive scale one half realizes the smaller-root bound at every time in `[0,1]`. -/
theorem order_three_uniform_margin (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    liftMatrix field (1 / 2) 3 t + (liftMatrix field (1 / 2) 3 t)ᴴ ≤
      (-1 : ℂ) • 1 := by
  have h := lift_add_adjoint_le_of_rescaling field (Set.Icc 0 1)
    (γ := 1 / 2) (a := 1) (b := 3) (c := 1) (R := 2 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun t _ => by
      have ht' := linear_margin t
      norm_num at ht' ⊢
      exact ht')
    (fun _ _ => (norm_matrix_unit _ _).le)
    (fun _ _ => (norm_matrix_unit _ _).le)
    2 t ht
  norm_num at h ⊢
  exact h

/-- The degree-one to degree-two superdiagonal has a nonzero entry after rescaling. -/
theorem upper_entry :
    liftMatrix field (1 / 2) 3 0 (Sum.inl (zeroWord 1)) (Sum.inr (Sum.inl (zeroWord 2))) = 2 := by
  norm_num [liftMatrix, blockTridiagonal, quadraticBlock, tensorInsertions, field,
    Matrix.submatrix_apply]

/-- The subdiagonal has two forcing insertions across the first edge. -/
theorem lower_entry :
    liftMatrix field (1 / 2) 3 0 (Sum.inr (Sum.inl (zeroWord 2))) (Sum.inl (zeroWord 1)) = 1 := by
  let C := Matrix.single (zeroWord 1) (zeroWord 0) (1 : ℂ)
  change ((1 / 2 : ℝ) : ℂ) *
    (C (zeroWord 1) (zeroWord 0) * (1 : Matrix (W 1) (W 1) ℂ) (zeroWord 1) (zeroWord 1) +
      (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * C (zeroWord 1) (zeroWord 0)) = 1
  norm_num [C]

/-- The order-three system has no direct coupling between degrees one and three. -/
theorem remote_entry_zero :
    liftMatrix field (1 / 2) 3 0 (Sum.inl (zeroWord 1))
      (Sum.inr (Sum.inr (Sum.inl (zeroWord 3)))) = 0 := rfl

/-- Degree-one forcing and the degree-two initial tensor power both have nonzero entries. -/
theorem forcing_and_initial_entries :
    liftForcing field (1 / 2) 0 2 (Sum.inl (zeroWord 1)) = (1 / 2 : ℂ) ∧
      liftInitial (1 / 2) (fun _ => 1) 3 (Sum.inr (Sum.inl (zeroWord 2))) = (1 / 4 : ℂ) := by
  have h : (Fin.elim0 : Fin 0 → Fin 2) = zeroWord 0 :=
    Subsingleton.elim _ _
  simp only [liftForcing, h, Sum.elim_inl, field, Matrix.single_apply_same, mul_one]
  norm_num [liftInitial, tensorCoordinates, Fin.prod_univ_succ]

#print axioms norm_tensor_insertions_le
#print axioms lift_add_adjoint_le_of_rescaling
#print axioms order_three_uniform_margin
#print axioms lower_entry
#print axioms forcing_and_initial_entries

end QatlibTests.CarlemanDissipativeLift
