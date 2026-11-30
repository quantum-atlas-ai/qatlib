/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SpinMixing26.MainResults.KmsSpectralProjection
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# The KMS projection onto the identity

The normalized two-dimensional identity state gives a one-dimensional range.
The projection fixes the identity and kills a nonzero off-diagonal matrix.
-/

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Qatlib.Papers.SpinMixing26.MainResults
open scoped MatrixOrder ComplexOrder

private noncomputable def rho : Operator 2 := (1 / 2 : ℝ) • 1

private def identityFamily (_ : Fin 1) : Operator 2 := 1

private def offDiagonal : Operator 2 := fun i j => if i = 0 ∧ j = 1 then 1 else 0

private theorem rho_nonneg : 0 ≤ rho := by
  exact smul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (zero_le_one : (0 : Operator 2) ≤ 1)

private theorem identity_orthonormal (i j : Fin 1) :
    kmsInner rho (identityFamily i) (identityFamily j) =
      @ite ℂ (i = j) (Classical.propDecidable _) 1 0 := by
  rw [ite_eq_left (Subsingleton.elim i j)]
  change kmsInner rho 1 1 = 1
  rw [kmsInner_one_left _ _ rho_nonneg, Matrix.one_mul, rho, Matrix.trace_smul, Matrix.trace_one]
  norm_num [Complex.real_smul]

/-- The map fixes the identity, although it is not the identity map. -/
example : kmsProjection rho identityFamily 1 = 1 :=
  kms_projection_unital rho identityFamily identity_orthonormal 0 rfl

/-- A nonzero off-diagonal matrix belongs to the kernel. -/
example : offDiagonal ≠ 0 ∧ kmsProjection rho identityFamily offDiagonal = 0 := by
  constructor
  · intro h
    have h01 := congrArg (fun X : Operator 2 => X 0 1) h
    norm_num [offDiagonal] at h01
  · change (∑ i : Fin 1, kmsInner rho (identityFamily i) offDiagonal • identityFamily i) = 0
    rw [Fin.sum_univ_one, identityFamily, kmsInner_one_left _ _ rho_nonneg]
    rw [rho, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul]
    norm_num [offDiagonal, Matrix.trace, Fin.sum_univ_two]
