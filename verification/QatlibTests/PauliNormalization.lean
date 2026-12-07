/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupNormalization
import Qatlib.Concepts.ChannelTheory.Stinespring.ShadowEstimator
import Qatlib.Concepts.QuantumGibbs.FormAlgebra.ParentBridge
import Mathlib.Tactic.FinCases

/-!
# Pauli normalization consumer

The maximally mixed qubit reference and the three Pauli jumps exhibit the
factor two between the commutator and GKSL conventions.
-/

set_option autoImplicit false

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped MatrixOrder ComplexOrder

namespace QatlibTests.PauliNormalization

/-- The maximally mixed qubit reference. -/
noncomputable def reference : Operator 2 := Matrix.diagonal fun _ => (1 / 2 : ℂ)

/-- The reference is a genuine density operator. -/
theorem reference_isDensityOperator : IsDensityOperator reference := by
  constructor
  · apply Matrix.PosSemidef.diagonal
    intro _
    change (0 : ℂ) ≤ 1 / 2
    norm_num [Complex.le_def]
  · norm_num [reference, Matrix.trace, Fin.sum_univ_two]

/-- The three Pauli jumps and a zero padding jump. -/
def generator : GKSL 2 where
  ham := 0
  hamHermitian := Matrix.isHermitian_zero
  jumps := ![pauliX, pauliY, pauliZ, 0]

private theorem reference_sqrt :
    CFC.sqrt reference = (Real.sqrt (1 / 2 : ℝ) : ℂ) • (1 : Operator 2) := by
  have h := CFC_sqrt_diagonal (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ => by norm_num)
  rw [show (Matrix.diagonal fun _ : Fin 2 => ((1 / 2 : ℝ) : ℂ)) = reference by
    simp [reference]] at h
  rw [h]
  ext i j
  simp [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply]

private theorem jumps_hermitian (j : Fin (2 * 2)) :
    (generator.jumps j).IsHermitian := by
  fin_cases j <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    simp [generator, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply]

/-- The independently imported theorem applies to the whole Pauli model. -/
theorem pauli_generator_normalization (X : Operator 2) :
    kmsGeneratorFam reference generator.jumps X =
      (2 : ℂ) • lindbladApply generator X :=
  kmsGeneratorFam_eq_two_lindbladApply generator reference X
    (Real.sqrt (1 / 2 : ℝ) : ℂ)
    (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.2 (by norm_num))))
    reference_sqrt rfl jumps_hermitian

private theorem pauli_x_evolution : lindbladApply generator pauliX = (-4 : ℂ) • pauliX := by
  unfold lindbladApply
  simp only [generator, Matrix.zero_mul, Matrix.mul_zero, sub_self, smul_zero, zero_add]
  rw [Fin.sum_univ_four]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ pauliX, pauliY, pauliZ, Fin.sum_univ_four,
      Fin.sum_univ_two, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct, Complex.star_def,
      Complex.I_mul_I]

private theorem reference_inner_x :
    kmsInner reference pauliX pauliX = 1 := by
  rw [kmsInner, reference_sqrt]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.trace_smul, smul_smul, smul_eq_mul]
  have hs : (Real.sqrt (1 / 2 : ℝ) : ℂ) * (Real.sqrt (1 / 2 : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  rw [hs]
  norm_num [pauliX, Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, Complex.star_def]

/-- The GKSL Pauli Dirichlet value is four. -/
theorem pauli_x_gksl_dirichlet :
    kmsDirichlet reference (lindbladMap generator) pauliX = 4 := by
  change (kmsInner reference pauliX (-(lindbladApply generator pauliX))).re = 4
  rw [pauli_x_evolution]
  rw [← neg_smul]
  norm_num only [neg_neg]
  simp only [kmsInner, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  change (4 * kmsInner reference pauliX pauliX).re = 4
  rw [reference_inner_x]
  norm_num

/-- The same jump family in the KMS interface has Dirichlet value eight. -/
theorem pauli_x_kms_dirichlet :
    kmsDirichlet reference (kmsGeneratorFam reference generator.jumps) pauliX = 8 := by
  rw [kmsGeneratorFam_dirichlet_eq_two generator reference pauliX
    (Real.sqrt (1 / 2 : ℝ) : ℂ)
    (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.2 (by norm_num))))
    reference_sqrt rfl jumps_hermitian, pauli_x_gksl_dirichlet]
  norm_num

/-- This Pauli model does not satisfy the additional equal-form normal-form hypothesis. -/
theorem pauli_not_normal_form : ¬ KMSNormalForm generator reference := by
  intro h
  obtain ⟨_, _, _, _, hforms⟩ := h.2.2
  have hh := hforms pauliX
  rw [pauli_x_gksl_dirichlet, pauli_x_kms_dirichlet] at hh
  norm_num at hh

end QatlibTests.PauliNormalization
