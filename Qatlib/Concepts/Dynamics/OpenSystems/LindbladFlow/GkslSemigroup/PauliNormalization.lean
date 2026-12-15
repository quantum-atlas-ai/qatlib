/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.OpenSystems.LindbladFlow.GkslSemigroup.LindbladSemigroupNormalization
public import Qatlib.Concepts.Information.Channels.ChannelTheory.Stinespring.ShadowEstimator
public import Qatlib.Concepts.Dynamics.Thermal.QuantumGibbs.FormAlgebra.ParentBridge
public import Qatlib.Concepts.Dynamics.Thermal.QuantumGibbs.FormAlgebra.DepolarizingEntropySpectrum
public import Mathlib.Tactic.FinCases

/-!
# Pauli normalization and sharp dissipative gaps

The maximally mixed qubit reference and the three Pauli jumps exhibit the
factor two between the commutator and GKSL conventions.
-/

@[expose] public section

set_option autoImplicit false

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Concepts.QuantumGibbs.FormAlgebra.LindbladSemigroup
  (depolCoef depolarizingGKSL depolarizingGKSL_jumps_zero depolarizingGKSL_jumps_one
    depolarizingGKSL_jumps_two depolarizingGKSL_jumps_three lindbladApply_depolarizing)
open Qatlib.Concepts.QuantumGibbs.FormAlgebra.DepolarizingEntropySpectrum
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped MatrixOrder ComplexOrder

namespace Qatlib.Concepts.LindbladFlow.GkslSemigroup.PauliNormalization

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

/-- The square root of the qubit reference is a scalar matrix. -/
private theorem reference_sqrt :
    CFC.sqrt reference = (Real.sqrt (1 / 2 : ℝ) : ℂ) • (1 : Operator 2) := by
  have h := CFC_sqrt_diagonal (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ => by norm_num)
  rw [show (Matrix.diagonal fun _ : Fin 2 => ((1 / 2 : ℝ) : ℂ)) = reference by
    simp [reference]] at h
  rw [h]
  ext i j
  simp [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply]

/-- Every jump in the Pauli family is Hermitian. -/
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

/-- The GKSL generator acts on Pauli X with eigenvalue minus four. -/
private theorem pauli_x_evolution : lindbladApply generator pauliX = (-4 : ℂ) • pauliX := by
  unfold lindbladApply
  simp only [generator, Matrix.zero_mul, Matrix.mul_zero, sub_self, smul_zero, zero_add]
  rw [Fin.sum_univ_four]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ pauliX, pauliY, pauliZ, Fin.sum_univ_four,
      Fin.sum_univ_two, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct, Complex.star_def,
      Complex.I_mul_I]

/-- Pauli X has unit squared KMS norm at the qubit reference. -/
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

/-- No gap parameter satisfies the additional same-jump form equality for this model. -/
theorem pauli_not_spectralGapPositive (γ : ℝ) :
    ¬ SpectralGapPositive generator reference γ := by
  intro h
  have hh := h.2.2 pauliX
  rw [pauli_x_gksl_dirichlet, pauli_x_kms_dirichlet] at hh
  norm_num at hh

/-- The maximally mixed state can also be written with a complex scalar coefficient. -/
private theorem maximallyMixed_eq_complex_smul :
    maximallyMixed = (1 / 2 : ℂ) • (1 : Operator 2) := by
  ext i j
  simp [maximallyMixed, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]

/-- The reference agrees with the maximally mixed state of the depolarizing model. -/
theorem reference_eq_maximallyMixed : reference = maximallyMixed := by
  rw [maximallyMixed_eq_complex_smul]
  ext i j
  simp [reference, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply]

/-- The Pauli jumps are the jumps of the existing depolarizing generator at rate four. -/
theorem generator_eq_depolarizingGKSL : generator = depolarizingGKSL 4 := by
  have hc : depolCoef 4 = 1 := by
    have hs : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [depolCoef, hs]
  have hj : generator.jumps = (depolarizingGKSL 4).jumps := by
    funext j
    fin_cases j <;>
      simp [generator, depolarizingGKSL_jumps_zero, depolarizingGKSL_jumps_one,
        depolarizingGKSL_jumps_two, depolarizingGKSL_jumps_three, hc] <;> rfl
  exact congrArg (fun jumps => GKSL.mk (0 : Operator 2) Matrix.isHermitian_zero jumps) hj

/-- The Pauli generator acts by minus four on the KMS-centered part of each operator. -/
private theorem pauli_apply_eq_neg_four_center (X : Operator 2) :
    lindbladApply generator X = (-4 : ℂ) • kmsCenter reference X := by
  rw [generator_eq_depolarizingGKSL, lindbladApply_depolarizing 4 (by norm_num),
    kmsCenter, reference_eq_maximallyMixed, maximallyMixed_eq_complex_smul]
  simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul,
    smul_sub, smul_smul, ← sub_neg_eq_add, ← neg_smul]
  congr 2
  push_cast
  ring

/-- A scalar in the second entry of the KMS pairing factors out of the trace. -/
private theorem reference_inner_smul_right (c : ℂ) (X Y : Operator 2) :
    kmsInner reference X (c • Y) = c * kmsInner reference X Y := by
  simp only [kmsInner, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-- The Pauli Dirichlet form is exactly four times the KMS variance. -/
private theorem pauli_dirichlet_eq_four_variance (X : Operator 2) :
    kmsDirichlet reference (lindbladMap generator) X = 4 * kmsVariance reference X := by
  let Y := kmsCenter reference X
  have hY : X = Y + Matrix.trace (reference * X) • (1 : Operator 2) := by
    simp [Y, kmsCenter]
  have horth : kmsInner reference X Y = kmsInner reference Y Y := by
    rw [kmsInner_conjSym reference X Y, hY, kmsInner_add_right, reference_inner_smul_right,
      kmsInner_conjSym reference Y 1, kmsInner_center_one_left reference_isDensityOperator,
      star_zero, mul_zero, add_zero, ← kmsInner_conjSym]
  change (kmsInner reference X (-(lindbladApply generator X))).re = _
  rw [pauli_apply_eq_neg_four_center, ← neg_smul]
  norm_num only [neg_neg]
  rw [reference_inner_smul_right, horth]
  simp [kmsVariance, kmsNorm, Real.sq_sqrt (kmsInner_re_self_nonneg reference Y),
    Complex.mul_re, Y]

/-- Four is the largest ordinary Poincaré lower bound for the Pauli GKSL generator. -/
theorem pauli_gap_iff (γ : ℝ) :
    KmsGapAtLeast reference (lindbladMap generator) γ ↔ γ ≤ 4 := by
  constructor
  · intro h
    have hx : kmsCenter reference pauliX = pauliX := by
      rw [kmsCenter, reference_eq_maximallyMixed]
      have ht : Matrix.trace pauliX = 0 := by simp [pauliX, Matrix.trace, Fin.sum_univ_two]
      simp [maximallyMixed, Matrix.trace_smul, ht]
    simpa [kmsVariance, kmsNorm, hx, reference_inner_x, pauli_x_gksl_dirichlet] using h pauliX
  · intro h X
    rw [pauli_dirichlet_eq_four_variance]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

/-- The same Pauli jumps give auxiliary gap eight, which transfers to GKSL gap four. -/
theorem pauli_gap_transfer :
    KmsGapAtLeast reference (kmsGeneratorFam reference generator.jumps) 8 ∧
      KmsGapAtLeast reference (lindbladMap generator) 4 := by
  have hforms (X : Operator 2) :=
    kmsGeneratorFam_dirichlet_eq_two generator reference X
      (Real.sqrt (1 / 2 : ℝ) : ℂ)
      (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.2 (by norm_num))))
      reference_sqrt rfl jumps_hermitian
  have hgap : KmsGapAtLeast reference (kmsGeneratorFam reference generator.jumps) 8 := by
    intro X
    rw [hforms, pauli_dirichlet_eq_four_variance, ← mul_assoc]
    norm_num
  refine ⟨hgap, ?_⟩
  have hbound := kmsGap_transfer (by norm_num : (0 : ℝ) < 2) (fun X => (hforms X).le) hgap
  norm_num at hbound
  exact hbound

/-- The existing depolarizing generator at rate four has gap four at its standard reference
and fails the additional equal-form condition. -/
theorem depolarizing_gap_and_no_same_jump_form :
    (∀ γ : ℝ, KmsGapAtLeast maximallyMixed (lindbladMap (depolarizingGKSL 4)) γ ↔ γ ≤ 4) ∧
      (∀ γ : ℝ, ¬ SpectralGapPositive (depolarizingGKSL 4) maximallyMixed γ) := by
  rw [← reference_eq_maximallyMixed, ← generator_eq_depolarizingGKSL]
  exact ⟨pauli_gap_iff, pauli_not_spectralGapPositive⟩

/-- The public normal-form obstruction specializes to qubits at the standard reference. -/
theorem maximallyMixed_normal_form_has_no_positive_gap (G : GKSL 2)
    (h : KMSNormalForm G maximallyMixed) {γ : ℝ} (hγ : 0 < γ) :
    lindbladMap G = 0 ∧ ¬ KmsGapAtLeast maximallyMixed (lindbladMap G) γ :=
  ⟨lindbladMap_eq_zero_of_kmsNormalForm h, not_kmsGapAtLeast_of_kmsNormalForm (by decide) h hγ⟩

/-- A qubit generator with zero Hamiltonian and jumps. -/
def zeroGenerator : GKSL 2 where
  ham := 0
  hamHermitian := Matrix.isHermitian_zero
  jumps := fun _ => 0

/-- At the maximally mixed state the zero qubit generator realizes the same-jump normal form. -/
private theorem zeroGenerator_normal_form : KMSNormalForm zeroGenerator maximallyMixed := by
  have hmap : lindbladMap zeroGenerator = 0 := by
    ext1 X
    change lindbladApply zeroGenerator X = 0
    simp [lindbladApply, zeroGenerator]
  refine ⟨maximallyMixed_isDensity, maximallyMixed_posDef, 0, 0, ?_, ?_, ?_⟩
  · have hGibbs : gibbsDensity (0 : Operator 2) 0 = (1 / 2 : ℂ) • (1 : Operator 2) := by
      norm_num [gibbsDensity, NormedSpace.exp_zero, Matrix.trace_one, one_div]
    rw [hGibbs, maximallyMixed_eq_complex_smul]
  · rw [hmap]
    intro X Y
    simp [kmsInner]
  · rw [hmap]
    intro X
    simp [kmsDirichlet, kmsInner, zeroGenerator, kmsGeneratorFam, kmsGenerator_apply]

/-- The obstruction applies to a concrete instance of the normal form. -/
theorem zero_qubit_normal_form_exists :
    lindbladMap zeroGenerator = 0 ∧
      ¬ KmsGapAtLeast maximallyMixed (lindbladMap zeroGenerator) 1 :=
  maximallyMixed_normal_form_has_no_positive_gap _ zeroGenerator_normal_form (by norm_num)

end Qatlib.Concepts.LindbladFlow.GkslSemigroup.PauliNormalization
