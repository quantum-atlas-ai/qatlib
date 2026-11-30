/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.MultiDimWalk22.PhaseWitness.TwoReflections

/-!
# Two-reflection phase witness regression

On three complex coordinates, the walk negates the first coordinate and
fixes the other two. The positive state is orthogonal to both reflection
subspaces, while the negative state has a decomposition with two nonzero
summands. The examples use the public APIs from an ordinary Lean module.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators InnerProductSpace
open Qatlib.Papers.MultiDimWalk22.MainResults
open Qatlib.Papers.MultiDimWalk22

namespace QatlibTests.MultiDimWalkPhaseWitnessRegression

private abbrev H := EuclideanSpace ℂ (Fin 3)
private def b := EuclideanSpace.basisFun (Fin 3) ℂ
private def A : Submodule ℂ H := (ℂ ∙ b 2)ᗮ
private def B : Submodule ℂ H := ℂ ∙ b 1

/-- Unequal coordinate vectors in the test basis are orthogonal. -/
private theorem inner_basis_of_ne {i j : Fin 3} (h : i ≠ j) : ⟪b i, b j⟫_ℂ = 0 := by
  simp [orthonormal_iff_ite.mp b.orthonormal, h]

/-- The first two coordinate vectors lie in the first reflection subspace. -/
private theorem mem_A {i : Fin 3} (hi : i ≠ 2) : b i ∈ A := by
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (inner_basis_of_ne hi.symm)

/-- The last coordinate is orthogonal to the first reflection subspace. -/
private theorem mem_A_orthogonal : b 2 ∈ Aᗮ :=
  Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self _)

/-- The middle coordinate lies in the second reflection subspace. -/
private theorem mem_B : b 1 ∈ B := Submodule.mem_span_singleton_self _

/-- The other two coordinates are orthogonal to the second reflection subspace. -/
private theorem mem_B_orthogonal {i : Fin 3} (hi : i ≠ 1) : b i ∈ Bᗮ :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (inner_basis_of_ne hi.symm)

/-- The two-reflection walk on the test basis has phases π, zero and zero. -/
private def spectrum : WalkEigenbasis A B (Fin 3) where
  basis := b
  phase := ![Real.pi, 0, 0]
  phase_le_pi := by
    intro i
    fin_cases i <;> simp [abs_of_pos Real.pi_pos, Real.pi_pos.le]
  eigen := by
    intro i
    change A.reflection (B.reflection (b i)) = Complex.exp (Complex.I * _) • b i
    fin_cases i
    · change A.reflection (B.reflection (b 0)) =
        Complex.exp (Complex.I * (Real.pi : ℂ)) • b 0
      rw [B.reflection_mem_subspace_orthogonalComplement_eq_neg
        (mem_B_orthogonal (i := 0) (by decide)), map_neg,
        A.reflection_mem_subspace_eq_self (mem_A (i := 0) (by decide))]
      simp [mul_comm Complex.I, Complex.exp_pi_mul_I]
    · change A.reflection (B.reflection (b 1)) = Complex.exp (Complex.I * 0) • b 1
      rw [B.reflection_mem_subspace_eq_self mem_B,
        A.reflection_mem_subspace_eq_self (mem_A (i := 1) (by decide))]
      simp
    · change A.reflection (B.reflection (b 2)) = Complex.exp (Complex.I * 0) • b 2
      rw [B.reflection_mem_subspace_orthogonalComplement_eq_neg
        (mem_B_orthogonal (i := 2) (by decide)), map_neg,
        A.reflection_mem_subspace_orthogonalComplement_eq_neg mem_A_orthogonal]
      simp

/-- The two input states are normalized basis vectors orthogonal to the second subspace. -/
private def params (i : Fin 3) (hi : i ≠ 1) : PhaseEstParams H where
  A := A
  B := B
  psi0 := b i
  norm_psi0 := b.orthonormal.norm_eq_one i
  psi0_mem_orthogonal := mem_B_orthogonal hi

private def positive := params 2 (by decide)
private def negative := params 0 (by decide)

/-- The fixed last coordinate is an exact positive witness with unit overlap. -/
private theorem pos_witness : IsPositiveWitness H positive 0 (b 2) := by
  have hA : A.starProjection (b 2) = 0 :=
    Submodule.eq_starProjection_of_mem_orthogonal (zero_mem A)
      (by simpa using mem_A_orthogonal)
  have hB : B.starProjection (b 2) = 0 :=
    Submodule.eq_starProjection_of_mem_orthogonal (zero_mem B)
      (by simpa using mem_B_orthogonal (i := 2) (by decide))
  change ⟪b 2, b 2⟫_ℂ ≠ 0 ∧ ‖A.starProjection (b 2)‖ ^ 2 ≤ 0 * ‖b 2‖ ^ 2 ∧
    ‖B.starProjection (b 2)‖ ^ 2 ≤ 0 * ‖b 2‖ ^ 2
  simp [hA, hB]

/-- The shared middle coordinate cancels between two nonzero witness summands. -/
private theorem neg_witness : IsNegativeWitness H negative 0 (b 0 + b 1) (-b 1) := by
  have hA : b 0 + b 1 ∈ A :=
    A.add_mem (mem_A (i := 0) (by decide)) (mem_A (i := 1) (by decide))
  have hB : -b 1 ∈ B := B.neg_mem mem_B
  change b 0 = (b 0 + b 1) + -b 1 ∧
    ‖b 0 + b 1 - A.starProjection (b 0 + b 1)‖ ^ 2 ≤ 0 ∧
    ‖-b 1 - B.starProjection (-b 1)‖ ^ 2 ≤ 0
  simp [Submodule.starProjection_eq_self_iff.mpr hA, Submodule.starProjection_eq_self_iff.mpr hB]

example : Nonempty (WalkEigenbasis A B (Fin (Module.finrank ℂ H))) :=
  WalkEigenbasis.exists_eigenbasis A B

example :
    ‖(spectrum.phaseWindow (Real.pi / 2)).starProjection (b 0 - B.starProjection (b 0))‖ ≤
      (Real.pi / 2) / 2 * ‖b 0‖ :=
  spectrum.effective_spectral_gap (by positivity) (mem_A (i := 0) (by decide))

example : ‖(spectrum.phaseWindow (Real.pi / 2)).starProjection (b 0)‖ ≤
    (Real.pi / 2) / 2 * ‖b 0 + b 1‖ := by
  simpa [negative, params] using spectrum.negative_witness_phase_bound negative
    (δ := 0) (by norm_num) (Θ := Real.pi / 2) (by positivity) (by linarith [Real.pi_pos]) neg_witness

example : ‖b 2 - (spectrum.phaseWindow (Real.pi / 2)).starProjection (b 2)‖ ^ 2 ≤ 0 := by
  obtain ⟨_, hA, hB⟩ := pos_witness
  simpa using spectrum.effectively_zero_phase (δ := 0) (by norm_num)
    (Θ := Real.pi / 2) (by positivity) (b 2) hA hB

example : 1 ≤ ‖(spectrum.phaseWindow (Real.pi / 2)).starProjection (b 2)‖ := by
  simpa [positive, params, b.orthonormal.norm_eq_one] using
    spectrum.positive_witness_phase_bound positive (δ := 0) (by norm_num)
      (Θ := Real.pi / 2) (by positivity) pos_witness

example : ‖((2 : ℕ) : ℂ)⁻¹ • ∑ t ∈ Finset.range 2, ((reflectionWalk A B : H →ₗ[ℂ] H) ^ t)
    (b 0 + b 2)‖ ^ 2 = 1 := by
  rw [spectrum.phase_estimation_zero_probability (by decide : 0 < (2 : ℕ))]
  have hc (j : Fin 3) : b.repr (b 0 + b 2) j =
      (if j = 0 then 1 else 0) + (if j = 2 then 1 else 0) := by
    simp only [map_add, PiLp.add_apply, b.repr_self, PiLp.single_apply]
  simp only [Fin.sum_univ_three, spectrum, hc, Finset.sum_range_succ, Finset.sum_range_zero,
    pow_zero, pow_one, zero_add]
  norm_num [mul_comm Complex.I, Complex.exp_pi_mul_I]

end QatlibTests.MultiDimWalkPhaseWitnessRegression
