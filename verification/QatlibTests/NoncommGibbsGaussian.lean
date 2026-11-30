/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.NoncommGibbs23.MainResults.BohrStationarity
import Qatlib.Papers.NoncommGibbs23.MainResults.GaussianCoefficientIntegral
import Qatlib.Papers.NoncommGibbs23.MainResults.QuarterPowerDiscriminant
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# Two-level Gaussian Gibbs generator

This consumer uses a full-rank, nonuniform state of trace one, the upward and
downward matrix units, and a zero-frequency diagonal component. Their
frequencies are distinct and the diagonal jump does not commute with either
off-diagonal jump. A separate commutator exercises the unitary-drift result.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.NoncommGibbsGaussian

open Qatlib.Papers.NoncommGibbs23.MainResults
open Qatlib.Papers.NoncommGibbs23.MainResults
open Matrix
open scoped Matrix

private noncomputable def rootWeights : Fin 2 → ℝ := ![3 / 5, 4 / 5]

private noncomputable def root : Operator 2 := diagonal (fun i => (rootWeights i : ℂ))

private noncomputable def rootInv : Operator 2 := diagonal (fun i => (↑((rootWeights i)⁻¹) : ℂ))

private noncomputable def fourth : Operator 2 := diagonal (fun i => (Real.sqrt (rootWeights i) : ℂ))

private noncomputable def fourthInv : Operator 2 :=
  diagonal (fun i => (↑((Real.sqrt (rootWeights i))⁻¹) : ℂ))

private noncomputable def frequency : Fin 3 → ℝ := ![2 * Real.log (4 / 3), -(2 * Real.log (4 / 3)), 0]

private noncomputable def jump : Fin 3 → Operator 2 :=
  ![!![0, 1; 0, 0], !![0, 0; 1, 0], !![1, 0; 0, 0]]

private def exchange : Fin 3 → Fin 3 := ![1, 0, 2]

private noncomputable def data : BohrJumpData 2 (Fin 3) where
  A := jump
  ν := frequency
  star := exchange
  star_invol i := by fin_cases i <;> rfl
  A_star i := by
    fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;> simp [jump, exchange]
  ν_star i := by fin_cases i <;> simp [frequency, exchange]
  α i j := (gaussianCoeff 1 1 1 (frequency i) (frequency j) : ℂ)

/-- Both square-root weights of the two-level state are strictly positive. -/
private theorem weights_pos (i : Fin 2) : 0 < rootWeights i := by
  fin_cases i <;> norm_num [rootWeights]

/-- The explicit square-root inverses cancel in both orders. -/
private theorem root_inverse : root * rootInv = 1 ∧ rootInv * root = 1 := by
  have h (i : Fin 2) : rootWeights i ≠ 0 := (weights_pos i).ne'
  simp [root, rootInv, diagonal_mul_diagonal, h]

/-- The explicit fourth-root inverses cancel in both orders. -/
private theorem fourth_inverse : fourth * fourthInv = 1 ∧ fourthInv * fourth = 1 := by
  have h (i : Fin 2) : Real.sqrt (rootWeights i) ≠ 0 := (Real.sqrt_pos.2 (weights_pos i)).ne'
  simp [fourth, fourthInv, diagonal_mul_diagonal, h]

/-- Squaring the fourth-root sandwiches recovers the two square-root factors. -/
private theorem fourth_square : fourth * fourth = root ∧ fourthInv * fourthInv = rootInv := by
  have h (i : Fin 2) : Real.sqrt (rootWeights i) * Real.sqrt (rootWeights i) = rootWeights i :=
    Real.mul_self_sqrt (weights_pos i).le
  simp [fourth, fourthInv, root, rootInv, diagonal_mul_diagonal, ← Complex.ofReal_mul,
    ← mul_inv, h]

/-- The matrix units have thermal eigenvalues `4/3` and `3/4`,
and the diagonal matrix unit has eigenvalue one. -/
private theorem modular : BohrModularEigen 1 root rootInv data := by
  have hplus : Real.exp (2 * Real.log (4 / 3) / 2) = 4 / 3 := by
    rw [show 2 * Real.log (4 / 3) / 2 = Real.log (4 / 3) by ring, Real.exp_log (by norm_num)]
  have hminus : Real.exp (-(2 * Real.log (4 / 3)) / 2) = 3 / 4 := by
    rw [neg_div, Real.exp_neg, hplus]
    norm_num
  have hplusC : Complex.exp ((Real.log (4 / 3) : ℝ) : ℂ) = 4 / 3 := by
    rw [← Complex.ofReal_exp, show (Real.log (4 / 3) : ℝ) = 2 * Real.log (4 / 3) / 2 by ring,
      hplus]
    norm_num
  have hminusC : Complex.exp (-((Real.log (4 / 3) : ℝ) : ℂ)) = 3 / 4 := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp,
      show (Real.log (4 / 3) : ℝ) = 2 * Real.log (4 / 3) / 2 by ring, Real.exp_neg, hplus]
    norm_num
  intro i
  fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;>
    norm_num [data, jump, frequency, root, rootInv, rootWeights, diagonal_mul, mul_diagonal,
      hplus, hminus, hplusC, hminusC]

/-- The Gaussian energy-domain generator for this two-level system satisfies
KMS detailed balance, has the specified stationary state and has a genuine
Hilbert–Schmidt adjoint with zero action on the identity. -/
private theorem gaussian_balance :
    IsRhoDetailedBalanced (root * root) root rootInv
      (bohrLindbladian data (bohrCoherentCorrection 1 data))
      (bohrLindbladianAdjoint data (bohrCoherentCorrection 1 data)) ∧
    bohrLindbladian data (bohrCoherentCorrection 1 data) (root * root) = 0 ∧
    IsHSAdjoint (bohrLindbladian data (bohrCoherentCorrection 1 data))
      (bohrLindbladianAdjoint data (bohrCoherentCorrection 1 data)) ∧
    bohrLindbladianAdjoint data (bohrCoherentCorrection 1 data) 1 = 0 := by
  apply gaussian_bohr_detailed_balance_and_stationary (by norm_num : (0 : ℝ) < 1) data
    (by simp [root]) (by simp [rootInv]) root_inverse.1 root_inverse.2 rfl modular
  intro i j
  simp [data]

example : Matrix.trace (root * root) = 1 := by
  norm_num [root, diagonal_mul_diagonal, trace_diagonal, Fin.sum_univ_two, rootWeights]

example : jump 0 * jump 2 ≠ jump 2 * jump 0 := by
  intro h
  have h01 := congrArg (fun X : Operator 2 => X 0 1) h
  norm_num [jump, Matrix.mul_apply, Fin.sum_univ_two] at h01

example : gaussianCoeff 1 2 3 1 (-2) = (1 * Real.sqrt (2 * Real.pi))⁻¹ *
    ∫ ω : ℝ, gaussianWeight ω 3 2 * Real.exp (-(ω - 1) ^ 2 / (4 * (1 : ℝ) ^ 2)) *
      Real.exp (-(ω - (-2)) ^ 2 / (4 * (1 : ℝ) ^ 2)) :=
  gaussian_coefficient_eq_frequency_integral 1 2 3 1 (-2) (by norm_num) (by norm_num)

example : bohrLindbladian data (bohrCoherentCorrection 1 data) (root * root) = 0 :=
  gaussian_balance.2.1

example : gibbsDiscriminant fourth fourthInv
    (bohrLindbladian data (bohrCoherentCorrection 1 data)) root = 0 :=
  (gibbs_discriminant_self_adjoint_and_annihilates
    (by simp [fourth]) (by simp [fourthInv]) fourth_inverse.1 fourth_inverse.2
    fourth_square.1 fourth_square.2 gaussian_balance.2.2.1 gaussian_balance.1
    gaussian_balance.2.2.2).2

/-- The drift witness uses the same jumps and weights as the Gaussian
generator, with a diagonal Hamiltonian added to its coherent correction. -/
private noncomputable def driftHamiltonian : Operator 2 := root

example : (1 / 2 : ℂ) •
    (gibbsDiscriminant fourth fourthInv (fun X =>
      bohrLindbladian data (bohrCoherentCorrection 1 data) X + commutatorSuper driftHamiltonian X)
      root - gibbsDiscriminant fourthInv fourth (fun X =>
      bohrLindbladianAdjoint data (bohrCoherentCorrection 1 data) X +
        coherentSuperDag driftHamiltonian X) root) = 0 := by
  let B := bohrCoherentCorrection 1 data
  let L := bohrLindbladian data B
  let Ldag := bohrLindbladianAdjoint data B
  have driftSwap (X : Operator 2) :
      rootInv * commutatorSuper driftHamiltonian (gammaRho root X) * rootInv =
        commutatorSuper driftHamiltonian X := by
    simp only [commutatorSuper, driftHamiltonian, gammaRho, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul]
    have hleft : rootInv * (root * (root * X * root)) * rootInv = root * X := by
      calc
        _ = (rootInv * root) * root * X * (root * rootInv) := by noncomm_ring
        _ = _ := by simp only [root_inverse.1, root_inverse.2, one_mul, mul_one]
    have hright : rootInv * (root * X * root * root) * rootInv = X * root := by
      calc
        _ = (rootInv * root) * X * root * (root * rootInv) := by noncomm_ring
        _ = _ := by simp only [root_inverse.1, root_inverse.2, one_mul, mul_one]
    rw [hleft, hright]
  have hα : BohrCoeffHermitian ({data with α := fun _ _ => 0} : BohrJumpData 2 (Fin 3)) := by
    intro i j
    simp
  have hadjDrift := (bohr_lindbladian_adjoint
    ({data with α := fun _ _ => 0} : BohrJumpData 2 (Fin 3)) hα driftHamiltonian
    (by simp [driftHamiltonian, root])).1
  have hadjC : IsHSAdjoint (commutatorSuper driftHamiltonian)
      (coherentSuperDag driftHamiltonian) := by
    have h : ∀ X Y : Operator 2, hsPair
        (bohrLindbladian ({data with α := fun _ _ => 0} : BohrJumpData 2 (Fin 3))
          driftHamiltonian X) Y =
        hsPair X (bohrLindbladianAdjoint ({data with α := fun _ _ => 0} : BohrJumpData 2 (Fin 3))
          driftHamiltonian Y) := hadjDrift
    intro X Y
    have hXY := h X Y
    simp only [bohrLindbladian, bohrLindbladianAdjoint, transitionSuper, transitionAdjoint,
      decaySuper, decayOperator, zero_smul, star_zero, Finset.sum_const_zero, zero_mul,
      mul_zero, smul_zero, add_zero] at hXY
    exact hXY
  have hadj : IsHSAdjoint (fun X => L X + commutatorSuper driftHamiltonian X)
      (fun X => Ldag X + coherentSuperDag driftHamiltonian X) := by
    intro X Y
    have hL := gaussian_balance.2.2.1 X Y
    have hC := hadjC X Y
    simp only [hsPair, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add,
      Matrix.trace_add] at hL hC ⊢
    exact congrArg₂ (· + ·) hL hC
  have hdb : IsRhoDetailedBalancedDrift (root * root) root rootInv
      (2 • driftHamiltonian) (fun X => L X + commutatorSuper driftHamiltonian X)
      (fun X => Ldag X + coherentSuperDag driftHamiltonian X) := by
    refine ⟨root_inverse.1, root_inverse.2, rfl, fun X => ?_⟩
    rw [Matrix.mul_add, Matrix.add_mul, ← gaussian_balance.1.2.2.2 X, driftSwap]
    simp only [coherentSuperDag, commutatorSuper, two_smul, Matrix.add_mul, Matrix.mul_add]
    module
  have ht : Ldag 1 + coherentSuperDag driftHamiltonian 1 = 0 := by
    simpa [Ldag, B, coherentSuperDag] using gaussian_balance.2.2.2
  exact (drift_discriminant_parts_annihilate
    (by simp [fourth]) (by simp [fourthInv]) fourth_inverse.1 fourth_inverse.2
    fourth_square.1 hadj hdb ht).2.2

#print axioms bohr_lindbladian_adjoint
#print axioms bohr_detailed_balance_and_stationary
#print axioms gaussian_bohr_detailed_balance_and_stationary
#print axioms gaussian_coefficient_eq_frequency_integral
#print axioms gibbs_discriminant_self_adjoint_and_annihilates
#print axioms drift_discriminant_parts_annihilate

end QatlibTests.NoncommGibbsGaussian
