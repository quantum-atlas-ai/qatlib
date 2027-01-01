/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.ResetPrice
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A norm-one joint reflection in every positive pair of dimensions

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.LindbladSim16.MainResults.Reset
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Concepts.ReferenceError.RefTraceError
variable {δ : ℝ}
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Foundations.OperatorErrors.OperatorError
variable {D E : ℕ}


namespace ResetExample

/-- Orthogonal projection onto the uniform ancillary vector. -/
def flat (E : ℕ) : Operator E := Matrix.of fun _ _ => (E:ℂ)⁻¹

/-- Uniform ancillary projection including the idle system. -/
def project (D E : ℕ) : Joint D E := (1 : Operator D) ⊗ₖ flat E

/-- Reflection fixing the range of the uniform projection. -/
def extreme (D E : ℕ) : Joint D E := (2:ℂ) • project D E - 1

theorem flat_square [NeZero E] : flat E * flat E = flat E := by
  ext i j
  simp only [Matrix.mul_apply,flat,Matrix.of_apply,Fin.sum_const,nsmul_eq_mul]
  rw [←mul_assoc,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne E)),one_mul]

theorem project_square (D : ℕ) [NeZero E] : project D E * project D E = project D E := by
  rw [project,←Matrix.mul_kronecker_mul,flat_square,one_mul]

theorem project_hermitian (D E : ℕ) : (project D E)ᴴ = project D E := by
  have h : (flat E)ᴴ = flat E := by
    ext i j
    simp [flat]
  rw [project,conjTranspose_kronecker,conjTranspose_one,h]

theorem extreme_hermitian (D E : ℕ) : (extreme D E).IsHermitian := by
  rw [Matrix.IsHermitian,extreme,conjTranspose_sub,conjTranspose_smul,
    project_hermitian,conjTranspose_one]
  norm_num

theorem extreme_square (D : ℕ) [NeZero E] :
    extreme D E * extreme D E = 1 := by
  rw [extreme,sub_mul,mul_sub,Matrix.one_mul,Matrix.mul_one,
    Matrix.smul_mul,Matrix.mul_smul,project_square]
  module

/-- The example satisfies the joint spectral-norm promise. -/
theorem extreme_unit [NeZero D] [NeZero E] : ‖extreme D E‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [sq,←Matrix.l2_opNorm_conjTranspose_mul_self,(extreme_hermitian D E).eq,
    extreme_square,norm_one,one_pow]

theorem project_ne [NeZero D] [NeZero E] : project D E ≠ 0 := by
  intro h
  have h₁ := congrArg (fun P : Joint D E => P (0,0) (0,0)) h
  simp [project,flat,NeZero.ne E] at h₁

/-- The diagonal of this joint reflection is scalar on the entire joint space. -/
theorem extreme_diagonal (D E : ℕ) :
    mainPart (extreme D E) = ((2:ℂ) * (E:ℂ)⁻¹ - 1) • (1 : Joint D E) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases ha : a = b
  · subst b
    by_cases hi : i = j <;>
      simp [mainPart,extreme,project,flat,Matrix.one_apply,hi]
  · simp [mainPart,ha]

end ResetExample

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
