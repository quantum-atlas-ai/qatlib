/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Implementation.ResetVelocity
public import Qatlib.Foundations.Information.Instruments.InstrumentCore.ProjectiveMeasurement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Projecting onto the complement of the initialized sector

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
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.Operator.Functions.MatrixExpTrace.HermitianEvolutionDeriv
variable {I : Type} [Fintype I] [DecidableEq I]
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
variable {b : Fin E}


namespace ResetExample

/-- The projector for the outcome that the ancilla is still in its initial basis state. -/
def stays (D : ℕ) (b : Fin E) := insert D b * (insert D b)ᴴ

theorem stays_squared (D : ℕ) (b : Fin E) :
    stays D b * stays D b = stays D b := by
  rw [stays,←Matrix.mul_assoc,Matrix.mul_assoc (insert D b),insert_isometry,Matrix.mul_one]

theorem stays_adjoint (D : ℕ) (b : Fin E) : (stays D b)ᴴ = stays D b := by
  rw [stays,conjTranspose_mul,conjTranspose_conjTranspose]

theorem measurement (D : ℕ) (b : Fin E) : IsOrthogonalProjector (stays D b) :=
  ⟨stays_squared D b,stays_adjoint D b⟩

/-- The complementary outcome is contractive on arbitrary unnormalized vectors. -/
theorem outside_bound (D : ℕ) (b : Fin E) : ‖1 - stays D b‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (1 - stays D b)
  rw [conjTranspose_sub,conjTranspose_one,stays_adjoint,sub_mul,Matrix.one_mul,
    mul_sub,Matrix.mul_one,stays_squared,sub_self,sub_zero] at h
  by_contra! h₁
  exact (ne_of_lt (lt_mul_of_one_lt_right (by linarith) h₁)) h

theorem stays_insert (D : ℕ) (b : Fin E) : stays D b * insert D b = insert D b := by
  rw [stays,Matrix.mul_assoc,insert_isometry,Matrix.mul_one]

/-- Before time evolution the complement has no amplitude. -/
theorem blank_zero (D : ℕ) (b : Fin E) : (1 - stays D b) * insert D b = 0 := by
  rw [Matrix.sub_mul,Matrix.one_mul,stays_insert,sub_self]

/-- The occupied column of the diagonal part consists exactly of the original diagonal block. -/
theorem diagonal_input (H : Joint D E) (b : Fin E) :
    mainPart H * insert D b = insert D b * block b H := by
  have sel (A : Joint D E) (i : Fin D × Fin E) (j : Fin D) :
      (A * insert D b) i j = A i (j,b) := by
    simp [Matrix.mul_apply,Reset.insert]
  ext ⟨i,a⟩ j
  rw [sel]
  by_cases h : a = b
  · subst a
    simp [Matrix.mul_apply,Reset.insert,mainPart,block]
  · simp [Matrix.mul_apply,Reset.insert,mainPart,h]

/-- On the occupied sector the off-diagonal action is a projection of the full action. -/
theorem off_input (H : Joint D E) (b : Fin E) :
    (H - mainPart H) * insert D b = (1 - stays D b) * H * insert D b := by
  rw [Matrix.sub_mul,diagonal_input,block_eq,sub_mul,Matrix.one_mul,Matrix.sub_mul,stays]
  simp only [Matrix.mul_assoc]

end ResetExample

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
