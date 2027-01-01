/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Reset.Effective
public import Qatlib.Concepts.Information.Channels.ReferenceError.RefTraceError.TensorOperatorNorm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A normalized joint Hamiltonian with a larger off-diagonal part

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


namespace ResetExample

/-- Reflection about the uniform direction of a three-level ancillary register. -/
def reflector : Operator 3 :=
  Matrix.of fun i j => if i = j then -(1/3 : ℂ) else 2/3

/-- One system qubit, with the ancillary factor on the right as in the library convention. -/
def model : Joint 2 3 := (1 : Operator 2) ⊗ₖ reflector

/-- The matrix supported on pairs of unequal ancillary labels in (115). -/
def off : Joint 2 3 := model + (1/3 : ℂ) • (1 : Joint 2 3)

/-- The reflection is Hermitian. -/
theorem hermitian_base : reflector.IsHermitian := by
  ext i j
  by_cases h : i = j
  · subst j
    norm_num [reflector]
  · norm_num [reflector,h,Ne.symm h]

/-- The product with its adjoint is exactly the identity. -/
theorem square_base : reflector * reflector = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [reflector,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply]

/-- The joint Hamiltonian is admissible for Lemma 4. -/
theorem hermitian : model.IsHermitian := by
  rw [Matrix.IsHermitian,model,conjTranspose_kronecker,hermitian_base.eq,conjTranspose_one]

/-- Involutivity on the entire joint space. -/
theorem square : model * model = 1 := by
  rw [model,← Matrix.mul_kronecker_mul,one_mul,square_base,one_kronecker_one]

/-- Normalization is checked in spectral norm. -/
theorem norm : ‖model‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [sq,←Matrix.l2_opNorm_conjTranspose_mul_self,hermitian.eq,square,norm_one,one_pow]

/-- Each diagonal block is minus a third of the system identity. -/
theorem diagonal (b : Fin 3) : block b model = -(1/3:ℂ) • (1 : Operator 2) := by
  ext i j
  simp only [block,model,Matrix.submatrix_apply,Matrix.kronecker_apply,reflector,
    Matrix.of_apply,ite_true,Matrix.smul_apply,smul_eq_mul]
  ring

/-- The proposed corner is a valid local generator but has norm strictly below one. -/
theorem corner (b : Fin 3) : ‖block b model‖ = 1/3 := by
  rw [diagonal,norm_smul,norm_neg,norm_one]
  norm_num

/-- Entrywise identification of the part remaining after diagonal blocks are deleted. -/
theorem off_entries (i j : Fin 2) (a b : Fin 3) :
    off (i,a) (j,b) = if a = b then 0 else model (i,a) (j,b) := by
  by_cases h : a = b
  · subst b
    by_cases hi : i = j <;> simp [off,model,reflector,hi]
  · simp [off,h]

end ResetExample

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
