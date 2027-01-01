/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.Circuit.Continuity
public import Qatlib.Papers.LindbladSim16.MainResults.Euler.Size

@[expose] public section

/-!
# The physical star Hamiltonian of Equation 2

The blank ancilla is none. Its m excited labels store the m jump
matrices as one block column, and no excited labels couple directly.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Star

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.Circuit
open Qatlib.Papers.RepeatedLind23.MainResults.Collision
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.Encoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {D m : ℕ} {t : ℝ}

/-- The environmental output labels use no padding beyond the blank. -/
abbrev Env (m : ℕ) := Option (Fin m)

abbrev Space (D m : ℕ) := Env m × Fin D

abbrev Col (D m : ℕ) := Matrix (Space D m) (Fin D) ℂ

theorem env_size (m : ℕ) : Fintype.card (Env m) = m+1 := by simp [Env]

/-- Embedding of the initial system with the environment at zero. -/
def seed (D m : ℕ) : Col D m :=
  columns (fun j : Env m => if j = none then (1 : Operator D) else 0)

/-- The vector of m jump operators together with the blank zero block. -/
def jumps (S : Spec D m) : Col D m :=
  columns (fun j : Env m => j.elim 0 S.jump)

theorem seed_iso (D m : ℕ) : IsIsometry (seed D m) := by
  rw [IsIsometry,seed,columns_gram,Fintype.sum_option]
  simp

theorem seed_norm (D m : ℕ) : ‖seed D m‖ ≤ 1 := IsIsometry.norm_le_one (seed_iso D m)

variable (S : Spec D m)

theorem jumps_gram : (jumps S)ᴴ * jumps S = gram S.jump := by
  rw [jumps,columns_gram,Fintype.sum_option]
  simp [gram]

theorem seed_read (X : Col D m) : (seed D m)ᴴ * X = slice X none := by
  ext i j
  simp [seed,columns,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_option,slice,
    Matrix.one_apply]

theorem empty_jump : (seed D m)ᴴ * jumps S = 0 := by
  rw [seed_read]
  rfl

theorem jump_empty : (jumps S)ᴴ * seed D m = 0 := by
  rw [← Matrix.conjTranspose_conjTranspose (seed D m),←Matrix.conjTranspose_mul,
    empty_jump,Matrix.conjTranspose_zero]

/-- The actual joint Hamiltonian, in environment-first order. -/
def arrow : Matrix (Space D m) (Space D m) ℂ :=
  jumps S * (seed D m)ᴴ + seed D m * (jumps S)ᴴ

theorem hermitian : (arrow S).IsHermitian := by
  rw [Matrix.IsHermitian,arrow,Matrix.conjTranspose_add,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_conjTranspose,
    add_comm]

theorem first_column : arrow S * seed D m = jumps S := by
  rw [arrow,Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc,
    show (seed D m)ᴴ * seed D m = 1 from seed_iso D m,jump_empty,
    Matrix.mul_one,Matrix.mul_zero,add_zero]

theorem second_column : (arrow S)^2 * seed D m = seed D m * gram S.jump := by
  rw [sq,Matrix.mul_assoc,first_column,arrow,Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc,
    empty_jump,jumps_gram,Matrix.mul_zero,zero_add]

/-- Check every block, including the m-by-m zero corner, of Equation 2. -/
theorem entries (a b : Env m) (i j : Fin D) :
    arrow S (a,i) (b,j) =
      (if b = none then a.elim 0 S.jump i j else 0) +
      (if a = none then (b.elim 0 S.jump)ᴴ i j else 0) := by
  rw [arrow,Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply]
  cases a <;> cases b <;>
    simp [seed,jumps,columns,Matrix.one_apply]

end Qatlib.Papers.LindbladSim16.MainResults.Star
