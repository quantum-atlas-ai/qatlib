/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedSearch06.MainResults.Reversal.Orthogonal
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# One change of basis splits every matrix commuting with reversal
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Reversal

open Finset Matrix
open scoped ComplexOrder
open Qatlib.Papers.OrderedSearch06.SdpForm
open Qatlib.Papers.OrderedSearch06.LaurentDefs

variable {n : ℕ}

/-- Move a matrix into the two reversal eigenspaces. -/
def forward (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Label n) (Label n) ℂ :=
  (transform n)ᴴ * M * transform n

/-- Return to the original labels in the ordered list. -/
def backward (B : Matrix (Label n) (Label n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  transform n * B * (transform n)ᴴ

/-- Reconstruction is exact on the original space. -/
theorem reconstruct (M : Matrix (Fin n) (Fin n) ℂ) : backward (forward M) = M := by
  rw [backward,forward,← Matrix.mul_assoc,← Matrix.mul_assoc,right_inverse,Matrix.one_mul,
    Matrix.mul_assoc,right_inverse,Matrix.mul_one]

/-- Reconstruction is also exact in the block coordinates. -/
theorem recover (B : Matrix (Label n) (Label n) ℂ) : forward (backward B) = B := by
  rw [forward,backward,← Matrix.mul_assoc,← Matrix.mul_assoc,left_inverse,Matrix.one_mul,
    Matrix.mul_assoc,left_inverse,Matrix.mul_one]

/-- Multiplication is preserved under the common change of basis. -/
theorem product (A B : Matrix (Fin n) (Fin n) ℂ) :
    forward (A * B) = forward A * forward B := by
  unfold forward
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (transform n) (transform n)ᴴ,right_inverse,Matrix.mul_one]

/-- The two blocks, of the same sizes for all matrices in a given instance. -/
def blocks (A : Matrix (Fin ((n+1)/2)) (Fin ((n+1)/2)) ℂ)
    (B : Matrix (Fin (n/2)) (Fin (n/2)) ℂ) : Matrix (Label n) (Label n) ℂ :=
  fromBlocks A 0 0 B

/-- The two diagonal components in the new basis. -/
def plus (M : Matrix (Fin n) (Fin n) ℂ) :=
  (forward M).submatrix Sum.inl Sum.inl

/-- The sign component has one fewer dimension in the odd case. -/
def minus (M : Matrix (Fin n) (Fin n) ℂ) :=
  (forward M).submatrix Sum.inr Sum.inr

/-- The diagonal sign action is trivial on both diagonal blocks. -/
theorem fixed (A : Matrix (Fin ((n+1)/2)) (Fin ((n+1)/2)) ℂ)
    (B : Matrix (Fin (n/2)) (Fin (n/2)) ℂ) :
    diagonal parity * blocks (n := n) A B * diagonal parity = blocks A B := by
  ext i j
  cases i <;> cases j <;> simp [diagonal_mul,mul_diagonal,parity,blocks]

/-- Reversal invariance forces both off-diagonal blocks to vanish. -/
theorem split_blocks {M : Matrix (Fin n) (Fin n) ℂ}
    (h : counteridentity n * M * counteridentity n = M) :
    forward M = blocks (plus M) (minus M) := by
  have hm := congrArg forward h
  rw [product,product,show forward (counteridentity n) = diagonal parity from diagonalizes n] at hm
  ext i j
  have e := congrFun (congrFun hm i) j
  rw [mul_diagonal,diagonal_mul] at e
  cases i <;> cases j
  · rfl
  · simp only [blocks,fromBlocks_apply₁₂,Matrix.zero_apply]
    simp only [parity,one_mul,mul_neg_one] at e
    linear_combination -e/2
  · simp only [blocks,fromBlocks_apply₂₁,Matrix.zero_apply]
    simp only [parity,neg_one_mul,mul_one] at e
    linear_combination -e/2
  · rfl

/-- Conversely, an arbitrary pair of blocks reconstructs a matrix
commuting with the original counteridentity. -/
theorem unsplit (A : Matrix (Fin ((n+1)/2)) (Fin ((n+1)/2)) ℂ)
    (B : Matrix (Fin (n/2)) (Fin (n/2)) ℂ) :
    let M := backward (blocks (n := n) A B)
    counteridentity n * M * counteridentity n = M := by
  intro M
  apply Function.LeftInverse.injective (f := forward) (g := backward) reconstruct
  rw [product,product,show forward (counteridentity n) = diagonal parity from diagonalizes n]
  dsimp only [M]
  rw [recover,fixed]

end Qatlib.Papers.OrderedSearch06.MainResults.Reversal
