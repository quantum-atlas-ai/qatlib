/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section

/-!
# Words with individually priced oracle ports

The oracle labels are chosen before matrix binding. A price assigns a
natural number to each label and to a fixed gate. Forward and adjoint
access to the same port carry the same price. This convention permits a
separate pass for each resource. Products act from right to left.
-/

set_option autoImplicit false
noncomputable section

open Matrix

namespace Qatlib.Concepts.ProgramKit

/-- One certified gate or a call to one of the named ports in either direction. -/
inductive PortStep (P I : Type*) [Fintype I] [DecidableEq I] where
  | gate (U : Matrix I I ℂ) (legal : U ∈ Matrix.unitaryGroup I ℂ)
  | forward (p : P)
  | backward (p : P)

/-- The product is in matrix order, with the last instruction applied first. -/
abbrev PortWord (P I : Type*) [Fintype I] [DecidableEq I] := List (PortStep P I)

variable {P I : Type*} [Fintype I] [DecidableEq I]

namespace PortStep

/-- Substitute a matrix for each named port. -/
def matrix (U : P → Matrix I I ℂ) : PortStep P I → Matrix I I ℂ
  | .gate V _ => V
  | .forward p => U p
  | .backward p => (U p)ᴴ

/-- A fixed gate uses the price at `none`. -/
def label : PortStep P I → Option P
  | .gate _ _ => none
  | .forward p | .backward p => some p

/-- Take the adjoint while keeping the port label. -/
def dagger : PortStep P I → PortStep P I
  | .gate V h => .gate Vᴴ (Unitary.star_mem h)
  | .forward p => .backward p
  | .backward p => .forward p

/-- Substitution commutes with taking the adjoint. -/
theorem matrix_dagger (U : P → Matrix I I ℂ) (s : PortStep P I) :
    s.dagger.matrix U = (s.matrix U)ᴴ := by
  cases s <;> simp [dagger,matrix]

/-- Each instruction becomes a unitary when supplied unitary ports. -/
theorem unitary {U : P → Matrix I I ℂ} (hU : ∀ p, U p ∈ Matrix.unitaryGroup I ℂ)
    (s : PortStep P I) : s.matrix U ∈ Matrix.unitaryGroup I ℂ := by
  cases s with
  | gate V h => exact h
  | forward p => exact hU p
  | backward p => exact Unitary.star_mem (hU p)

end PortStep

namespace PortWord

/-- Matrix evaluation in written product order. -/
def matrix (U : P → Matrix I I ℂ) : PortWord P I → Matrix I I ℂ
  | [] => 1
  | s :: w => s.matrix U * matrix U w

/-- Weighted sum of port accesses and fixed gates. -/
def bill (price : Option P → ℕ) : PortWord P I → ℕ
  | [] => 0
  | s :: w => price s.label + bill price w

/-- Reverse a word and take the adjoint at each step. -/
def dagger (w : PortWord P I) : PortWord P I := w.reverse.map PortStep.dagger

/-- Concatenation corresponds to multiplication. -/
theorem matrix_append (U : P → Matrix I I ℂ) (v w : PortWord P I) :
    matrix U (v ++ w) = matrix U v * matrix U w := by
  induction v with
  | nil => simp [matrix]
  | cons s v ih => simp only [List.cons_append,matrix,ih,Matrix.mul_assoc]

/-- The total charge is additive across consecutive words. -/
theorem bill_append (price : Option P → ℕ) (v w : PortWord P I) :
    bill price (v ++ w) = bill price v + bill price w := by
  induction v with
  | nil => simp [bill]
  | cons s v ih => simp only [List.cons_append,bill,ih,add_assoc]

/-- Charging one per instruction recovers the length before any simplification. -/
theorem bill_one (w : PortWord P I) : bill (fun _ => 1) w = w.length := by
  induction w with
  | nil => rfl
  | cons s w ih => simp only [bill,ih,List.length_cons,add_comm]

/-- The reversed word implements the adjoint matrix. -/
theorem matrix_dagger (U : P → Matrix I I ℂ) (w : PortWord P I) :
    matrix U (dagger w) = (matrix U w)ᴴ := by
  induction w with
  | nil => simp [dagger,matrix]
  | cons s w ih =>
    simp only [dagger] at ih ⊢
    rw [List.reverse_cons,List.map_append,matrix_append,ih,List.map_singleton,
      matrix,matrix,Matrix.mul_one,PortStep.matrix_dagger,matrix,conjTranspose_mul]

/-- An adjoint block incurs the same bill as the original. -/
theorem bill_dagger (price : Option P → ℕ) (w : PortWord P I) :
    bill price (dagger w) = bill price w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    simp only [dagger] at ih ⊢
    rw [List.reverse_cons,List.map_append,bill_append,ih,List.map_singleton,
      bill,bill,add_zero,bill,add_comm]
    cases s <;> rfl

/-- The whole word is unitary, including ports with zero price. -/
theorem unitary {U : P → Matrix I I ℂ} (hU : ∀ p, U p ∈ Matrix.unitaryGroup I ℂ)
    (w : PortWord P I) : matrix U w ∈ Matrix.unitaryGroup I ℂ := by
  induction w with
  | nil => exact Submonoid.one_mem _
  | cons s w ih => exact Submonoid.mul_mem _ (s.unitary hU) ih

end PortWord

end Qatlib.Concepts.ProgramKit
