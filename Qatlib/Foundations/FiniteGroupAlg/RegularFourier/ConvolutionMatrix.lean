/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Abel

/-!
# The finite additive regular representation

The matrix of a translation sends the basis vector at `y` to the one at `y + g`.
The convolution matrix has entry `f (x - y)` in row `x`, column `y`. Its first
column recovers the coefficients, and multiplication implements convolution.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Foundations.FiniteGroupAlg.RegularFourier

open Matrix

variable {G R : Type*} [AddCommGroup G]

/-- The matrix of convolution by the coefficient function `f`. -/
def convolutionMatrix (f : G → R) : Matrix G G R :=
  fun x y => f (x - y)

/-- The entry in the identity column is the original coefficient. -/
@[simp] theorem convolutionMatrix_zero_column (f : G → R) (x : G) :
    convolutionMatrix f x 0 = f x := by
  simp [convolutionMatrix]

/-- All diagonal entries equal the coefficient at the identity. -/
@[simp] theorem convolutionMatrix_diag (f : G → R) (x : G) :
    convolutionMatrix f x x = f 0 := by
  simp [convolutionMatrix]

/-- The regular matrix determines its coefficients uniquely. -/
theorem convolutionMatrix_injective : Function.Injective (convolutionMatrix (G := G) (R := R)) :=
  fun _ _ h => funext fun x => by
    simpa only [convolutionMatrix_zero_column] using congrArg (fun A : Matrix G G R => A x 0) h

section Semiring

variable [Semiring R] [Fintype G] [DecidableEq G]

/-- The permutation matrix of addition by `g`. -/
def shiftMatrix (g : G) : Matrix G G R :=
  fun x y => if x = y + g then 1 else 0

/-- Right multiplication by a shift translates the column index. -/
theorem mul_shiftMatrix_apply (A : Matrix G G R) (g x y : G) :
    (A * shiftMatrix (R := R) g) x y = A x (y + g) := by
  simp [Matrix.mul_apply, shiftMatrix, mul_ite]

/-- Left multiplication by a shift subtracts its parameter from the row index. -/
theorem shiftMatrix_mul_apply (A : Matrix G G R) (g x y : G) :
    (shiftMatrix (R := R) g * A) x y = A (x - g) y := by
  simp [Matrix.mul_apply, shiftMatrix, eq_comm (a := x), ← eq_sub_iff_add_eq, ite_mul]

omit [Fintype G] in
/-- Translation by zero acts as the identity. -/
@[simp] theorem shiftMatrix_zero : shiftMatrix (R := R) (0 : G) = 1 := by
  ext x y
  simp [shiftMatrix, Matrix.one_apply]

/-- Composition of translations adds their parameters. -/
theorem shiftMatrix_mul (g h : G) :
    shiftMatrix (R := R) g * shiftMatrix h = shiftMatrix (g + h) := by
  ext x y
  rw [mul_shiftMatrix_apply]
  simp [shiftMatrix, add_right_comm, add_assoc]

/-- Group convolution sums `f (x - t) * g t` over all translations `t`. -/
def convolution (f g : G → R) (x : G) : R :=
  ∑ t, f (x - t) * g t

omit [DecidableEq G] in
/-- The regular matrix representation sends convolution to matrix multiplication. -/
theorem convolutionMatrix_mul (f g : G → R) :
    convolutionMatrix f * convolutionMatrix g = convolutionMatrix (convolution f g) := by
  ext x y
  rw [Matrix.mul_apply]
  change (∑ t, f (x - t) * g (t - y)) = ∑ t, f (x - y - t) * g t
  calc
    _ = ∑ t, f (x - (t + y)) * g (t + y - y) :=
      (Equiv.sum_comp (Equiv.addRight y) (fun t => f (x - t) * g (t - y))).symm
    _ = _ := by
      simp only [add_sub_cancel_right]
      exact Finset.sum_congr rfl fun t _ => by rw [sub_sub, add_comm y t]

/-- A convolution matrix is the linear combination of shifts with the given coefficients. -/
theorem convolutionMatrix_eq_sum_shiftMatrix (f : G → R) :
    convolutionMatrix f = ∑ g, f g • shiftMatrix g := by
  ext x y
  simp [convolutionMatrix, shiftMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    mul_ite, eq_comm (a := x), add_comm y, ← eq_sub_iff_add_eq]

/-- The commutant of all regular translations consists exactly of the convolution matrices. -/
theorem commute_shifts_iff (A : Matrix G G R) :
    (∀ g : G, A * shiftMatrix (R := R) g = shiftMatrix g * A) ↔
      ∃ f : G → R, A = convolutionMatrix f := by
  constructor
  · intro h
    refine ⟨fun x => A x 0, ?_⟩
    ext x y
    simpa [mul_shiftMatrix_apply, shiftMatrix_mul_apply, convolutionMatrix] using
      congrArg (fun B : Matrix G G R => B x 0) (h y)
  · rintro ⟨f, rfl⟩ g
    ext x y
    rw [mul_shiftMatrix_apply, shiftMatrix_mul_apply]
    unfold convolutionMatrix
    congr 1
    abel

end Semiring
end Qatlib.Foundations.FiniteGroupAlg.RegularFourier
