/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Execution.Programs.QPrograms.ProgramPOVM
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

/-!
# Combining measurements on fresh registers

Relabel outcomes and change the input coordinate system without
changing the measured weight. A second measurement on a fresh
register may depend on the first output. Even then, the joint POVM
acts on the original input and has the expected product rule on
independently prepared factors.

## Main statements

* `weight_pull` transfers a measurement along a basis equivalence.
* `weight_relabel` identifies the probability of a renamed outcome.
* `weight_conditional` evaluates a classically controlled measurement.

For the finite measurement model, see [Watrous2018].

## References

* [Watrous, 2018][Watrous2018]
-/

open Matrix
open scoped Matrix ComplexOrder Kronecker
open Qatlib.Foundations.PureStateMath
namespace Qatlib.Concepts.ProgramKit.Effects

variable {I J X Y : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype X] [Fintype Y]

/-- Read a register in coordinates specified by the given equivalence. -/
def pull (e : J ≃ I) (P : POVM X I) : POVM X J :=
  assemble (fun x => (effect P x).submatrix e e)
    (fun x => (positive P x).submatrix _) (by
      have h : (∑ x, (effect P x).submatrix e e) = (∑ x, effect P x).submatrix e e := by
        ext i j
        simp [Matrix.sum_apply]
      rw [h, total, Matrix.submatrix_one_equiv])

/-- The original probability is recovered after a consistent change of basis labels. -/
theorem weight_pull (e : J ≃ I) (P : POVM X I) (v : QState J) (x : X) :
    weight (pull e P) v x = weight P (v ∘ e.symm) x := by
  let u := v ∘ e.symm
  have h : vecMulVec v (star v) = (vecMulVec u (star u)).submatrix e e := by
    ext i j
    simp [u, vecMulVec_apply]
  change ((effect P x).submatrix e e * vecMulVec v (star v)).trace = _
  rw [h, Matrix.submatrix_mul_equiv]
  exact e.sum_comp (fun i => (effect P x * vecMulVec u (star u)) i i)

/-- Rename each output by a bijection. -/
def relabel (e : X ≃ Y) (P : POVM X I) : POVM Y I :=
  assemble (fun y => effect P (e.symm y)) (fun y => positive P _) (by
    rw [Equiv.sum_comp, total])

/-- A change of outcome labels preserves every trace weight. -/
theorem weight_relabel (e : X ≃ Y) (P : POVM X I) (v : QState I) (y : Y) :
    weight (relabel e P) v y = weight P v (e.symm y) := rfl

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- Tensor product of a fixed matrix and a sum on the right. -/
theorem sum_right (A : Matrix I I ℂ) (B : X → Matrix J J ℂ) :
    ∑ x, A ⊗ₖ B x = A ⊗ₖ (∑ x, B x) := by
  ext i j
  simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- Tensor product of a sum on the left and a fixed matrix. -/
theorem sum_left (A : X → Matrix I I ℂ) (B : Matrix J J ℂ) :
    ∑ x, A x ⊗ₖ B = (∑ x, A x) ⊗ₖ B := by
  ext i j
  simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]

/-- Measure the first register, then select a measurement on the second
register using only the first classical outcome. -/
def conditional (P : POVM X I) (next : X → POVM Y J) : POVM (X × Y) (I × J) :=
  assemble (fun t => effect P t.1 ⊗ₖ effect (next t.1) t.2)
    (fun t => (positive P _).kronecker (positive (next _) _)) (by
      rw [Fintype.sum_prod_type]
      simp only [sum_right, total, sum_left, Matrix.one_kronecker_one])

/-- Two fresh input vectors produce a product of the first weight
and the weight of the chosen continuation. -/
theorem weight_conditional (P : POVM X I) (next : X → POVM Y J)
    (u : QState I) (v : QState J) (x : X) (y : Y) :
    weight (conditional P next) (TensorState u v) (x, y) =
      weight P u x * weight (next x) v y := by
  have h : vecMulVec (TensorState u v) (star (TensorState u v)) =
      vecMulVec u (star u) ⊗ₖ vecMulVec v (star v) := by
    ext i j
    simp only [TensorState, vecMulVec_apply, Pi.star_apply, star_mul,
      Matrix.kroneckerMap_apply]
    ring
  change ((effect P x ⊗ₖ effect (next x) y) *
    vecMulVec (TensorState u v) (star (TensorState u v))).trace = _
  rw [h, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
  rfl

end Qatlib.Concepts.ProgramKit.Effects
