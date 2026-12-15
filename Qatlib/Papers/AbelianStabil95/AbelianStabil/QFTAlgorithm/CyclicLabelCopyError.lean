/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.Tensor
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Coherent record-dependent copying into a clean label register

[Kitaev1995], Section 5, Equation (23). A reversible copy reads
the label as a function of a computational-basis record. For a
clean output register the exact squared error of this copy is
twice the Born mass of records with the wrong label.
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped BigOperators

namespace Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm

variable {R A : Type} [Fintype R] [DecidableEq R] [AddGroup A] [Fintype A] [DecidableEq A]

/-- The reversible label addition on the output register controlled
by the record, without measuring or changing the record. -/
def recordLabelPermutation (f : R → A) : Equiv.Perm (R × A) where
  toFun x := (x.1, x.2+f x.1)
  invFun x := (x.1, x.2-f x.1)
  left_inv x := by simp
  right_inv x := by simp

/-- Applying the coherent copy matrix to a clean label register
joins every amplitude with the label of its own record. -/
theorem record_label_copy_on_zero (f : R → A) (v : QState R) :
    permMatrix (recordLabelPermutation f) *ᵥ TensorState v (Ket (0 : A)) =
      fun x => v x.1 * Ket (f x.1) x.2 := by
  funext x
  obtain ⟨u,b⟩ := x
  simp only [permMatrix, Matrix.of_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    TensorState, recordLabelPermutation, Equiv.coe_fn_mk]
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single (0 : A)]
    · simp [Qatlib.Foundations.PureStateMath.Ket, mul_comm]
    · intro j _ hj
      simp [Qatlib.Foundations.PureStateMath.Ket, hj]
    · simp
  · intro t _ ht
    simp [Ne.symm ht]
  · simp

/-- On initially zero labels, the coherent copy differs from
copying the correct label only on the wrong-record amplitudes.
Each wrong record contributes two orthogonal output labels. -/
theorem record_label_copy_error_sq (f : R → A) (v : QState R) (a : A) :
    ∑ x, ‖(permMatrix (recordLabelPermutation f) *ᵥ TensorState v (Ket (0 : A))) x -
      (TensorState v (Ket a)) x‖^2 =
      2 * ∑ r ∈ Finset.univ.filter (fun r => f r ≠ a), ‖v r‖^2 := by
  rw [record_label_copy_on_zero, Fintype.sum_prod_type, Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : f r = a
  · simp [TensorState, h]
  · simp only [TensorState]
    have he (b : A) : ‖v r*Ket (f r) b-v r*Ket a b‖^2 =
        (if b=f r then ‖v r‖^2 else 0) + (if b=a then ‖v r‖^2 else 0) := by
      by_cases hf : b=f r
      · subst b
        simp [Qatlib.Foundations.PureStateMath.Ket, h]
      · by_cases ha : b=a
        · subst b
          simp [Qatlib.Foundations.PureStateMath.Ket, Ne.symm h]
        · simp [Qatlib.Foundations.PureStateMath.Ket, hf, ha]
    simp_rw [he]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp [two_mul, h]

end Qatlib.Papers.AbelianStabil95.AbelianStabil.QFTAlgorithm
