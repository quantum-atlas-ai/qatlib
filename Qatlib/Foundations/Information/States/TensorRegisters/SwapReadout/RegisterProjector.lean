/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.Tensor

@[expose] public section

/-!
# SWAP projector and trace on a finite register

The declaration names are retained for downstream consumers.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.StateHSP24.MainResults

open Matrix
open Qatlib.Foundations.PureStateMath
open scoped BigOperators ComplexOrder

/-- The trace of a Kronecker product factors over arbitrary finite indices. -/
theorem trace_tensorGate_gen {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    (TensorGate A B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, tensorGate_apply]
  rw [Finset.sum_mul_sum]

/-- The SWAP operator `SWAP |i⟩|j⟩ = |j⟩|i⟩` on an arbitrary finite register. -/
def swapOpGen (I : Type*) [DecidableEq I] : Matrix (I × I) (I × I) ℂ :=
  fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- `SWAP` is an involution. -/
theorem swapOpGen_mul_self {I : Type*} [Fintype I] [DecidableEq I] :
    swapOpGen I * swapOpGen I = 1 := by
  classical
  ext p q
  obtain ⟨i, j⟩ := p
  obtain ⟨k, l⟩ := q
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp only [swapOpGen, Matrix.one_apply, Prod.mk.injEq]
      by_cases h : i = k ∧ j = l
      · obtain ⟨rfl, rfl⟩ := h
        simp
      · have h' : ¬(j = l ∧ i = k) := fun hh => h ⟨hh.2, hh.1⟩
        rw [ite_eq_right h', ite_eq_right h]
        simp
    · intro yy _ hy
      by_cases h : i = yy
      · exact absurd h.symm hy
      · simp [swapOpGen, h]
    · intro h
      exact absurd (Finset.mem_univ i) h
  · intro xx _ hx
    by_cases h : j = xx
    · exact absurd h.symm hx
    · simp [swapOpGen, h]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- `SWAP` is self-adjoint. -/
theorem swapOpGen_conjTranspose {I : Type*} [Fintype I] [DecidableEq I] :
    (swapOpGen I)ᴴ = swapOpGen I := by
  classical
  ext p q
  obtain ⟨i, j⟩ := p
  obtain ⟨k, l⟩ := q
  simp only [Matrix.conjTranspose_apply, swapOpGen]
  by_cases h : k = j ∧ l = i
  · obtain ⟨rfl, rfl⟩ := h
    simp only [and_self, ite_true, star_one]
  · have h' : ¬(i = l ∧ j = k) := by
      rintro ⟨rfl, rfl⟩
      exact h ⟨rfl, rfl⟩
    rw [ite_eq_right h, ite_eq_right h', star_zero]

/-- The projector `Π_SWAP = ½ (I + SWAP)` onto the symmetric subspace. -/
def swapProjectorGen (I : Type*) [Fintype I] [DecidableEq I] :
    Matrix (I × I) (I × I) ℂ :=
  (1 / 2 : ℂ) • (1 + swapOpGen I)

/-- `Π_SWAP` is idempotent. -/
theorem swapProjectorGen_mul_self {I : Type*} [Fintype I] [DecidableEq I] :
    swapProjectorGen I * swapProjectorGen I = swapProjectorGen I := by
  have h : (1 + swapOpGen I) * (1 + swapOpGen I) = (2 : ℂ) • (1 + swapOpGen I) := by
    rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, swapOpGen_mul_self]
    module
  rw [swapProjectorGen, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h, smul_smul]
  norm_num

/-- `Π_SWAP` is self-adjoint, hence an orthogonal projector. -/
theorem swapProjectorGen_conjTranspose {I : Type*} [Fintype I] [DecidableEq I] :
    (swapProjectorGen I)ᴴ = swapProjectorGen I := by
  rw [swapProjectorGen, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, swapOpGen_conjTranspose]
  norm_num

/-- **Proposition 4**, general register: `Tr(SWAP · (A ⊗ B)) = Tr(A B)`. -/
theorem trace_swapOpGen_tensorGate {I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℂ) : (swapOpGen I * TensorGate A B).trace = (A * B).trace := by
  classical
  rw [Matrix.trace, Fintype.sum_prod_type]
  have hleft : ∀ i j : I, (swapOpGen I * TensorGate A B) (i, j) (i, j) = A j i * B i j := by
    intro i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp only [swapOpGen, tensorGate_apply]
        simp
      · intro yy _ hy
        by_cases h : i = yy
        · exact absurd h.symm hy
        · simp [swapOpGen, h]
      · intro h
        exact absurd (Finset.mem_univ i) h
    · intro xx _ hx
      by_cases h : j = xx
      · exact absurd h.symm hx
      · simp [swapOpGen, h]
    · intro h
      exact absurd (Finset.mem_univ j) h
  simp only [Matrix.diag_apply, hleft]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]

end Qatlib.Papers.StateHSP24.MainResults
