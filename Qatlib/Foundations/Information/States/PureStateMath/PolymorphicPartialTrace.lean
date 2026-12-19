/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

/-!
# Polymorphic partial trace, deferred measurement, and Jamiolkowski fidelity (`Q = 0`)

Provides polymorphic left and right partial trace maps on `Matrix (A × B) (A × B) ℂ` for
arbitrary finite index types `A` and `B`, together with the deferred-measurement branch
decomposition for coherent controlled blocks and the normalized Bell-overlap / Jamiolkowski
Kraus-trace identity.

## Main statements

* `partialTraceLeft`, `partialTraceRight`: polymorphic partial trace over the left or right
  subsystem.
* `trace_partialTraceLeft`, `trace_partialTraceRight`, `partialTraceLeft_kronecker`,
  `partialTraceRight_kronecker`: core trace and Kronecker laws.
* `partialTraceLeft_controlledBlock_conj`: deferred measurement identity equating coherent
  controlled evolution followed by control discard to the branch sum.
* `bellOverlap_eq_trace_div_card`, `entanglementFidelity_eq_trace_normSq_sum`: Jamiolkowski
  Bell overlap and Kraus trace-squared fidelity formula.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Foundations.PureStateMath.PolymorphicPartialTrace

open Matrix
open scoped BigOperators Matrix Kronecker

/-- Partial trace over the left subsystem `A`, returning a matrix on `B`. -/
def partialTraceLeft {A B R : Type*} [Fintype A] [AddCommMonoid R]
    (ρ : Matrix (A × B) (A × B) R) : Matrix B B R :=
  fun i j => ∑ a : A, ρ (a, i) (a, j)

/-- Partial trace over the right subsystem `B`, returning a matrix on `A`. -/
def partialTraceRight {A B R : Type*} [Fintype B] [AddCommMonoid R]
    (ρ : Matrix (A × B) (A × B) R) : Matrix A A R :=
  fun i j => ∑ b : B, ρ (i, b) (j, b)

/-- Entrywise evaluation of `partialTraceLeft`. -/
@[simp] theorem partialTraceLeft_apply {A B R : Type*} [Fintype A] [AddCommMonoid R]
    (ρ : Matrix (A × B) (A × B) R) (i j : B) :
    partialTraceLeft ρ i j = ∑ a : A, ρ (a, i) (a, j) := rfl

/-- Entrywise evaluation of `partialTraceRight`. -/
@[simp] theorem partialTraceRight_apply {A B R : Type*} [Fintype B] [AddCommMonoid R]
    (ρ : Matrix (A × B) (A × B) R) (i j : A) :
    partialTraceRight ρ i j = ∑ b : B, ρ (i, b) (j, b) := rfl

/-- Tracing out the left subsystem preserves the full trace. -/
@[simp] theorem trace_partialTraceLeft {A B R : Type*} [Fintype A] [Fintype B] [AddCommMonoid R]
    (ρ : Matrix (A × B) (A × B) R) :
    (partialTraceLeft ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, partialTraceLeft_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- Tracing out the right subsystem preserves the full trace. -/
@[simp] theorem trace_partialTraceRight {A B R : Type*} [Fintype A] [Fintype B] [AddCommMonoid R]
    (ρ : Matrix (A × B) (A × B) R) :
    (partialTraceRight ρ).trace = ρ.trace := by
  simp [Matrix.trace, Matrix.diag_apply, partialTraceRight_apply, Fintype.sum_prod_type]

/-- `partialTraceLeft` is additive. -/
@[simp] theorem partialTraceLeft_add {A B R : Type*} [Fintype A] [AddCommMonoid R]
    (ρ σ : Matrix (A × B) (A × B) R) :
    partialTraceLeft (ρ + σ) = partialTraceLeft ρ + partialTraceLeft σ := by
  ext i j
  simp [partialTraceLeft, Finset.sum_add_distrib]

/-- `partialTraceLeft` commutes with scalar multiplication. -/
@[simp] theorem partialTraceLeft_smul {A B S R : Type*} [Fintype A] [Semiring S]
    [AddCommMonoid R] [Module S R] (c : S) (ρ : Matrix (A × B) (A × B) R) :
    partialTraceLeft (c • ρ) = c • partialTraceLeft ρ := by
  ext i j
  simp [partialTraceLeft, Finset.smul_sum]

/-- `partialTraceRight` is additive. -/
@[simp] theorem partialTraceRight_add {A B R : Type*} [Fintype B] [AddCommMonoid R]
    (ρ σ : Matrix (A × B) (A × B) R) :
    partialTraceRight (ρ + σ) = partialTraceRight ρ + partialTraceRight σ := by
  ext i j
  simp [partialTraceRight, Finset.sum_add_distrib]

/-- `partialTraceRight` commutes with scalar multiplication. -/
@[simp] theorem partialTraceRight_smul {A B S R : Type*} [Fintype B] [Semiring S]
    [AddCommMonoid R] [Module S R] (c : S) (ρ : Matrix (A × B) (A × B) R) :
    partialTraceRight (c • ρ) = c • partialTraceRight ρ := by
  ext i j
  simp [partialTraceRight, Finset.smul_sum]

/-- `partialTraceLeft` commutes with conjugate transpose. -/
@[simp] theorem partialTraceLeft_conjTranspose {A B : Type*} [Fintype A]
    (ρ : Matrix (A × B) (A × B) ℂ) :
    (partialTraceLeft ρ)ᴴ = partialTraceLeft ρᴴ := by
  ext i j
  simp [partialTraceLeft, Matrix.conjTranspose_apply]

/-- `partialTraceRight` commutes with conjugate transpose. -/
@[simp] theorem partialTraceRight_conjTranspose {A B : Type*} [Fintype B]
    (ρ : Matrix (A × B) (A × B) ℂ) :
    (partialTraceRight ρ)ᴴ = partialTraceRight ρᴴ := by
  ext i j
  simp [partialTraceRight, Matrix.conjTranspose_apply]

/-- Left partial trace of a Kronecker product scales the right factor by `Tr(X)`. -/
@[simp] theorem partialTraceLeft_kronecker {A B R : Type*} [Fintype A] [CommSemiring R]
    (X : Matrix A A R) (Y : Matrix B B R) :
    partialTraceLeft (X ⊗ₖ Y) = X.trace • Y := by
  ext i j
  simp [partialTraceLeft, Matrix.kroneckerMap_apply, Matrix.trace, Matrix.diag_apply,
    Finset.sum_mul]

/-- Right partial trace of a Kronecker product scales the left factor by `Tr(Y)`. -/
@[simp] theorem partialTraceRight_kronecker {A B R : Type*} [Fintype B] [CommSemiring R]
    (X : Matrix A A R) (Y : Matrix B B R) :
    partialTraceRight (X ⊗ₖ Y) = Y.trace • X := by
  ext i j
  simp [partialTraceRight, Matrix.kroneckerMap_apply, Matrix.trace, Matrix.diag_apply,
    Finset.mul_sum, mul_comm]

/-- Coherent controlled block-diagonal operator applying `U c` on target `X` conditioned on
control basis state `c : C`. -/
def controlledBlock {C X : Type*} [DecidableEq C] (U : C → Matrix X X ℂ) :
    Matrix (C × X) (C × X) ℂ :=
  fun a b => if a.1 = b.1 then U a.1 a.2 b.2 else 0

/-- Diagonal control-branch block `(i, j) ↦ ρ (c, i) (c, j)`. -/
def diagonalBranch {C X : Type*} (ρ : Matrix (C × X) (C × X) ℂ) (c : C) : Matrix X X ℂ :=
  fun i j => ρ (c, i) (c, j)

/-- Deferred measurement identity: coherent controlled evolution followed by tracing out the
control equals summing the conditioned branch evolutions. -/
theorem partialTraceLeft_controlledBlock_conj {C X : Type*} [Fintype C] [DecidableEq C] [Fintype X]
    (U : C → Matrix X X ℂ) (ρ : Matrix (C × X) (C × X) ℂ) :
    partialTraceLeft (controlledBlock U * ρ * (controlledBlock U)ᴴ) =
      ∑ c : C, U c * diagonalBranch ρ c * (U c)ᴴ := by
  ext i j
  simp [partialTraceLeft, Matrix.sum_apply, diagonalBranch, controlledBlock, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type, apply_ite, ite_mul]

/-- Normalized computational-basis Bell overlap `(1 / |Q|) ∑_i A_{ii}` of an operator `A`. -/
noncomputable def bellOverlap {Q : Type*} [Fintype Q] [DecidableEq Q]
    (A : Matrix Q Q ℂ) : ℂ :=
  ∑ i : Q, ∑ j : Q, if i = j then A i j / (Fintype.card Q : ℂ) else 0

/-- The Bell overlap equals the normalized trace `Tr(A) / |Q|`. -/
theorem bellOverlap_eq_trace_div_card {Q : Type*} [Fintype Q] [DecidableEq Q]
    (A : Matrix Q Q ℂ) :
    bellOverlap A = A.trace / (Fintype.card Q : ℂ) := by
  unfold bellOverlap Matrix.trace
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_eq_single i]
  · simp
  · intro j hji
    simp [Ne.symm hji]

/-- Jamiolkowski entanglement fidelity identity: the sum of squared Bell overlaps of relative
Kraus operators equals the sum of squared trace magnitudes divided by `|Q|^2`. -/
theorem entanglementFidelity_eq_trace_normSq_sum {Q K : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype K] (relative : K → Matrix Q Q ℂ) :
    (∑ k : K, Complex.normSq (bellOverlap (relative k))) =
      (∑ k : K, Complex.normSq (relative k).trace) / (Fintype.card Q : ℝ) ^ 2 := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [bellOverlap_eq_trace_div_card, Complex.normSq_div, Complex.normSq_natCast, pow_two]

end Qatlib.Foundations.PureStateMath.PolymorphicPartialTrace
