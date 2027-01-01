/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.VariableBath

@[expose] public section

/-!
# Deferred discard for unequal register sizes

The circuit uses the supplied matrix at each occurrence. The terminal
partial trace equals immediate discard after every occurrence. The identity
holds on arbitrary system matrices, including the tests for induced error.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.VariableBath

open Matrix
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TensorRegisters.RegisterModel

variable {D n : ℕ}

private theorem reindex_product {S A : Type} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (e : S ≃ A) (X Y : Matrix S S ℂ) :
    Matrix.reindex e e (X * Y) = Matrix.reindex e e X * Matrix.reindex e e Y :=
  (Matrix.reindexAlgEquiv ℂ ℂ e).map_mul X Y

/-- Earlier gates act as the identity on the final fresh register. -/
theorem idle_extension {A : Fin (n+1) → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (V X : Full D (prior A)) (B : Matrix (A (Fin.last n)) (A (Fin.last n)) ℂ) :
    partitionLift (previous D A) V * append A X B * (partitionLift (previous D A) V)ᴴ =
      append A (V * X * Vᴴ) B := by
  unfold append partitionLift
  rw [Matrix.conjTranspose_reindex, ← reindex_product, ← reindex_product,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- Matrix product of all local operations in chronological order. -/
def circuit {D : ℕ} : {n : ℕ} → (A : Fin n → Type) →
    [∀ i, Fintype (A i)] → [∀ i, DecidableEq (A i)] → Gates D A → Full D A
  | 0, _, _, _, _ => 1
  | k+1, A, _, _, U => partitionLift (active D A) (U (Fin.last k)) *
      partitionLift (previous D A) (circuit (prior A) (fun i => U i.castSucc))

/-- A sequence of local unitaries gives a unitary on the full register. -/
theorem circuit_unitary {A : Fin n → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (U : Gates D A) (hu : ∀ i, U i ∈ Matrix.unitaryGroup _ ℂ) :
    circuit A U ∈ Matrix.unitaryGroup (Space D A) ℂ := by
  induction n with
  | zero => rw [circuit]; exact one_mem _
  | succ k ih =>
    rw [circuit]
    exact mul_mem (Deferred.lift_unitary _ (hu _))
      (Deferred.lift_unitary _ (ih (A := prior A) (fun i => U i.castSucc)
        (fun i => hu i.castSucc)))

/-- Immediate discard after one occurrence. -/
def step {S : Type} [Fintype S] (U : Matrix (Fin D × S) (Fin D × S) ℂ)
    (B : Matrix S S ℂ) (X : Operator D) : Operator D :=
  (U * (X ⊗ₖ B) * Uᴴ).traceRight

/-- Discarding all registers at the end agrees exactly with the ordered local channels. -/
theorem reduced {A : Fin n → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (U : Gates D A) (B : Supply A) (X : Operator D) :
    (circuit A U * (X ⊗ₖ fresh B) * (circuit A U)ᴴ).traceRight =
      Collision.run (fun i => step (U i) (B i)) X := by
  induction n with
  | zero =>
    rw [circuit, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one,
      show (X ⊗ₖ fresh B).traceRight = (fresh B).trace • X from
        PolymorphicPartialTrace.partialTraceRight_kronecker X (fresh B)]
    simp [fresh, productMatrix_trace, Collision.run]
  | succ k ih =>
    let M := partitionLift (active D A) (U (Fin.last k))
    let V := circuit (prior A) (fun i => U i.castSucc)
    let Z := X ⊗ₖ fresh (A := prior A) (fun i => B i.castSucc)
    let C := B (Fin.last k)
    have he : circuit A U * (X ⊗ₖ fresh B) * (circuit A U)ᴴ =
        M * append A (V * Z * Vᴴ) C * Mᴴ := by
      rw [circuit, initial, Matrix.conjTranspose_mul, ← idle_extension]
      simp only [M,V,Z,C,Matrix.mul_assoc]
    rw [he, discard_all, partitionReduce_lift, discard_old]
    unfold V Z
    rw [ih]
    unfold Collision.run
    rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append]
    rfl

end Qatlib.Papers.RepeatedLind23.MainResults.VariableBath
