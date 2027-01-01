/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.BathRegister
public import Qatlib.Papers.RepeatedLind23.MainResults.CollisionPass

@[expose] public section

/-!
# The same interaction sequence with all bath qubits retained

At step `i`, the unitary acts on the system and bit `i`, with identities
on the other factors. Tracing at the end gives the ordered fold with
trace-and-refresh after each interaction, as in Eq. (29).
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Deferred

open Matrix
open scoped Matrix.Norms.L2Operator

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open scoped Kronecker ComplexOrder
open Qatlib.Concepts.TensorRegisters.RegisterModel
open Qatlib.Papers.RepeatedLind23.MainResults.Thermal (Joint)

variable {D n : ℕ}

private theorem reindex_product {S A : Type} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (e : S ≃ A) (X Y : Matrix S S ℂ) :
    Matrix.reindex e e (X * Y) = Matrix.reindex e e X * Matrix.reindex e e Y :=
  (Matrix.reindexAlgEquiv ℂ ℂ e).map_mul X Y

theorem lift_unitary {S A B : Type} [Fintype S] [Fintype A] [Fintype B]
    [DecidableEq S] [DecidableEq A] [DecidableEq B]
    (e : S ≃ A × B) {U : Matrix A A ℂ} (hU : U ∈ Matrix.unitaryGroup A ℂ) :
    partitionLift e U ∈ Matrix.unitaryGroup S ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU ⊢
  rw [partitionLift, Matrix.conjTranspose_reindex, ← reindex_product,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    hU, Matrix.one_mul, Matrix.one_kronecker_one]
  exact (Matrix.reindexAlgEquiv ℂ ℂ e.symm).map_one

theorem idle_extension (V X : Full D n) (B : Operator 2) :
    partitionLift (previous D n) V * append X B * (partitionLift (previous D n) V)ᴴ =
      append (V * X * Vᴴ) B := by
  unfold append partitionLift
  rw [Matrix.conjTranspose_reindex, ← reindex_product, ← reindex_product,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- A product of exactly the given system-bath unitaries on the full register. -/
def circuit : {k : ℕ} → (Fin k → Joint D) → Full D k
  | 0, _ => 1
  | k+1, U => partitionLift (active D k) (U (Fin.last k)) *
      partitionLift (previous D k) (circuit (fun i : Fin k => U i.castSucc))

theorem circuit_unitary {U : Fin n → Joint D}
    (hu : ∀ i, U i ∈ Matrix.unitaryGroup (Fin D × Fin 2) ℂ) :
    circuit U ∈ Matrix.unitaryGroup (Space D n) ℂ := by
  induction n with
  | zero => rw [circuit]; exact one_mem _
  | succ k ih =>
    rw [circuit]
    exact mul_mem (lift_unitary _ (hu _))
      (lift_unitary _ (ih (U := fun i => U i.castSucc) (fun i => hu i.castSucc)))

theorem reduced (U : Fin n → Joint D) (B : Fin n → Operator 2) (X : Operator D) :
    (circuit U * (X ⊗ₖ fresh B) * (circuit U)ᴴ).traceRight =
      Collision.run (fun i => riStepMap (U i) (B i)) X := by
  induction n with
  | zero =>
    rw [circuit, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one,
      show (X ⊗ₖ fresh B).traceRight = (fresh B).trace • X from
        PolymorphicPartialTrace.partialTraceRight_kronecker X (fresh B)]
    simp [fresh, productMatrix_trace, Collision.run]
  | succ k ih =>
    let A := partitionLift (active D k) (U (Fin.last k))
    let V := circuit (fun i : Fin k => U i.castSucc)
    let Z := X ⊗ₖ fresh (fun i : Fin k => B i.castSucc)
    let C := B (Fin.last k)
    have he : circuit U * (X ⊗ₖ fresh B) * (circuit U)ᴴ =
        A * append (V * Z * Vᴴ) C * Aᴴ := by
      rw [circuit, initial, Matrix.conjTranspose_mul, ← idle_extension]
      simp only [A,V,Z,C,Matrix.mul_assoc]
    rw [he, discard_all, partitionReduce_lift, discard_old]
    unfold V Z
    rw [ih]
    unfold Collision.run
    rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append]
    rfl

end Qatlib.Papers.RepeatedLind23.MainResults.Deferred
