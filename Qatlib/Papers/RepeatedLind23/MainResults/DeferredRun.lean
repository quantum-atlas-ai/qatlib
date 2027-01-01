/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.DeferredPass
public import Qatlib.Papers.RepeatedLind23.MainResults.CollisionExpansion

@[expose] public section

/-!
# All passes on a single fresh-bath register

Figures 1 and 2 have the same reduced dynamics. The first circuit uses
one dedicated qubit per interaction. The second applies the same list of
two-register steps, each with a single supplied bath qubit.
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
open Qatlib.Foundations.Operator.Functions.MatrixExpTrace.HermitianEvolutionDeriv

variable {D m : ℕ}

/-- Bath labels in execution order for `n` passes, with repetitions retained. -/
def order (m n : ℕ) : List (Fin m) := (List.replicate n (List.ofFn id)).flatten

theorem length_order (m n : ℕ) : (order m n).length = m * n := by
  induction n with
  | zero => simp [order]
  | succ n ih =>
    unfold order at *
    rw [List.replicate_succ, List.flatten_cons, List.length_append, List.length_ofFn, ih,
      Nat.mul_succ, Nat.add_comm]

/-- Repeat a label-indexed family in the same order as the collision map. -/
def repeated {α : Type} (f : Fin m → α) (n : ℕ) : Fin (order m n).length → α :=
  f ∘ (order m n).get

theorem repeat_run (f : Fin m → Operator D → Operator D) (n : ℕ) (X : Operator D) :
    Collision.run (repeated f n) X = (Collision.run f)^[n] X := by
  unfold Collision.run repeated
  rw [← List.map_ofFn, List.ofFn_get]
  induction n generalizing X with
  | zero => simp [order]
  | succ n ih =>
    unfold order at *
    rw [List.replicate_succ, List.flatten_cons, List.map_append, List.foldl_append,
      List.map_ofFn, Function.iterate_succ_apply]
    exact ih _

/-- Full-register product for an arbitrary unitary family. -/
def program (U : Fin m → Joint D) (n : ℕ) := circuit (repeated U n)

/-- Tensor of all supplied bath states, including new copies at each pass. -/
def supply (B : Fin m → Operator 2) (n : ℕ) := fresh (repeated B n)

theorem reduced_program (U : Fin m → Joint D) (B : Fin m → Operator 2) (n : ℕ)
    (X : Operator D) :
    (program U n * (X ⊗ₖ supply B n) * (program U n)ᴴ).traceRight =
      (Collision.run (fun i => riStepMap (U i) (B i)))^[n] X := by
  unfold program supply
  rw [reduced]
  exact repeat_run (fun i => riStepMap (U i) (B i)) n X

/-- Powered version of Eq. (29), with the adjoint and order of Eq. (5).
The width counts bath qubits. Purification work registers are separate. -/
theorem exact_program {H : Fin m → Joint D} (hh : ∀ i, (H i).IsHermitian)
    {B : Fin m → Operator 2} (hb : ∀ i, IsDensityOperator (B i)) (t : ℝ) (n : ℕ) :
    let U := fun i => NormedSpace.exp (Collision.exponent (H i) (t / n))
    let W := program U n
    let Y := supply B n
    (order m n).length = m * n ∧ Fintype.card (Bank (order m n).length) = 2 ^ (m*n) ∧
    Y.PosSemidef ∧ Y.trace = 1 ∧ W ∈ Matrix.unitaryGroup (Space D (order m n).length) ℂ ∧
    ∀ X, (W * (X ⊗ₖ Y) * Wᴴ).traceRight = riComposite H B t n X := by
  have hU (i : Fin m) : NormedSpace.exp (Collision.exponent (H i) (t / n)) ∈
      Matrix.unitaryGroup (Fin D × Fin 2) ℂ := by
    rw [Collision.exponent, ← neg_mul]
    exact hermitian_exp_mem_unitaryGroup (H i) (hh i) _
  let U := fun i => NormedSpace.exp (Collision.exponent (H i) (t / n))
  have hW := circuit_unitary (U := repeated U n) (fun i => hU ((order m n).get i))
  obtain ⟨hp,ht⟩ := fresh_density (B := repeated B n) (fun i => hb ((order m n).get i))
  exact ⟨length_order _ _,by rw [bank_card, length_order],hp,ht,hW,reduced_program U B n⟩

end Qatlib.Papers.RepeatedLind23.MainResults.Deferred
