module

import Qatlib.Concepts.AltOperator.ControlledMix

set_option warningAsError true

open Qatlib.Concepts.AltOperator
open scoped Matrix.Norms.Operator

example : toggleFlag id (true, false) = (true, true) ∧
    toggleFlag id (true, true) = (true, false) := by decide

example (G : Matrix (Fin 2) (Fin 2) ℂ) :
    NormedSpace.exp (predicateGenerator id G) ((0 : Fin 2), false) (1, false) = 0 := by
  rw [exp_predicate_generator, Matrix.blockDiagonal_apply_eq]
  simp

private def feasibleTarget (i : Fin 3) : Bool := decide (i ≠ 2)

private noncomputable def coupledGenerator : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => if i = 2 ∨ j = 2 then 0 else if i < j then 1 else if j < i then -1 else 0

example : feasibleTarget 0 = true ∧ feasibleTarget 1 = true ∧ feasibleTarget 2 = false ∧
    coupledGenerator 0 1 = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

example (i j : Fin 3) (hne : feasibleTarget i ≠ feasibleTarget j) :
    NormedSpace.exp (predicateGenerator id coupledGenerator) (i, true) (j, true) = 0 := by
  apply predicate_rotation_preserves_feasible id (fun _ => feasibleTarget) _ _ true i j hne
  · intro _ _ i j hne
    by_cases hi : i = 2 <;> by_cases hj : j = 2 <;>
      simp_all [feasibleTarget, coupledGenerator]

example (i j : Fin 3) :
    NormedSpace.exp (predicateGenerator id coupledGenerator) (i, false) (j, false) =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) i j := by
  simp [exp_predicate_generator, Matrix.blockDiagonal_apply_eq]
