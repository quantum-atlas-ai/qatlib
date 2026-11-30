/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.VariationalOpt.OptimizerModel.ReplayStability
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Finite optimizer and replay consumer

Two starts with different update budgets use observed feedback and compete by a quadratic
score. The fixed-coordinate and replay examples check that the exported API reduces in an
ordinary module and that a change in angles can change a two-level quantum state.
-/

open Qatlib.Concepts.VariationalOpt.OptimizerModel
open Matrix
open scoped Matrix.Norms.L2Operator

private def angle (x : ℝ) : Angles (Fin 1) := WithLp.toLp 2 (fun _ => x)

private noncomputable def objective (a : Angles (Fin 1)) : ℝ := (a 0) ^ 2

private noncomputable def runs (i : Fin 2) : Trial (Angles (Fin 1)) (Angles (Fin 1)) where
  initial := angle (4 + i.val)
  updates := i.val + 1
  probesPerUpdate := 1
  initialState := id
  angles := id
  angles_initialState := fun _ => rfl
  probe := fun _ a _ => a
  observe := fun _ _ a => a 0
  advance := fun _ _ ys => angle (ys 0 - (1 + i.val))
  review := objective

example : (runs 0).checkpoint 0 = angle 4 := by
  rw [Trial.checkpoint_zero]
  norm_num [runs]

/-- The second trial applies its observed feedback twice and finishes at angle one. -/
private theorem second_trial_last_angle : ((runs 1).checkpoint ⟨2, by decide⟩) 0 = 1 := by
  unfold Trial.checkpoint
  simp only [Trial.state]
  unfold runs angle
  norm_num

example : objective (returnedAngles runs) ≤ 1 := by
  have h := returned_objective_le runs objective 0 (by
    intro c
    change |objective _ - objective _| ≤ 0
    simp) ⟨1, ⟨2, by decide⟩⟩
  change objective (returnedAngles runs) ≤ ((runs 1).checkpoint ⟨2, by decide⟩) 0 ^ 2 + 2 * 0 at h
  simpa [second_trial_last_angle] using h

example : trainingWork runs 11 2 (fun _ => 3) 2 4 5 = 62 := by
  decide

example : trainingWork runs 11 2 (fun _ => 3) 2 4 5 ≤ 73 := by
  exact training_work_le runs 11 2 (fun _ => 3) 2 4 5 2 1
    (fun i => Nat.succ_le_of_lt i.isLt) (fun _ => le_rfl)

example : assembleAngles (angle 7) (returnedAngles runs) (Sum.inl 0) = 7 :=
  assemble_angles_fixed _ _ _

example : dist (assembleAngles (angle 7) (angle 0)) (assembleAngles (angle 7) (angle 1)) =
    dist (angle 0) (angle 1) := assemble_angles_dist _ _ _

example : trainingAndReplayWork 62 (fun _ : Angles (Fin 1) => [true, false])
    List.length (returnedAngles runs) 3 - 62 = 6 :=
  training_and_replay_work_sub_training 62 (fun _ => [true, false]) List.length _ 3

private def swap : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

private def inputState : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

private noncomputable def circuit (a : Angles (Fin 1)) : Matrix (Fin 2) (Fin 2) ℂ :=
  if a 0 = 0 then 1 else swap

/-- The two replay endpoints select two-unitary branches of the circuit family. -/
private theorem circuit_unitary (a : Angles (Fin 1)) :
    circuit a ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  unfold circuit
  split
  · exact (Matrix.unitaryGroup (Fin 2) ℂ).one_mem
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [swap, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-- The two test angles have positive Euclidean separation exactly one. -/
private theorem angle_dist : dist (angle 0) (angle 1) = 1 := by
  rw [PiLp.dist_eq_of_L2, Fin.sum_univ_one]
  norm_num [angle, Real.dist_eq]

/-- On the two-point domain, unitary norm bounds give the uniform circuit constant two. -/
private theorem circuit_lipschitz : LipschitzOnWith 2 circuit {angle 0, angle 1} := by
  refine LipschitzOnWith.of_dist_le_mul ?_
  intro x hx y hy
  have hnorm (a : Angles (Fin 1)) : ‖circuit a‖ = 1 :=
    CStarRing.norm_of_mem_unitary (circuit_unitary a)
  have hd : ∀ a b : Angles (Fin 1), dist (circuit a) (circuit b) ≤ 2 := by
    intro a b
    rw [dist_eq_norm]
    simpa [hnorm, one_add_one_eq_two] using norm_sub_le (circuit a) (circuit b)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · simp
  · simpa [angle_dist] using hd (angle 0) (angle 1)
  · simpa [dist_comm (angle 1) (angle 0), angle_dist] using hd (angle 1) (angle 0)
  · simp

example : (replayState circuit (angle 0) inputState -
    replayState circuit (angle 1) inputState).traceNorm ≤ 4 * inputState.traceNorm := by
  have h := replay_trace_norm_sub_le {angle 0, angle 1} circuit 2
    (fun a _ => circuit_unitary a) circuit_lipschitz inputState
    (angle 0) (by simp) (angle 1) (by simp)
  norm_num [angle_dist] at h
  exact h

example : replayState circuit (angle 0) inputState ≠ replayState circuit (angle 1) inputState := by
  intro h
  have hentry := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) h
  norm_num [replayState, replay, circuit, angle, swap, inputState, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.one_apply] at hentry

#print axioms Qatlib.Concepts.VariationalOpt.OptimizerModel.returned_objective_le
#print axioms Qatlib.Concepts.VariationalOpt.OptimizerModel.training_work_le
#print axioms Qatlib.Concepts.VariationalOpt.OptimizerModel.replay_trace_norm_sub_le
