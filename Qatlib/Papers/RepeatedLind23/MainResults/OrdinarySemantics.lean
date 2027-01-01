/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.OrdinaryLetters

@[expose] public section

/-!
# Full semantics of the two-oracle implementation

Logical matrix gates lift through the clean embedding. Both directions of
a query preserve the initialized subspace, so a single scratch label
suffices for a whole word.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.RepeatedLind23.MainResults.Ordinary

open Matrix
open scoped Kronecker ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Papers.RepeatedLind23.MainResults.Signal

variable {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
open Qatlib.Concepts.BlockEncoding.EncodingCore

/-- Well-formedness checks each gate independently of the supplied oracles. -/
def Legal : List (Letter J I) → Prop
  | [] => True
  | .prep _ :: w => Legal w
  | .pick _ :: w => Legal w
  | .gate V :: w => V ∈ Matrix.unitaryGroup _ ℂ ∧ Legal w

/-- Every fixed gate emitted for a valid word and a unitary reference action is unitary. -/
theorem emit_legal {K : Matrix I I ℂ} (hk : K ∈ Matrix.unitaryGroup _ ℂ)
    {w : List (AdjointStep (Host (J × I)))} (hw : WellFormedAdjointCircuit w) :
    Legal (emit K w) := by
  induction w with
  | nil => trivial
  | cons l w ih =>
    cases l with
    | gate V =>
      rw [WellFormedAdjointCircuit.gate_cons_iff] at hw
      obtain ⟨hv,hw⟩ := hw
      exact ⟨parallelOracle_unitary hv,ih hw⟩
    | forward =>
      rw [WellFormedAdjointCircuit.forward_cons_iff] at hw
      exact ⟨undo_unitary hk,exchange_unitary,exchange_unitary,
        ih hw⟩
    | backward =>
      rw [WellFormedAdjointCircuit.backward_cons_iff] at hw
      exact ⟨undo_unitary (adjoint_unitary hk),exchange_unitary,exchange_unitary,
        ih hw⟩

/-- The complete register evolves unitarily for any two unitary oracle inputs. -/
theorem execute_unitary {P S : Matrix (J × I) (J × I) ℂ}
    (hp : P ∈ Matrix.unitaryGroup _ ℂ) (hs : S ∈ Matrix.unitaryGroup _ ℂ)
    {w : List (Letter J I)} (hw : Legal w) : execute P S w ∈ Matrix.unitaryGroup _ ℂ := by
  induction w with
  | nil => exact one_mem _
  | cons l w ih =>
    cases l with
    | gate V => exact mul_mem hw.1 (ih hw.2)
    | prep b =>
      cases b
      · exact mul_mem (bare_unitary hp) (ih hw)
      · exact mul_mem (bare_unitary (adjoint_unitary hp)) (ih hw)
    | pick b =>
      cases b
      · exact mul_mem (bare_unitary hs) (ih hw)
      · exact mul_mem (bare_unitary (adjoint_unitary hs)) (ih hw)

/-- The adjoint logical call uses one ordinary adjoint SELECT, with the
same preparation directions as the forward block. -/
theorem inverse_action {P : Matrix (J × I) (J × I) ℂ} (hp : P ∈ Matrix.unitaryGroup _ ℂ)
    (U : J → Matrix I I ℂ) (z : J) {K : Matrix I I ℂ}
    (hk : K ∈ Matrix.unitaryGroup _ ℂ) (h : U z = K) :
    block P (select U)ᴴ Kᴴ * blank z (Host (J × I)) =
      blank z (Host (J × I)) * (oracle (Pᴴ * select U * P))ᴴ := by
  rw [← oracle_adjoint,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,← Matrix.mul_assoc,parallel_select_adjoint]
  exact block_action hp _ z (adjoint_unitary hk) (by rw [h])

/-- The emitted sequence implements the original word on every logical
input and restores the clean reference label. -/
theorem emit_action {P : Matrix (J × I) (J × I) ℂ} (hp : P ∈ Matrix.unitaryGroup _ ℂ)
    (U : J → Matrix I I ℂ) (z : J) {K : Matrix I I ℂ}
    (hk : K ∈ Matrix.unitaryGroup _ ℂ) (h : U z = K) (w : List (AdjointStep (Host (J × I)))) :
    execute P (select U) (emit K w) * blank z (Host (J × I)) =
      blank z (Host (J × I)) * evaluate (oracle (Pᴴ * select U * P)) w := by
  induction w with
  | nil => simp [emit,evaluate,execute]
  | cons l w ih =>
    cases l with
    | gate V =>
      rw [emit,execute,value,Matrix.mul_assoc,ih,← Matrix.mul_assoc,idle_clean,
        Matrix.mul_assoc,evaluate,instructionMatrix]
    | forward =>
      rw [emit,execute_segment,Matrix.mul_assoc,ih,← Matrix.mul_assoc,
        ite_eq_right (by decide : false ≠ true),ite_eq_right (by decide : false ≠ true),
        block_action hp U z hk h,Matrix.mul_assoc,evaluate,instructionMatrix]
    | backward =>
      rw [emit,execute_segment,Matrix.mul_assoc,ih,← Matrix.mul_assoc,ite_eq_left rfl,ite_eq_left rfl,
        inverse_action hp U z hk h,Matrix.mul_assoc,evaluate,instructionMatrix]

end Qatlib.Papers.RepeatedLind23.MainResults.Ordinary
