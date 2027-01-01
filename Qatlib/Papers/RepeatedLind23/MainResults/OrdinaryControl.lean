/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.OrdinaryRouting

@[expose] public section

/-!
# Recovering controlled selection from one ordinary query

A known branch action is undone on the inactive subspace. Both routing
permutations and the correction are fixed gates.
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

omit [DecidableEq I] in
/-- Multiplication commutes with the addition of an idle register. -/
theorem idle_mul (U V : Matrix I I ℂ) :
    parallelOracle (J := J) U * parallelOracle V = parallelOracle (U * V) :=
  parallel_select_mul _ _

/-- Acting only on the data commutes with adding a clean label. -/
theorem idle_clean (z : J) (U : Matrix I I ℂ) :
    parallelOracle (J := J) U * blank z I = blank z I * U := by
  ext ⟨k,x⟩ y
  rw [take_column,put_column]
  rfl

omit [DecidableEq I] in
/-- Two multiplexors multiply independently on the two signal branches. -/
theorem either_mul (U V W Y : Matrix I I ℂ) :
    either U V * either W Y = either (U * W) (V * Y) := by
  rw [either,either,either,idle_mul,parallel_select_mul]
  congr 2
  funext b
  cases b <;> simp [idle_mul]

/-- Both branches of the multiplexor are unitary when their actions are. -/
theorem either_unitary {U V : Matrix I I ℂ} (hu : U ∈ Matrix.unitaryGroup _ ℂ)
    (hv : V ∈ Matrix.unitaryGroup _ ℂ) : either U V ∈ Matrix.unitaryGroup _ ℂ := by
  refine parallelOracle_unitary (select_unitary _ ?_)
  intro b
  apply parallelOracle_unitary
  cases b
  · exact hv
  · exact hu

omit [Fintype I] in
/-- Leaving the inactive branch alone gives the oracle of the direct word. -/
theorem either_identity (U : Matrix I I ℂ) : either U 1 = oracle U := by
  have he : oracle U = parallelOracle (controlOracle (parallelOracle (J := Bool) U)) := by
    rw [parallelOracle_eq_kronecker]
    rfl
  rw [he,either,controlOracle]
  congr 2
  funext b
  cases b
  · exact parallel_select_one
  · rfl

/-- Apply the inverse of the known branch on the inactive subspace only. -/
def undo (J : Type) [DecidableEq J] (K : Matrix I I ℂ) :=
  parallelOracle (J := J) (either 1 (parallelOracle (J := J) Kᴴ))

/-- The inactive correction is an ordinary fixed unitary. -/
theorem undo_unitary {K : Matrix I I ℂ} (hk : K ∈ Matrix.unitaryGroup _ ℂ) :
    undo J K ∈ Matrix.unitaryGroup _ ℂ :=
  parallelOracle_unitary (either_unitary (one_mem _) (parallelOracle_unitary (adjoint_unitary hk)))

/-- One ordinary query implements the controlled selection on the entire
logical register and restores the temporary label exactly. -/
theorem recover (U : J → Matrix I I ℂ) (z : J) {K : Matrix I I ℂ}
    (hk : K ∈ Matrix.unitaryGroup _ ℂ) (h : U z = K) :
    undo J K * (exchange J I * bare J (select U) * exchange J I) * blank z (Host (J × I)) =
      blank z (Host (J × I)) * oracle (select U) := by
  have hv : Kᴴ * K = 1 := by
    simpa only [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose] using hk
  rw [Matrix.mul_assoc,routed,undo,← Matrix.mul_assoc,idle_clean,Matrix.mul_assoc,
    either_mul,Matrix.one_mul,idle_mul,h,hv]
  rw [show parallelOracle (J := J) (1 : Matrix I I ℂ) = 1 from parallel_select_one,either_identity]

end Qatlib.Papers.RepeatedLind23.MainResults.Ordinary
