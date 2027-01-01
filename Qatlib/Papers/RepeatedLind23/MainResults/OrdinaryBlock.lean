/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.OrdinaryControl

@[expose] public section

/-!
# Ordinary PREPARE and SELECT implement one controlled block call

Both preparation directions are unconditional. In the inactive branch
they cancel after the known action is undone.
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

omit [Fintype J] [Fintype I] [DecidableEq I] in
/-- The same action on both signal branches is one unconditional query. -/
theorem bare_both (P : Matrix I I ℂ) : bare J P = parallelOracle (J := J) (either P P) := by
  simp only [bare,either,ite_self,parallelOracle]

/-- One ordinary use is unitary when the supplied matrix is. -/
theorem bare_unitary {P : Matrix I I ℂ} (hp : P ∈ Matrix.unitaryGroup _ ℂ) :
    bare J P ∈ Matrix.unitaryGroup _ ℂ :=
  parallelOracle_unitary (parallelOracle_unitary (parallelOracle_unitary
    (parallelOracle_unitary hp)))

omit [Fintype J] [Fintype I] [DecidableEq I] in
/-- An inverse call also leaves the idle registers untouched. -/
theorem bare_adjoint (P : Matrix I I ℂ) : (bare J P)ᴴ = bare J Pᴴ := by
  simp only [bare,parallelOracle_adjoint]

/-- Conjugating a controlled selection by unconditional preparations gives
the desired controlled conjugate. -/
theorem conjugate {P : Matrix I I ℂ} (hp : P ∈ Matrix.unitaryGroup _ ℂ)
    (S : Matrix I I ℂ) : either Pᴴ Pᴴ * oracle S * either P P = oracle (Pᴴ * S * P) := by
  have h : Pᴴ * P = 1 := by
    simpa only [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose] using hp
  rw [← either_identity S,either_mul,either_mul,Matrix.mul_one,h,either_identity]

/-- One ordinary forward block call. The middle operation is just SELECT
with all the signal and reference registers idle. -/
def block (P S : Matrix (J × I) (J × I) ℂ) (K : Matrix I I ℂ) :=
  bare J Pᴴ * (undo J K * (exchange J I * bare J S * exchange J I)) * bare J P

/-- Exact action on the initialized subspace, using one SELECT, one PREPARE,
one inverse PREPARE and three known matrix gates. -/
theorem block_action {P : Matrix (J × I) (J × I) ℂ} (hp : P ∈ Matrix.unitaryGroup _ ℂ)
    (U : J → Matrix I I ℂ) (z : J) {K : Matrix I I ℂ}
    (hk : K ∈ Matrix.unitaryGroup _ ℂ) (h : U z = K) :
    block P (select U) K * blank z (Host (J × I)) =
      blank z (Host (J × I)) * oracle (Pᴴ * select U * P) := by
  let Q := undo J K * (exchange J I * bare J (select U) * exchange J I)
  let E := blank z (Host (J × I))
  have hq : Q * E = E * oracle (select U) := recover U z hk h
  change bare J Pᴴ * Q * bare J P * E = E * _
  have he (T : Matrix (J × I) (J × I) ℂ) :
      bare J T * E = E * either T T := by rw [bare_both]; exact idle_clean _ _
  rw [Matrix.mul_assoc,he,← Matrix.mul_assoc,Matrix.mul_assoc _ Q,hq,
    ← Matrix.mul_assoc,he,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc
      (either Pᴴ Pᴴ),conjugate hp]

end Qatlib.Papers.RepeatedLind23.MainResults.Ordinary
