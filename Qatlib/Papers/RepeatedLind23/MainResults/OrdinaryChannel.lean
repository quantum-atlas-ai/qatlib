/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.RepeatedLind23.MainResults.OrdinaryPacking

@[expose] public section

/-!
# Equivalence of the ordinary and controlled collision channels

The temporary label stays clean on the full initialized subspace.
Discarding both labels after the ordinary instructions therefore leaves
the same system channel as discarding just the original one.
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

/-- The ordinary word acts as the original program on every clean input column. -/
theorem packed_columns (z : J) {V : Matrix (Space J I) (Space J I) ℂ}
    {U : Matrix (Host (J × I)) (Host (J × I)) ℂ}
    (hv : V * blank z (Host (J × I)) = blank z (Host (J × I)) * U) :
    packed V * initial (I := I) (z,z) = Matrix.reindex (group J I) (Equiv.refl I)
      (blank z (Host (J × I)) * (U * initial (I := I) z)) := by
  rw [← group_initial,packed,Matrix.reindex_apply,Matrix.reindex_apply,Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv,← Matrix.mul_assoc,hv,Matrix.mul_assoc]

omit [Fintype J] [DecidableEq J] [DecidableEq I] in
private theorem pack_sandwich (K : Matrix (Space J I) I ℂ) (X : Matrix I I ℂ) :
    let R := Matrix.reindex (group J I) (Equiv.refl I) K
    R * X * Rᴴ = packed (K * X * Kᴴ) := by
  intro R
  have hx : X = Matrix.reindex (Equiv.refl I) (Equiv.refl I) X := rfl
  nth_rw 1 [hx]
  unfold R
  rw [Matrix.conjTranspose_reindex]
  simp only [packed,Matrix.reindex_apply,Matrix.submatrix_mul_equiv]

private theorem discard_blank (z : J) (K : Matrix (Host (J × I)) I ℂ) (X : Matrix I I ℂ) :
    let E := blank z (Host (J × I))
    (E * K * X * (E * K)ᴴ).traceLeft = K * X * Kᴴ := by
  intro E
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc _ K X,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (K * X) Kᴴ]
  exact peel (Ket z) (by simp [Qatlib.Foundations.PureStateMath.Ket]) _

/-- Equality of the two actual channels, including all signal and bath traces,
for arbitrary system and bath matrices. -/
theorem same_channel {D : ℕ} (z : J) {V : Matrix (Space J (Fin D × Fin 2)) _ ℂ}
    {U : Pulse J D} (hv : V * blank z (Host (J × Fin D × Fin 2)) =
      blank z (Host (J × Fin D × Fin 2)) * U) (B : Operator 2) :
    channel (packed V * initial (I := Fin D × Fin 2) (z,z)) B =
      channel (U * initial (I := Fin D × Fin 2) z) B := by
  funext X
  rw [channel,packed_columns z hv,pack_sandwich,discard_group,discard_blank,channel]

end Qatlib.Papers.RepeatedLind23.MainResults.Ordinary
