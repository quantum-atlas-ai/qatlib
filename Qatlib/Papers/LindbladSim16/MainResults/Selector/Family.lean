/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Witness
public import Qatlib.Papers.LindbladSim16.MainResults.Decomposition.Branches

@[expose] public section

/-!
# A one-Pauli jump selector containing an arbitrary table

One system qubit, one term per jump and 2ⁿ jumps give a lookup indexed
by n address qubits. Every row being tested has positive coefficient.
The address encoding may be any fixed encoding independent of the table.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.Selector

open Matrix hiding gram
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Concepts.LindbladFlow.GkslSemigroup
open Qatlib.Concepts.LindbladFlow.GkslSemigroup.LindbladSemigroupCore
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Concepts.ReferenceError.RefTraceError

open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Papers.LindbladSim16.MainResults
open Qatlib.Papers.LindbladSim16.MainResults.Decomposition
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Foundations.OperatorErrors.OperatorError

variable {n m g : ℕ} {W : Type} [Fintype W] [DecidableEq W]

open Qatlib.Papers.LindbladSim16.MainResults.GateBound
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Papers.LindbladSim16.MainResults.Circuit

/-- The data qubit is acted on by I or Z according to the addressed bit. -/
def signs (f : Table n) (j : Fin (2^n)) : SignCube Unit :=
  fun _ => f ((numbering n).symm j)

/-- Code for the input address and the single target bit. -/
abbrev Code (n : ℕ) :=
  (Fin (2^n) × Fin (dim Unit)) ≃ Fin (dim (Sites n))

theorem code_exists (n : ℕ) : Nonempty (Code n) :=
  ⟨Fintype.equivOfCardEq (by simp [Sites,pow_succ])⟩

/-- The jump branch at the unique Pauli column. -/
def branch (n : ℕ) : Label (2^n) 1 := .inr (.inl 0)

theorem active (f : Table n) (j : Fin (2^n)) {t : ℝ} (ht : 0 < t) :
    ((input (signs f)).rows t).coeff (some j) (branch n) ≠ 0 := by
  change (Real.sqrt t:ℂ) * (factor (2^n):ℂ) ≠ 0
  rw [factor,Complex.ofReal_inv]
  exact mul_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr ht).ne')
    (inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr (by positivity :
      (0:ℝ) < ((2^n:ℕ):ℝ))).ne'))

/-- Restrict the multiplexed-U operation to the jump rows, with the
indicator at its unique active Pauli term. -/
def lookup (e : Code n) (f : Table n) : Operator (dim (Sites n)) :=
  Matrix.reindex e e (select (fun j => (input (signs f)).gate (some j) (branch n)))

theorem unitary (e : Code n) (f : Table n) :
    lookup e f ∈ Matrix.unitaryGroup _ ℂ :=
  unitaryGroup_reindex _ (select_unitary _ (fun j =>
    (input (signs f)).gate_unitary (some j) (branch n)))

theorem block (e : Code n) (f : Table n) (i j : Fin (2^n)) (x y : Fin (dim Unit)) :
    lookup e f (e (i,x)) (e (j,y)) =
      if i = j then string (signs f i) x y else 0 := by
  simp only [lookup,Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply,
    select,Matrix.of_apply]
  rfl

/-- Diagonal form in the chosen basis. -/
theorem diagonal (e : Code n) (f : Table n) :
    lookup e f = Matrix.diagonal (fun i =>
      (character ((basis Unit).symm (e.symm i).2) (signs f (e.symm i).1):ℂ)) := by
  ext a b
  obtain ⟨⟨i,x⟩,rfl⟩ := e.surjective a
  obtain ⟨⟨j,y⟩,rfl⟩ := e.surjective b
  rw [block]
  by_cases hi : i = j <;> by_cases hx : x = y <;>
    simp [string,hi,hx]

/-- The unitary selector with the address wires retained. -/
def action (e : Code n) (f : Table n) :=
  gain (fun _ : Fin 1 => lookup e f)

theorem action_apply (e : Code n) (f : Table n) (X : Operator (dim (Sites n))) :
    action e f X = lookup e f * X * (lookup e f)ᴴ := by
  rw [action,gain_apply,Fintype.sum_unique]

end Qatlib.Papers.LindbladSim16.MainResults.Selector
