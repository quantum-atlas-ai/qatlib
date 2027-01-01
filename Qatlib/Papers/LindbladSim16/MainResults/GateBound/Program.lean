/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.GateBound.Wires

@[expose] public section

/-!
# Clean input, arbitrary circuit and unrestricted discard

The circuit is encoded in matrix multiplication order. The work
register may have any finite size. No property of a particular gate set
is used apart from the local unitary support.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.LindbladSim16.MainResults.GateBound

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

open Qatlib.Concepts.BlockEncoding.StateBlockEncoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Foundations.PureStateMath.BornBridge

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

open Qatlib.Papers.LindbladSim16.MainResults.Circuit

/-- A g-gate program with named wires. -/
abbrev Program (W A : Type) (g : ℕ) := Fin g → Step W A

/-- Exact placed unitary of the local gates in matrix multiplication order. -/
def matrix : {g : ℕ} → Program W A g → Matrix (Config W A) (Config W A) ℂ
  | 0, _ => 1
  | g+1, u => (u 0).place * matrix (fun i : Fin g => u i.succ)

theorem matrix_unitary (u : Program W A g) : matrix u ∈ Matrix.unitaryGroup _ ℂ := by
  induction g with
  | zero => exact one_mem _
  | succ g ih => exact mul_mem (u 0).place_unitary (ih (fun i => u i.succ))

/-- Clean starting work register. -/
def blank (A : Type) : A → Bool := fun _ => false

/-- The full output on the clean input subspace. -/
def clean (u : Program W A g) := matrix u * encodingFiber (I := Fin (dim W)) (blank A)

theorem clean_entry (u : Program W A g) (x : Config W A) (i : Fin (dim W)) :
    clean u x i = matrix u x (blank A,i) := fiber_action _ _ _ _

theorem clean_iso (u : Program W A g) : IsIsometry (clean u) :=
  fiber_iso (matrix_unitary u) _

/-- A conventional circuit channel with every work qubit traced out. -/
def realize (u : Program W A g) : QuantumChannel (dim W) (dim W) :=
  reduced (clean u) (clean_iso u)

theorem realize_entry (u : Program W A g) (X : Operator (dim W)) :
    (realize u).map X = (clean u * X * (clean u)ᴴ).traceLeft :=
  discard_apply _ _

/-- Every single-qubit matrix is available by tensoring with a spectator. -/
def padded (p q : W ⊕ A) (hpq : p ≠ q) (T : Matrix Bool Bool ℂ)
    (h : T ∈ Matrix.unitaryGroup _ ℂ) : Step W A :=
  ⟨p,q,hpq,T ⊗ₖ (1 : Matrix Bool Bool ℂ),Matrix.kronecker_mem_unitary h (one_mem _)⟩

end Qatlib.Papers.LindbladSim16.MainResults.GateBound
