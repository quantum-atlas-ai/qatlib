/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache License, Version 2.0 as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Words.QueryWordCore.QueryMachinery.Oracle

@[expose] public section

/-!
# Known masks and spectator registers for bit queries

A fixed Boolean mask can be applied as a matrix gate immediately after each
unknown bit query. The transformed word uses the same number of queries and
executes coherently for the XOR of the unknown function and the mask. An address
factor ignored by a Boolean function is an identity factor of its bit oracle.
-/

set_option autoImplicit false

open Matrix
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

namespace Qatlib.Concepts.QueryModelSpace.SpaceTransport

variable {I : Type*} [DecidableEq I]

/-- Insert the fixed mask gate after each oracle query, keeping the original execution order. -/
noncomputable def maskBitQueries (mask : I → Bool) : Circuit (I × Bool) → Circuit (I × Bool)
  | [] => []
  | Step.gate U :: C => Step.gate U :: maskBitQueries mask C
  | Step.query :: C => Step.query :: Step.gate (BitOracleOn mask) :: maskBitQueries mask C

/-- A fixed mask gate uses no oracle query, so the transformation preserves the query count. -/
@[simp] theorem queryCount_maskBitQueries (mask : I → Bool) (C : Circuit (I × Bool)) :
    QueryCount (maskBitQueries mask C) = QueryCount C := by
  induction C with
  | nil => rfl
  | cons s C ih => cases s <;> simp [maskBitQueries, ih]

/-- The explicit gate count increases by one matrix instruction per original query. -/
theorem gateCount_maskBitQueries (mask : I → Bool) (C : Circuit (I × Bool)) :
    GateCount (maskBitQueries mask C) = GateCount C + QueryCount C := by
  induction C with
  | nil => rfl
  | cons s C ih =>
    cases s <;>
      simp only [maskBitQueries, gateCount_gate, gateCount_query, queryCount_gate, queryCount_query,
        ih] <;> omega

variable [Fintype I]

/-- The inserted mask gates are unitary, and the transformation retains all original gates. -/
@[simp] theorem isUnitaryCircuit_maskBitQueries (mask : I → Bool) (C : Circuit (I × Bool)) :
    IsUnitaryCircuit (maskBitQueries mask C) ↔ IsUnitaryCircuit C := by
  induction C with
  | nil => rfl
  | cons s C ih => cases s <;> simp [maskBitQueries, ih, bitOracleOn_unitary]

/-- On arbitrary states, an unknown bit query followed by a mask gate acts as the XOR oracle. -/
theorem applyGate_bitOracleOn_xor (f mask : I → Bool) (ψ : QState (I × Bool)) :
    ApplyGate (BitOracleOn mask) (ApplyGate (BitOracleOn f) ψ) =
      ApplyGate (BitOracleOn (fun i => f i ^^ mask i)) ψ := by
  funext p
  rcases p with ⟨i, b⟩
  simp only [applyGate_bitOracleOn, BitFlip, Bool.xor_assoc]
  rw [Bool.xor_comm (mask i) (f i)]

/-- Running the transformed word with the original oracle reproduces the entire masked run. -/
theorem run_maskBitQueries (f mask : I → Bool) (C : Circuit (I × Bool)) (ψ : QState (I × Bool)) :
    Run (BitOracleOn f) (maskBitQueries mask C) ψ =
      Run (BitOracleOn (fun i => f i ^^ mask i)) C ψ := by
  induction C generalizing ψ with
  | nil => rfl
  | cons s C ih =>
    cases s with
    | gate U => simpa only [maskBitQueries, run_gate] using ih (ApplyGate U ψ)
    | query => simp only [maskBitQueries, run_query, run_gate, applyGate_bitOracleOn_xor, ih]

/-- Any event on the output basis retains its probability under the masked execution. -/
theorem measureProb_run_maskBitQueries (f mask : I → Bool) (C : Circuit (I × Bool))
    (ψ : QState (I × Bool)) (S : Finset (I × Bool)) :
    MeasureProb (Run (BitOracleOn f) (maskBitQueries mask C) ψ) S =
      MeasureProb (Run (BitOracleOn (fun i => f i ^^ mask i)) C ψ) S := by
  rw [run_maskBitQueries]

/-- Move the ignored address coordinate after the answer bit without changing any labels. -/
def bitOracleWorkspaceEquiv (I W : Type*) : ((I × W) × Bool) ≃ ((I × Bool) × W) :=
  (Equiv.prodAssoc I W Bool).trans
    (((Equiv.refl I).prodCongr (Equiv.prodComm W Bool)).trans (Equiv.prodAssoc I Bool W).symm)

section Spectator

omit [Fintype I]

variable {W : Type*} [DecidableEq W]

/-- Reindexing the bit oracle for a function that ignores the workspace yields the tensor
product of the bare oracle with the workspace identity. -/
theorem bitOracleOn_fst_reindex (f : I → Bool) :
    Matrix.reindex (bitOracleWorkspaceEquiv I W) (bitOracleWorkspaceEquiv I W)
        (BitOracleOn (fun p : I × W => f p.1)) =
      TensorGate (BitOracleOn f) (1 : Matrix W W ℂ) := by
  ext x y
  rcases x with ⟨⟨i, b⟩, w⟩
  rcases y with ⟨⟨j, c⟩, v⟩
  change BitOracleOn (fun p : I × W => f p.1) ((i, w), b) ((j, v), c) =
    TensorGate (BitOracleOn f) (1 : Matrix W W ℂ) ((i, b), w) ((j, c), v)
  simp only [tensorGate_apply, BitOracleOn, permMatrix, Matrix.of_apply, BitFlip,
    Matrix.one_apply, Prod.mk.injEq]
  by_cases h : w = v <;> simp [h]

end Spectator

end Qatlib.Concepts.QueryModelSpace.SpaceTransport
