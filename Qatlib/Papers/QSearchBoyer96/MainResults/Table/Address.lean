/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchBoyer96.MainResults.Table.Compiler

@[expose] public section

/-!
# Reversible address routing for an enlarged or padded search space
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QSearchBoyer96.MainResults.Table

open scoped Classical
open Real (sqrt pi)

variable {N P Q k t : ℕ}

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Qatlib.Concepts.SparseEvo.RowOracle

variable {I : Type} [Fintype I] [DecidableEq I] {b : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J]


/-- One actual data-lookup permutation. The old address x in I is a
spectator. Only j in J is presented to the original table T. -/
def valueStep (I : Type) (T : J → BitVec b) (p : (I × BitVec b) × J) :=
  ((p.1.1,p.1.2 ^^^ T p.2),p.2)

omit [Fintype J] [DecidableEq J] in
theorem value_involution (I : Type) (T : J → BitVec b) :
    Function.Involutive (valueStep I T) := by
  rintro ⟨⟨x,w⟩,j⟩
  simp [valueStep,BitVec.xor_assoc]

/-- Reversibly exchange a clean address j₀ with the address computed by a.
This gate is independent of the table and unchanged by a data lookup. -/
def route (b : ℕ) (a : I → J) (j₀ : J) (p : (I × BitVec b) × J) :=
  (p.1,Equiv.swap j₀ (a p.1.1) p.2)

omit [Fintype I] [DecidableEq I] [Fintype J] in
theorem route_involution (b : ℕ) (a : I → J) (j₀ : J) :
    Function.Involutive (route b a j₀) := by
  rintro ⟨⟨x,w⟩,j⟩
  simp [route]

/-- The only table-dependent matrix in the routed circuit. -/
def lookup (I : Type) [DecidableEq I] (T : J → BitVec b) :=
  permMatrix (valueStep I T)

theorem lookup_unitary (T : J → BitVec b) :
    lookup I T ∈ Matrix.unitaryGroup _ ℂ :=
  permMatrix_unitary (value_involution I T)

/-- Gate for preparing and reversing the query address. -/
def routing (b : ℕ) (a : I → J) (j₀ : J) :=
  permMatrix (route b a j₀)

theorem routing_unitary (b : ℕ) (a : I → J) (j₀ : J) :
    routing b a j₀ ∈ Matrix.unitaryGroup _ ℂ :=
  permMatrix_unitary (route_involution b a j₀)

/-- An apparent query to T ∘ a is one query to the original table with a
clean address. No extension of the oracle specification is needed. -/
theorem redirected (T : J → BitVec b) (a : I → J) (j₀ : J)
    (ψ : QState (I × BitVec b)) :
    ApplyGate (routing b a j₀) (ApplyGate (lookup I T)
      (ApplyGate (routing b a j₀) (TensorState ψ (Ket j₀)))) =
      TensorState (ApplyGate (fetch (T ∘ a)) ψ) (Ket j₀) := by
  funext ⟨⟨i,w⟩,j⟩
  rw [routing,applyGate_permMatrix (route_involution b a j₀),lookup,
    applyGate_permMatrix (value_involution I T),applyGate_permMatrix (route_involution b a j₀)]
  change _ = ApplyGate (fetch (T ∘ a)) ψ (i,w) * Ket j₀ j
  rw [fetched]
  by_cases h : j = j₀
  · subst j
    simp [route,valueStep,TensorState,Ket]
  · simp [route,valueStep,TensorState,Ket,h]

end Qatlib.Papers.QSearchBoyer96.MainResults.Table
