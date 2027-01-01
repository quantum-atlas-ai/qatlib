/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.LindbladSim16.MainResults.SparseLists.Common
public import Qatlib.Concepts.Linear.Access.BlockEncoding.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two orthogonal flag sectors for the normalization in Section 5

Cleve and Wang, Efficient Quantum Algorithms for Simulating Lindblad Evolution,
arXiv:1612.09512v1.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.LindbladSim16.MainResults.Implementation

open Qatlib.Papers.LindbladSim16.MainResults
open Matrix
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
open Qatlib.Papers.LindbladSim16.MainResults.Euler
open Qatlib.Papers.LindbladSim16.MainResults.SparseLists
variable {D d m q : ℕ} {A B : Operator D} {u t ε : ℝ}
open Qatlib.Concepts.Execution.WorkspaceCP

namespace Padding

/-- Address obtained by adjoining one leading bit. -/
def address (b : Fin 2) (x : Fin D) : Fin (2*D) := finProdFinEquiv (b,x)

/-- Ancilla initialization on an arbitrary input vector. -/
def leg (D : ℕ) (b : Fin 2) : Matrix (Fin (2*D)) (Fin D) ℂ :=
  Matrix.of fun i j => if i = address b j then 1 else 0

/-- The two addresses have disjoint support, with no unused physical labels. -/
theorem address_eq (b c : Fin 2) (i j : Fin D) :
    address b i = address c j ↔ b = c ∧ i = j := by
  simp only [address,Equiv.apply_eq_iff_eq,Prod.mk.injEq]

/-- A flag and a data label can be read from every extended address. -/
theorem address_surjective (i : Fin (2*D)) : ∃ b x, address b x = i := by
  obtain ⟨⟨b,x⟩,h⟩ := finProdFinEquiv.surjective i
  exact ⟨b,x,h⟩

/-- Compression to a given input flag gives an identity or zero. -/
theorem read_leg (D : ℕ) (b c : Fin 2) :
    (leg D b)ᴴ * leg D c = if b = c then 1 else 0 := by
  ext i j
  by_cases h : b = c
  · subst c
    simp [leg,Matrix.mul_apply,Matrix.one_apply,address_eq,eq_comm]
  · simp [leg,Matrix.mul_apply,address_eq,h,Ne.symm h]

/-- The initialized flag preserves inner products. -/
theorem isometry (D : ℕ) (b : Fin 2) : IsIsometry (leg D b) := by
  change (leg D b)ᴴ * leg D b = 1
  rw [read_leg,ite_eq_left rfl]

/-- The two sectors resolve the entire extended space. -/
theorem complete (D : ℕ) :
    leg D 0 * (leg D 0)ᴴ + leg D 1 * (leg D 1)ᴴ = 1 := by
  ext i j
  obtain ⟨a,x,rfl⟩ := address_surjective i
  obtain ⟨b,y,rfl⟩ := address_surjective j
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply,leg,address_eq,Matrix.one_apply,eq_comm]

end Padding

end Qatlib.Papers.LindbladSim16.MainResults.Implementation
