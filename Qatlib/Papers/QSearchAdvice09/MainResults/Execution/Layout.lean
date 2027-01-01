/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QSearchAdvice09.MainResults.Execution.Attach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Using one response wire for active and inactive addresses

The reference is [Montanaro2011], [arXiv:0908.3066v1](https://arxiv.org/abs/0908.3066v1).
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.QSearchAdvice09.MainResults.Execution

open Matrix Finset
open Qatlib
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.Execution.CircuitCompile
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.LchsSimulation.StaticLchs

namespace Strategy
open Progress
variable {n d : ℕ}

/-- Use one response wire and no extra quantum workspace. -/
abbrev Layout (n d : ℕ) := Fin d ≃ (Fin n × Fin 2) × Unit

/-- Computational position with active Fourier response. -/
def slot (e : Layout n d) (x : Fin n) : Fin d := e.symm ((x,1),())

/-- The inactive wire is available for diluting a fixed success amplitude. -/
def dark (e : Layout n d) (x : Fin n) : Fin d := e.symm ((x,0),())


variable (e : Layout n d)

/-- The active coordinates name distinct labels. -/
theorem slot_injective : Function.Injective (slot e) := by
  intro x y h
  exact (Prod.mk.inj (Prod.mk.inj (e.symm.injective h)).1).1

/-- An inactive address cannot be reported as an active mark. -/
theorem dark_ne (x y : Fin n) : dark e x ≠ slot e y := by
  simp [dark,slot]

/-- A register coordinate is active at x exactly in this case. -/
theorem slot_eq (i : Fin d) (x : Fin n) :
    i=slot e x ↔ x=(e i).1.1 ∧ (e i).1.2=1 := by
  rw [← e.apply_eq_iff_eq,slot,e.apply_symm_apply]
  simp [Prod.ext_iff,eq_comm]

/-- The physical phase action is precisely the marking operator
appearing in the library's counted amplification word. -/
theorem marked (x : Fin n) : query e x = preparedMark {slot e x} := by
  rw [query_eq,preparedMark]
  ext i j
  by_cases h : i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq,Matrix.sub_apply,Matrix.one_apply_eq,Matrix.smul_apply,
      Projector,Finset.mem_singleton,smul_eq_mul,← slot_eq]
    split <;> norm_num
  · simp [Projector,h]

/-- The basis changes around a paid phase query expose the response bit. -/
def check : Circuit (Fin d) := [.gate (turn e),.query,.gate (turn e)]

/-- Exactly one query and two ordinary gates. -/
theorem check_legal : IsUnitaryCircuit (check e) ∧ QueryCount (check e) = 1 ∧
    GateCount (check e) = 2 := by
  simp [check,turn_unitary,QueryCount,GateCount]

/-- The checked value of the contact label is the bit-oracle reply. -/
theorem checked (x : Fin n) (j : Fin d) :
    Run (query e x) (check e) (Ket j) = Ket (toggle e x j) := by
  change turn e *ᵥ (query e x *ᵥ (turn e *ᵥ Ket j)) = _
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,change_basis,bit_ket]

end Strategy

end Qatlib.Papers.QSearchAdvice09.MainResults.Execution
