/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.LocalReflectionGates

@[expose] public section

/-!
# Wire commutation rules for controlled gates

A gate can move past another single-wire gate on a disjoint wire.
A CNOT also commutes with a diagonal matrix on the control. The
identities apply to arbitrary intermediate states [BarencoEtAl1995].

## References

* [Barenco et al., 1995][BarencoEtAl1995]
-/

set_option autoImplicit false
noncomputable section

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

namespace Qatlib.Concepts.CircuitImpl.MultiControl

open Matrix

/-- Two finite complex matrices are equal if their actions agree on every computational basis
vector. -/
private theorem matrix_eq_of_ket_action {I : Type} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℂ} (h : ∀ x, ApplyGate A (Qatlib.Foundations.PureStateMath.Ket x) = ApplyGate B (Qatlib.Foundations.PureStateMath.Ket x)) : A=B := by
  ext y x
  have hh := congrFun (h x) y
  simpa [ApplyGate, Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket] using! hh

/-- Single-wire matrices on distinct register wires commute. -/
theorem source_wireGate_commute {N : ℕ} (a b : Fin N) (hab : a ≠ b)
    (U V : Matrix Bool Bool ℂ) :
    wireGate N a U * wireGate N b V = wireGate N b V * wireGate N a U := by
  apply matrix_eq_of_ket_action
  intro x
  simp only [applyGate_mul, applyGate_wireGate_ket, reflectionApplyGate_add,
    reflectionApplyGate_smul, Function.update_of_ne hab,
    Function.update_of_ne hab.symm, smul_add, smul_smul]
  rw [Function.update_comm hab, Function.update_comm hab,
    Function.update_comm hab, Function.update_comm hab]
  module

/-- A CNOT commutes with a single-wire matrix on a wire distinct from its control and target. -/
theorem source_cnot_wireGate_commute {N : ℕ} (a b w : Fin N)
    (hab : a ≠ b) (hwa : w ≠ a) (hwb : w ≠ b) (U : Matrix Bool Bool ℂ) :
    cnotGate N a b * wireGate N w U = wireGate N w U * cnotGate N a b := by
  apply matrix_eq_of_ket_action
  intro x
  simp only [applyGate_mul, applyGate_wireGate_ket, reflectionApplyGate_add,
    reflectionApplyGate_smul, applyGate_cnotGate_ket N a b hab,
    Function.update_of_ne hwa.symm, Function.update_of_ne hwb.symm,
    Function.update_of_ne hwb]
  rw [Function.update_comm hwb, Function.update_comm hwb]

/-- A CNOT commutes with a diagonal gate on its control wire. -/
theorem source_cnot_control_phase_commute {N : ℕ} (a b : Fin N)
    (hab : a ≠ b) (d : Bool → ℂ) :
    cnotGate N a b * wireGate N a (diagonal d) =
      wireGate N a (diagonal d) * cnotGate N a b := by
  apply matrix_eq_of_ket_action
  intro x
  have hd (y : Reg N) : ApplyGate (wireGate N a (diagonal d)) (Qatlib.Foundations.PureStateMath.Ket y) = d (y a) • Qatlib.Foundations.PureStateMath.Ket y := by
    rw [applyGate_wireGate_ket]
    have hup : Function.update y a (y a) = y := Function.update_eq_self a y
    cases hy : y a <;> simp only [Matrix.diagonal_apply,  ite_true, ite_false,
      Bool.false_eq_true, Bool.true_eq_false, zero_smul, add_zero, zero_add]
    all_goals rw [hy] at hup; rw [hup]
  simp only [applyGate_mul, hd, reflectionApplyGate_smul,
    applyGate_cnotGate_ket N a b hab, Function.update_of_ne hab]

end Qatlib.Concepts.CircuitImpl.MultiControl
