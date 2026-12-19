/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Words.CircuitLang.CtrlGates
public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.LocalReflectionGates

@[expose] public section

/-!
# Controlled-X as an addressed CNOT

The control specification already proves disjointness and covers all spectator wires.
Column equality gives strict matrix equality, without a phase quotient.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CircuitLang.CtrlGates
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates

namespace Qatlib.Concepts.CircuitLang.Gates.Cnot

/-- Read disjointness from the wire enumeration supplied by the control specification. -/
theorem distinct {m : ℕ} (s : CtrlSpec m 1) : s.ctrl ≠ s.targ 0 := by
  intro h
  have e := congrArg (ctrlWireE s) h
  rw [ctrlE_ctrl, ctrlE_targ] at e
  contradiction

/-- The two presentations agree on all columns, including spectators in arbitrary states. -/
theorem control_eq {m : ℕ} (s : CtrlSpec m 1) :
    cnot s = cnotGate (m + 1 + 1) s.ctrl (s.targ 0) := by
  have col (x : Reg (m + 1 + 1)) :
      ApplyGate (cnot s) (Ket x) = ApplyGate (cnotGate _ s.ctrl (s.targ 0)) (Ket x) := by
    rw [applyGate_cnotGate_ket _ _ _ (distinct s), ApplyGate, cnot_ket]
    cases h : x s.ctrl with
    | false => simp
    | true =>
      simp only [ite_true, Bool.xor_true]
      apply congrArg Ket
      apply (ctrlReg_ext s _ _).mpr
      refine ⟨?_, ?_, ?_⟩
      · rw [ctrlUpd_ctrl, Function.update_of_ne (distinct s)]
      · intro i
        have hi : s.rest i ≠ s.targ 0 := by
          intro hi
          have e := congrArg (ctrlWireE s) hi
          rw [ctrlE_rest, ctrlE_targ] at e
          simp at e
        rw [ctrlUpd_rest, Function.update_of_ne hi]
      · intro j
        rw [Subsingleton.elim j 0, ctrlUpd_targ, Function.update_self]
        rfl
  ext i j
  rw [← applyGate_eq_mulVec_ket (cnot s) j i, col, applyGate_eq_mulVec_ket]

end Qatlib.Concepts.CircuitLang.Gates.Cnot
