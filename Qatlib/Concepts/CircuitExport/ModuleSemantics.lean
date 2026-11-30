/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.CircuitExport.Modules
public import Qatlib.Concepts.CircuitExport.Semantics

@[expose] public section

/-! Matrix interpretation and zero-workspace obligations for shared subprograms. -/

namespace Qatlib.Concepts.CircuitExport

open Qatlib.Foundations.PureStateMath

/-- Extend a public basis vector with freshly allocated zero bits. -/
def zeroLocals {publicWidth : Nat} (privateWidth : Nat) (input : Reg publicWidth) :
    Reg (publicWidth + privateWidth) :=
  Fin.addCases input (fun _ => false)

/-- The public operator at a clean scope boundary is the zero-to-zero block. -/
noncomputable def Definition.matrix {available : List Slot} (subprogram : Definition available)
    (bindings : Bindings available) : Operator subprogram.signature.width :=
  fun row col => subprogram.body.matrix bindings (zeroLocals _ row) (zeroLocals _ col)

/-- A module called with clean ancillary wires returns all of them to zero on every input. -/
def Definition.Cleans {available : List Slot} (subprogram : Definition available)
    (bindings : Bindings available) : Prop :=
  ∀ row col, (∃ i, row (Fin.natAdd subprogram.signature.width i) = true) →
    subprogram.body.matrix bindings row (zeroLocals _ col) = 0

/-- Interpret each definition in its preceding environment, retaining module sharing. -/
noncomputable def Library.bindings {external available : List Slot}
    (library : Library external available) (inputs : Bindings external) : Bindings available :=
  match library with
  | .empty => inputs
  | .define prior subprogram => Fin.cases (subprogram.matrix (prior.bindings inputs))
      (fun i => prior.bindings inputs i)

/-- Cleanliness obligations for all the local registers introduced in the graph. -/
def Library.Cleans {external available : List Slot}
    (library : Library external available) (inputs : Bindings external) : Prop :=
  match library with
  | .empty => True
  | .define prior subprogram => prior.Cleans inputs ∧ subprogram.Cleans (prior.bindings inputs)

/-- The complete public action of the entry with the supplied late-bound input operators. -/
noncomputable def ModuleProgram.matrix (program : ModuleProgram) (inputs : Bindings program.external) :
    Operator program.entry.signature.width :=
  program.entry.matrix (program.library.bindings inputs)

/-- Every definition without private wires satisfies the cleanup obligation. -/
theorem Definition.cleans_of_empty {available : List Slot} (subprogram : Definition available)
    (bindings : Bindings available) (empty : subprogram.locals = []) : subprogram.Cleans bindings := by
  rintro _ _ ⟨i, _⟩
  have := i.isLt
  simp [empty] at this

end Qatlib.Concepts.CircuitExport
