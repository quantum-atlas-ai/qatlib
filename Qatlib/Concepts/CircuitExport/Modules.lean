/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.CircuitExport.Syntax

@[expose] public section

/-! Define acyclic, shared subprograms over ordered ports and private workspaces. -/

namespace Qatlib.Concepts.CircuitExport

/-- A named subprogram may use its ordered public ports, followed by zero-initialized locals.
Its body can call exactly the interfaces supplied by the enclosing library. -/
structure Definition (available : List Slot) where
  signature : Slot
  locals : List Port := []
  body : Circuit available (signature.width + (locals.map Port.width).sum)

/-- Definitions are added in dependency order. Later bodies can call earlier definitions and
external slots using the same typed wire-placement operation. -/
inductive Library (external : List Slot) : List Slot → Type where
  | empty : Library external external
  | define {available : List Slot} (prior : Library external available)
      (subprogram : Definition available) : Library external (subprogram.signature :: available)

/-- Number of definitions preceding a body. The remaining call indices are external slots. -/
def Library.size {external available : List Slot} : Library external available → Nat
  | .empty => 0
  | .define prior _ => prior.size + 1

/-- A static module graph with an ordered entry interface and an optional terminal readout. -/
structure ModuleProgram where
  external : List Slot
  available : List Slot
  library : Library external available
  entry : Definition available
  readout : Option String := none

end Qatlib.Concepts.CircuitExport
