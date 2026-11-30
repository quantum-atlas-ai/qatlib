/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.CircuitExport.Json

/-! Export a registered Qatlib open source circuit as JSON on standard output. -/

/-- Run the source generator and report parameter errors on standard error. -/
public def main (args : List String) : IO UInt32 := do
  match Qatlib.Concepts.CircuitExport.exportJson args with
  | .ok json =>
    IO.println json.compress
    return 0
  | .error reason =>
    IO.eprintln reason
    return 1
