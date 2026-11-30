/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.CircuitExport.GridSemantics
meta import Qatlib.Concepts.CircuitExport.GridSemantics

/-! Check the dispatch premise of the sixteen-node continuum certificate on the generated controls. -/

open Qatlib.Concepts.CircuitExport

private def counts : Fin 16 → Nat := fun j =>
  (#v[11,14,18,23,29,37,46,54,58,55,46,37,29,22,18,15] : Vector Nat 16).get j

#guard (checkGridDispatch 2 16 (3/4) counts).isSome
