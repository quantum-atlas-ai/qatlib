/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.CircuitExport.Json
meta import Qatlib.Concepts.CircuitExport.Json
meta import Qatlib.Concepts.CircuitExport.Programs
meta import Qatlib.Concepts.CircuitExport.Syntax
meta import Qatlib.Concepts.CircuitExport.LchsGrid

/-! Exercise the executable source interface from an ordinary importing module. -/

open Qatlib.Concepts.CircuitExport

#guard (exportJson ["deutsch-jozsa", "1"]).isOk
#guard (exportJson ["deutsch-jozsa", "4"]).isOk
#guard (exportJson ["grover", "1", "0"]).isOk
#guard (exportJson ["grover", "5", "7"]).isOk
#guard (exportJson ["simon", "3", "4"]).isOk
#guard (exportJson ["lchs", "1", "7"]).isOk
#guard (exportJson ["lchs", "3", "0"]).isOk

#guard !(exportJson ["grover", "0", "1"]).isOk
#guard !(exportJson ["simon", "3", "0"]).isOk
#guard !(exportJson ["lchs", "1", "-1"]).isOk

#guard (lchsSelectorView 1 7).wires == [1, 2]
#guard (lchsBranchView 1 7).wires == [0, 3, 4, 5, 6, 7, 8, 9]

/-- A control wire cannot be changed by the controlled body. -/
private def overlappingControl : Circuit [] 1 :=
  .control (View.full 1) 1 (.x (View.full 1))

#guard !overlappingControl.wellFormed

#guard (exportJson ["compose", "2", "3", "75000"]).isOk
#guard (exportJson ["qpe", "1", "3"]).isOk
#guard (exportJson ["component", "clean-xor", "2", "forward"]).isOk
#guard !(exportJson ["component", "clean-xor", "1", "forward"]).isOk
#guard !(exportJson ["lchs-grid", "1", "0", "2", "16", "3", "4"]).isOk
#guard selectorWidth 16 (3/4) == 9
#guard gridBoundaries 2 16 9 ==
  [0, 11, 25, 43, 66, 95, 132, 178, 232, 290, 345, 391, 428, 457, 479, 497, 512]
