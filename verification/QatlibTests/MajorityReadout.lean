/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QAssistedPGM16.MainResults.MajorityReadout

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.MajorityReadout

open Qatlib.Papers.QAssistedPGM16.MainResults.MajorityReadout

def size (i : Fin 2) : ℕ := if i = 0 then 2 else 3

def readout (j : PhysicalSite size) : Bool := decide (j.2.val ≠ 0)

example : decode readout 0 = none := by decide

example : decode readout 1 = some true := by decide

end QatlibTests.MajorityReadout
