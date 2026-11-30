/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.HomotopyLift.SeriesLinear.DeformationPropagator

open Qatlib.Concepts.HomotopyLift.SeriesLinear

-- Using three retained orders terminates the predecessor coupling at the third power.
example :
    predecessorShift (fun _ : Fin 3 => (LinearMap.id : Module.End ℤ ℤ)) ^ 3 = 0 :=
  predecessor_shift_nilpotent _
