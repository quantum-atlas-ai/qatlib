/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ConfFieldSim21.CARMaps.StaggeredJordanWigner

set_option warningAsError true

open scoped Matrix
open Qatlib.Papers.ConfFieldSim21

example : (staggeredMode (1 : Fin 2) true).val = 3 := rfl

example :
    staggeredField ((0 : Fin 2), false) * (staggeredField ((0 : Fin 2), true))ᴴ +
      (staggeredField ((0 : Fin 2), true))ᴴ * staggeredField ((0 : Fin 2), false) = 0 := by
  simpa using (staggeredField_car ((0 : Fin 2), false) ((0 : Fin 2), true)).1

example :
    staggeredField ((1 : Fin 2), true) * (staggeredField ((1 : Fin 2), true))ᴴ +
      (staggeredField ((1 : Fin 2), true))ᴴ * staggeredField ((1 : Fin 2), true) = 1 := by
  simpa using (staggeredField_car ((1 : Fin 2), true) ((1 : Fin 2), true)).1
