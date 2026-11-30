/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SampleComplex16.MainResults.ParityWord

set_option warningAsError true

open Qatlib.Papers.SampleComplex16

example : parityWeight ([0, 0, 1] : List (Fin 2)) = 1 := by decide

example (word : List (Fin 2)) (hlen : word.length = 2) : parityWeight word ≠ 1 :=
  parity_weight_ne_of_odd_gap word 1 (by rw [hlen])
