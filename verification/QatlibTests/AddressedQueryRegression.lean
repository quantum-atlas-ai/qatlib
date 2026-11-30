/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QuarticQuery26.AddressedQuery

set_option warningAsError true

open Qatlib.Papers.QuarticQuery26

example (circuit : AddressCircuit 3 2) (table : AddressTable 4 2 3 2)
    {i j : Fin 4} {s t : Fin 2 → Bool}
    (hi : WinsAt circuit table i s) (hj : WinsAt circuit table j t) : i = j :=
  winner_unique hi hj

example : columnCount 3 = 64 ∧ repetitionCount 3 = 120 := ⟨rfl, rfl⟩

example (a : ℝ) (ha : a < 4) : ∃ k : ℕ, 2 ≤ k ∧ a / 2 < 2 - 1 / (k : ℝ) :=
  exists_exponent_gap ha
