/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QndCavityTomo11.MainResults.PrintedWord

set_option autoImplicit false
set_option warningAsError true

open scoped ComplexOrder

open Qatlib.Papers.QndCavityTomo11.MainResults

example (row : Fin 6) (outcome : QndBasis) :
    tablePopulation xInput row outcome = 1 / 4 :=
  printed_table_uniform row outcome

example :
    ∃ ρ σ : QndMatrix, ρ.PosSemidef ∧ σ.PosSemidef ∧ ρ.trace = 1 ∧ σ.trace = 1 ∧
      ρ ≠ σ ∧ ∀ row a, tablePopulation ρ row a = tablePopulation σ row a :=
  printed_table_not_informationally_complete
