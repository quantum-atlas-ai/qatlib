/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Information.States.PureStateMath.BitCarriers
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import Qatlib.Foundations.Information.States.PureStateMath.QubitPauli

@[expose] public section

/-!
# Bridge between `Bool`-indexed and `Fin 2`-indexed single-qubit gates

Connects the `Matrix Bool Bool ℂ` gates of `PureStateMath.Qubit` (`PauliX`, `PauliZ`, `Hadamard`)
to the `Matrix (Fin 2) (Fin 2) ℂ` kernel of `PureStateMath.QubitPauli` (`pauliX`, `pauliZ`,
`hadamard`) through `reindexMatrix boolEquivFin2` (`Q = 3`, `P = 0`).
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Foundations.PureStateMath.QubitPauliBridge

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BitCarriers
open Qatlib.Foundations.PureStateMath.QubitPauli

/-- Reindexing `PureStateMath.PauliX` from `Bool` to `Fin 2` yields `QubitPauli.pauliX`. -/
@[simp] theorem reindex_pauliX :
    reindexMatrix boolEquivFin2 PauliX = pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reindexMatrix, boolEquivFin2, PauliX, permMatrix, pauliX]

/-- Reindexing `PureStateMath.PauliZ` from `Bool` to `Fin 2` yields `QubitPauli.pauliZ`. -/
@[simp] theorem reindex_pauliZ :
    reindexMatrix boolEquivFin2 PauliZ = pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reindexMatrix, boolEquivFin2, PauliZ, pauliZ]

/-- Reindexing `PureStateMath.Hadamard` from `Bool` to `Fin 2` yields `QubitPauli.hadamard`. -/
@[simp] theorem reindex_hadamard :
    reindexMatrix boolEquivFin2 Hadamard = QubitPauli.hadamard := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reindexMatrix, boolEquivFin2, Hadamard, QubitPauli.hadamard, walsh]

end Qatlib.Foundations.PureStateMath.QubitPauliBridge
