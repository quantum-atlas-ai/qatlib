/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ManyBodyFermi97.MainResults.SortingAntisymmetry

set_option warningAsError true

namespace QatlibTests.Papers.ManyBodyFermi97

open Qatlib.Papers.ManyBodyFermi97.MainResults
open Qatlib.Papers.ManyBodyFermi97.MainResults.SortingAntisymmetry
open scoped Classical

/-- A transposed two-particle branch returns all three auxiliary registers to identity. -/
example :
    sortAndClear 2 2 (id, Equiv.swap 0 1, 1, 1) =
      (⇑((Equiv.swap 0 1 : Equiv.Perm (Fin 2))⁻¹), 1, 1, 1) := by
  simpa using sortAndClear_branch (m := 2) (n := 2) strictMono_id (Equiv.swap 0 1)

/-- The full preparation has the corrected signed amplitudes and clean auxiliaries. -/
example (x : Registers 2 2) :
    antisymmetrize id x = SignedOrbit.corrected id x.1 *
      Qatlib.Foundations.PureStateMath.Ket (1, 1, 1) x.2 :=
  antisymmetrize_ordered strictMono_id x

end QatlibTests.Papers.ManyBodyFermi97
