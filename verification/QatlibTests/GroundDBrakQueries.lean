/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.GroundDBrak24.MainResults.FoldedQueries

@[expose] public section

/-!
# Counting typed queries in the printed second refinement

The test consumes the unfolded and printed products as separate words and
checks the original distinction between the two Hamiltonian generators
and the warm-start unitary.
-/

namespace QatlibTests.GroundDBrakQueries

open Qatlib.Papers.GroundDBrak24.MainResults.FoldedQueries

/-- The short printed word gives the three distinct query counts in Eq. (23). -/
theorem checked_printed_word (r : ℝ) :
    count .warm (secondPrinted r) = 9 ∧ count .hamiltonian (secondPrinted r) = 4 ∧
      count .diagonal (secondPrinted r) = 5 :=
  second_printed_counts r

/-- The level-three input-Hamiltonian call count follows from the actual word and power law. -/
theorem checked_third_input (r : ℝ) :
    count .hamiltonian (unfolded (firstOrder r) 3) = 13 := by
  have h := hamiltonian_power (firstOrder r) 3
  have slots : formulaCalls (firstOrder r) = 1 := rfl
  rw [slots] at h
  omega

end QatlibTests.GroundDBrakQueries
