/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.BrickShad23.TraceRecurrence
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Finite brickwork trace values

The consumer evaluates the printed recurrences and their closed forms in
the periodic four-site and open four- and six-site cases.
-/

namespace QatlibTests.BrickworkTrace

open Qatlib.Papers.BrickShad23.TraceRecurrence

/-- The periodic four-site contraction has the closed-form value 4752. -/
theorem periodic_four_sites : positiveRoot ^ 2 + negativeRoot ^ 2 = 4752 := by
  rw [← periodic_formula 1]
  norm_num [periodicTrace, periodicAux]

/-- The shortest nontrivial open trace with the printed base values is 624. -/
theorem open_four_sites : openFormula 0 = 624 := by
  rw [← open_formula]
  norm_num [openTrace, openAux]

/-- Adding the next open brick gives the trace 48,960. -/
theorem open_six_sites : openFormula 1 = 48960 := by
  rw [← open_formula]
  norm_num [openTrace, openAux]

end QatlibTests.BrickworkTrace
