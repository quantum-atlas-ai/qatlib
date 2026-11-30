/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.AmpTransform14.OffsetRecovery.SeededOffsetSearch

/-!
# Seeded offset consumer

The marked oracle is exercised with two candidate periods and a seed at the
upper endpoint of its progression.
-/

set_option warningAsError true

open Qatlib.Papers.AmpTransform14.OffsetRecovery

private def progression (x : Fin 16) : Bool :=
  decide (x.val = 2 ∨ x.val = 5 ∨ x.val = 8 ∨ x.val = 11)

example : (verifiedSeedOffset progression (11 : Fin 16) 4 3).1 = some (2, 3) := by
  decide

example : (verifiedSeedOffset progression (11 : Fin 16) 4 2).1 = none := by
  decide

example : (verifiedSeedOffset progression (11 : Fin 16) 4 3).2 ≤ 5 := by
  decide

#print axioms seeded_amplified_recovery
