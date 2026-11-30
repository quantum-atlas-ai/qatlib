/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QBoltzmann16.ConditionalLaw.CommutingClamp
import Qatlib.Papers.QBoltzmann16.MainResults.VisibleSector

set_option autoImplicit false
set_option warningAsError true

open Matrix
open Qatlib.Papers.QBoltzmann16.MainResults
open Qatlib.Papers.QBoltzmann16.ConditionalLaw

namespace QatlibTests.QBoltzmann16CommutingClamp

/-- Conditioning on one input qubit gives the clamped Gibbs law for a nontrivial
output projection on the other qubit. -/
theorem first_input_first_output :
    let V := visibleInclusion (H := 2) (0 : Fin 2)
    let H : Operator (2 * 2) := 1
    let L : Operator 2 := diagonal fun i => if i = 0 then 1 else 0
    0 < marginalizedProbability (2 * 2) H (V * Vᴴ) ∧
      marginalizedProbability (2 * 2) H (V * L * Vᴴ) /
        marginalizedProbability (2 * 2) H (V * Vᴴ) =
      conditionalProbability 2 (clampHamiltonian V H) L := by
  exact commuting_clamp_probability _ _ _ (by decide) (by decide) Matrix.isHermitian_one
    (visibleInclusion_gram (H := 2) (0 : Fin 2)) (Commute.one_left _)

end QatlibTests.QBoltzmann16CommutingClamp
