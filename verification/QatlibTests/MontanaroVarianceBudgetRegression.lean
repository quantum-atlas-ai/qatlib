/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.MCMontanaro15.MonteCarlo.VarianceBudget

/-!
# Signed Monte Carlo resource consumer

The tolerance-to-grid calibration is usable from the ordinary module system.
-/

set_option warningAsError true

open Qatlib.Papers.MCMontanaro15.MonteCarlo

example : 4 ≤ varianceLayers (1 : ℝ) (1 / 64) ∧
    8 * (1 : ℝ) * (1 / 2)^varianceLayers 1 (1 / 64) ≤ 1 / 64 := by
  have h := variance_layers_spec 1 (1 / 64) (by norm_num)
  exact ⟨h.1, h.2.1⟩

#print axioms variance_estimator_accuracy_and_resources
