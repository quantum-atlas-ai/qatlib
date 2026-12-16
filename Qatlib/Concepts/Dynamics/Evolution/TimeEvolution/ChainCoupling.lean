/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# Coupling between adjacent sites of a weighted path

This module preserves the names used by existing consumers.
-/

set_option autoImplicit false
noncomputable section

namespace Qatlib.Papers.StateTransfer03.MainResults.Source

/-- The engineered chain coupling `lam / 2 * sqrt (n * (N - n))`. -/
def engineeredCoupling (N : ℕ) (lam : ℝ) (n : ℕ) : ℝ :=
  lam / 2 * Real.sqrt ((n : ℝ) * ((N : ℝ) - (n : ℝ)))

end Qatlib.Papers.StateTransfer03.MainResults.Source
