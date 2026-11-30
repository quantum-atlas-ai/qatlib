/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SemiprimeFact15.MainResults.FourierFactor

/-!
# Safe semiprime readout consumer

The classical readout reaches the same unordered factors from a linear
denominator and a quadratic denominator, and rejects a trivial denominator.
-/

set_option warningAsError true

open Qatlib.Papers.SemiprimeFact15.MainResults
open Qatlib.Papers.SemiprimeFact15.MainResults

example : safeFactorPostprocess 77 3 = some {7, 11} := by decide

example : safeFactorPostprocess 77 15 = some {7, 11} := by
  have hs : sComplement 15 = 30 := by decide
  rw [safeFactorPostprocess, ite_eq_right (show ¬(15 = 1 ∨ 15 = 2) by decide), hs,
    ite_eq_right (show ¬3*30 < 77 by decide)]
  change checkedFactors 77 (9 - Nat.sqrt 4) (9 + Nat.sqrt 4) = some {7, 11}
  rw [show Nat.sqrt 4 = 2 from Nat.sqrt_eq 2]
  rfl

example : safeFactorPostprocess 77 2 = none := by decide

#print axioms safe_semiprime_actual_fourier_factor
