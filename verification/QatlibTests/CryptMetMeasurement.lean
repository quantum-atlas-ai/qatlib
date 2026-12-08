/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

import Qatlib.Papers.CryptMet17.MainResults.PrintedMeasurement

open scoped ComplexOrder
open Qatlib.Papers.CryptMet17.MainResults
set_option autoImplicit false
set_option warningAsError true

/-- The published finite witness exposes the diagonal entry to an ordinary
consumer. -/
example : printedRemainder 0 0 = (-1 : ℂ) :=
  printed_remainder_not_psd.1

/-- The same witness rules out membership in the PSD cone required of a POVM
effect. -/
example : ¬ printedRemainder.PosSemidef :=
  printed_remainder_not_psd.2

#print axioms printed_remainder_not_psd
