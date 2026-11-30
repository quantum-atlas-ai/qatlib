/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QuadChar00.MainResults.JacobiDenominator

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.QuadChar00.MainResults.JacobiDenominator

/-- A regular consumer can compile a function that calls the decoder. -/
def jacobiDenominatorAt131 (bin : ℕ) : Option ℕ := decodeDenominator 8 bin 131

/-- The rounding theorem is available to an ordinary module consumer. -/
example : decodeDenominator 8 (131 * 2 / 7) 131 = some 7 :=
  decode_denominator_of_floor (n := 7) (y := 2) (by decide) (by decide)
    (by decide) (by decide)

/-- The same result covers composite odd moduli and nonmultiple register lengths. -/
example : decodeDenominator 16 (521 * 2 / 15) 521 = some 15 :=
  decode_denominator_of_floor (n := 15) (y := 2) (by decide) (by decide)
    (by decide) (by decide)
