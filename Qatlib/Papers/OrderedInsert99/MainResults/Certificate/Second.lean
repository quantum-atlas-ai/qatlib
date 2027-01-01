/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Circle.Matching
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Second Laurent stage for three queries and 52 positions
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedInsert99.MainResults.Certificate

open scoped Classical
open Real (sqrt pi)

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Finset

variable {n k j : ℕ}


open Circle

/-- Integer numerators of the second intermediate Laurent vector. -/
def second (i : ℕ) : ℤ :=
  [2433600000000, 861494400000, 638820000000, 440481600000, 313934400000,
   244576800000, 181303200000, 114379200000, 63273600000, 25552800000,
   -15818400000, -55972800000, -86392800000, -111945600000, -139932000000,
   -164268000000, -182520000000, -198338400000, -215373600000, -227541600000,
   -237276000000, -245793600000, -254311200000, -259178400000, -260395200000,
   -264045600000, -266479200000, -264045600000, -260395200000, -259178400000,
   -254311200000, -245793600000, -237276000000, -227541600000, -215373600000,
   -198338400000, -182520000000, -164268000000, -139932000000, -111945600000,
   -86392800000, -55972800000, -15818400000, 25552800000, 63273600000,
   114379200000, 181303200000, 244576800000, 313934400000, 440481600000,
   638820000000, 861494400000].getD i 0

private def secondFactor (i : ℕ) : ℤ :=
  [1165951, 172494, 233221, 149676, 60897,
   53592, 54667, 14960, -15186, -12760,
   -22281, -49949, -62687, -60536, -71600,
   -88075, -91687, -89817, -97893, -100883,
   -96111, -94221, -99849, -96768, -83746,
   -82159, -85699, -76644, -64162, -65063,
   -64854, -55349, -49742, -50520, -47190,
   -36230, -38161, -44042, -34671, -21478,
   -28419, -32275, -10740, 4822, -7401,
   4129, 54237, 72638, 62246, 165107,
   438585, 738877].getD i 0

private theorem second_test : test 52 second secondFactor 1220133 = true := by
  decide +kernel

theorem second_positive : Positive (divide 52 2433600000000 second) :=
  fun _ hz => sound (by decide) second_test hz

end Qatlib.Papers.OrderedInsert99.MainResults.Certificate
