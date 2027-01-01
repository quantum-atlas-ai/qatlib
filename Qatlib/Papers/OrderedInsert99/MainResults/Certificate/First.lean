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
# First Laurent stage for three queries and 52 positions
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

/-- Integer numerators of the first intermediate Laurent vector. -/
def first (i : ℕ) : ℤ :=
  [2433600000000, 2031494400000, 1762020000000, 1516881600000, 1343534400000,
   1227376800000, 1117303200000, 1003579200000, 905673600000, 821152800000,
   732981600000, 646027200000, 568807200000, 496454400000, 421668000000,
   350532000000, 285480000000, 222861600000, 159026400000, 100058400000,
   43524000000, -11793600000, -67111200000, -118778400000, -166795200000,
   -217245600000, -266479200000, -310845600000, -353995200000, -399578400000,
   -441511200000, -479793600000, -518076000000, -555141600000, -589773600000,
   -619538400000, -650520000000, -679068000000, -701532000000, -720345600000,
   -741592800000, -757972800000, -764618400000, -770047200000, -779126400000,
   -774820800000, -754696800000, -738223200000, -715665600000, -635918400000,
   -484380000000, -308505600000].getD i 0

private def firstFactor (i : ℕ) : ℤ :=
  [693702, 524925, 431448, 310757, 243256,
   235878, 228559, 204094, 190304, 188846,
   176878, 159659, 149973, 143277, 129325,
   115903, 107522, 99962, 87422, 78712,
   71828, 64883, 53713, 45559, 42142,
   32472, 20909, 14695, 8902, -3322,
   -13366, -20145, -28761, -39965, -50966,
   -55939, -67039, -81788, -91290, -97440,
   -115367, -136416, -147160, -160990, -195037,
   -224541, -237227, -268438, -330217, -366384,
   -361731, -444723].getD i 0

private theorem first_test : test 52 first firstFactor 923740 = true := by
  decide +kernel

theorem first_positive : Positive (divide 52 2433600000000 first) :=
  fun _ hz => sound (by decide) first_test hz

end Qatlib.Papers.OrderedInsert99.MainResults.Certificate
