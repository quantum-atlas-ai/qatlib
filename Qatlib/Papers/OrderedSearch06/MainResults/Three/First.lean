/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Certificate.Combine

@[expose] public section

/-!
# A rational certificate for the first intermediate polynomial on 56 addresses
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Three

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Papers.OrderedInsert99.MainResults
open Qatlib.Papers.OrderedInsert99.MainResults.Circle

/-- Integer numerators at the first stage. -/
def first (j : ℕ) : ℤ :=
  [1254400000000, 1102069248000, 909616512000, 795846016000, 715379840000,
   652964480000, 593421696000, 544070912000, 495598208000, 451277568000,
   408343040000, 368531968000, 328984320000, 292215168000, 256104576000,
   221762688000, 188236160000, 156503424000, 125222272000, 95502848000,
   66485888000, 38610432000, 11305728000, -14750848000, -40437376000,
   -65120384000, -89257728000, -112529536000, -135443840000, -157329536000,
   -178857728000, -199520384000, -219637376000, -238750848000, -257494272000,
   -274989568000, -291914112000, -307697152000, -322777728000, -336296576000,
   -349363840000, -360637312000, -371095424000, -379784832000, -387815680000,
   -393068032000, -398056960000, -399922432000, -400401792000, -396729088000,
   -392178304000, -377435520000, -359820160000, -324153984000, -255183488000,
   -107530752000].getD j 0

private def factor (j : ℕ) : ℤ :=
  [421801, 466407, 304910, 217844, 172764,
   170852, 147508, 143871, 135438, 132254,
   121895, 120495, 111611, 106853, 99120,
   94778, 85735, 81343, 73645, 68365,
   60848, 56756, 49058, 44829, 38246,
   34054, 27047, 23744, 16785, 12982,
   6392, 3028, -4572, -7502, -14971,
   -18625, -26690, -29551, -39436, -42809,
   -53123, -57641, -71032, -74785, -91590,
   -98029, -116817, -123641, -151189, -155343,
   -187290, -197544, -236882, -226954, -323094,
   -254932].getD j 0

private theorem bound : test 56 first factor 477458 = true := by
  decide +kernel

/-- The first polynomial is nonnegative at every point of the unit circle. -/
theorem first_positive : Positive (divide 56 1254400000000 first) :=
  fun _ hz => sound (by decide) bound hz

end Qatlib.Papers.OrderedSearch06.MainResults.Three
