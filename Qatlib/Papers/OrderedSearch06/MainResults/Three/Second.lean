/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.OrderedInsert99.MainResults.Certificate.Combine

@[expose] public section

/-!
# A rational certificate for the second intermediate polynomial on 56 addresses
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Three

open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Papers.OrderedInsert99.MainResults
open Qatlib.Papers.OrderedInsert99.MainResults.Circle

/-- Integer numerators at the second stage. -/
def second (j : ℕ) : ℤ :=
  [1254400000000, 497269248000, 327216512000, 235846016000, 177779840000,
   137764480000, 100621696000, 73670912000, 47598208000, 25677568000,
   5143040000, -12268032000, -29415680000, -43784832000, -57495424000,
   -69437312000, -80563840000, -89896576000, -98777728000, -106097152000,
   -112714112000, -118189568000, -123094272000, -126750848000, -130037376000,
   -132320384000, -134057728000, -134929536000, -135443840000, -134929536000,
   -134057728000, -132320384000, -130037376000, -126750848000, -123094272000,
   -118189568000, -112714112000, -106097152000, -98777728000, -89896576000,
   -80563840000, -69437312000, -57495424000, -43784832000, -29415680000,
   -12268032000, 5143040000, 25677568000, 47598208000, 73670912000,
   100621696000, 137764480000, 177779840000, 235846016000, 327216512000,
   497269248000].getD j 0

private def factor (j : ℕ) : ℤ :=
  [766858, 211905, 152846, 98050, 57813,
   59572, 26159, 21560, 6770, -1124,
   -16404, -18274, -32138, -36477, -44581,
   -48295, -56712, -56912, -62953, -63910,
   -66425, -65333, -68074, -64659, -65001,
   -62263, -60986, -56312, -55944, -50652,
   -48718, -44759, -43155, -37664, -37838,
   -33202, -31989, -28660, -29252, -23564,
   -25581, -21322, -20738, -15885, -18279,
   -7581, -9352, -539, 4778, 20958,
   18282, 58083, 69215, 109908, 247512,
   648450].getD j 0

private theorem bound : test 56 second factor 1073934 = true := by
  decide +kernel

/-- The second polynomial is nonnegative at every point of the unit circle. -/
theorem second_positive : Positive (divide 56 1254400000000 second) :=
  fun _ hz => sound (by decide) bound hz

end Qatlib.Papers.OrderedSearch06.MainResults.Three
