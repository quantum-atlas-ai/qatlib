module

public import Qatlib.Papers.FischerQSE25.RatioEstimation

/-! # A three-record consumer of the empirical overlap distribution -/

public section

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.Papers.FischerQSE25

open Qatlib.Papers.FischerQSE25.RatioEstimation

/-- The exact mass of the zero-normalization event in the three-record experiment. -/
theorem three_record_zero_normalization :
    ((recordTriples.filter fun (a,b,c) => twiceOverlap a + twiceOverlap b + twiceOverlap c == 0)
      |>.map tripleRecordMass).sum = 17 / 72 :=
  zero_snapshot_overlap_mass

end QatlibTests.Papers.FischerQSE25
