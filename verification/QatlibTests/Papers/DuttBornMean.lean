/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.DuttCSHORE23.BornWeightedShots

@[expose] public section

namespace QatlibTests.Papers.DuttBornMean

open Qatlib.Papers.DuttCSHORE23

/-- Consume the full weighted-estimator law through its normal public import. -/
theorem consumes_born_mean : WeightedPauliLaw := weighted_pauli_law

end QatlibTests.Papers.DuttBornMean
