/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SmoothTensor25.Tradeoff

set_option warningAsError true

namespace QatlibTests.SmoothTensorRegression

open Qatlib.Concepts.SubsetKikuchi.SubsetMatrix

/-- The printed order-three cutoff rejects every pair of level-five sets. -/
theorem odd_order_three_vanishes (s t : Level 12 5) (contract : Level 12 5 → Level 12 5 → ℝ) :
    oddPrintedEntry 3 contract s t = 0 := oddPrintedEntry_zero (by decide) contract s t

end QatlibTests.SmoothTensorRegression
