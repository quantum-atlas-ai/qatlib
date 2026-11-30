/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.TriangleFind16.MainResults.SubsetSecondMoment

/-! Check a two-element sample from a three-element population. -/

set_option warningAsError true

open scoped BigOperators
open Qatlib.Papers.TriangleFind16.MainResults

namespace QatlibTests.TriangleFind16SecondMoment

example : (𝔼 S ∈ (Finset.range 3).powersetCard 2, (((Finset.range 2) ∩ S).card : ℝ) ^ 2) ≤
    2 * ((2 : ℝ) * 2 / 3) ^ 2 := by
  simpa only [Finset.card_range, Nat.cast_ofNat] using
    subset_second_moment_le_twice_square (Finset.range 2) (Finset.range 3)
      (by decide) (x := 2) (by decide) (by decide) (by decide)

end QatlibTests.TriangleFind16SecondMoment
