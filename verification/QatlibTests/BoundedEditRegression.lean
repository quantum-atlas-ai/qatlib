/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.BoundedEdit23.EditAnchor

set_option warningAsError true

namespace QatlibTests.BoundedEditRegression

open Qatlib.Concepts.StringAlign.Alignment
open Qatlib.Papers.BoundedEdit23.EditAnchor

/-- The public alignment interface witnesses a diagonal substitution. -/
theorem single_substitution : Align [false] [true] 1 :=
  Align.diagonal Align.empty

/-- A copy beginning at the second character may overlap its earlier
occurrence, as in the paper's factorization. -/
theorem overlapping_factor : PreviousFactor ['a', 'a', 'a'] 1 2 := by
  exact ⟨by decide, by decide, 0, by decide, rfl⟩

end QatlibTests.BoundedEditRegression
