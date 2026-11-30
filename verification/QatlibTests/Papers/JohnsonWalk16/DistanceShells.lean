/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.JohnsonWalk16.GraphSearch.DistanceShells
import Mathlib.Tactic.NormNum

set_option warningAsError true
set_option autoImplicit false

open Matrix
open Qatlib.Papers.JohnsonWalk16.GraphSearch

private def marked : JohnsonVertex 6 3 := ⟨{0, 1, 2}, by decide⟩

example : shellCount marked 2 = 9 := by
  rw [shellCount_eq_choose marked 2 (by decide)]
  decide

example : shellState marked 1 ⬝ᵥ shellState marked 3 = 0 := by
  have h := (tetrahedral_shell_basis (by decide) marked 1 3).2.1
  norm_num at h
  exact h
