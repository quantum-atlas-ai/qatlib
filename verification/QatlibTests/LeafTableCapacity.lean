/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

import Qatlib.Papers.FormalKernels26.TableCosts.LeafStorage

open Qatlib.Concepts.CutRankDp Qatlib.Papers.FormalKernels26

example : (DecompTree.node ∅ (.leaf (0 : ℕ)) (.leaf 1)).leaves.card = 2 := by
  rw [leaf_count_eq _ (by simp [TreeDisjoint, DecompTree.leaves])]
  decide
