/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SimonSymKey16.RandomAnalysis.UniformBinaryRank
import Mathlib.Tactic.NormNum

open Qatlib.Papers.SimonSymKey16.RandomAnalysis

namespace QatlibTests.UniformBinaryRank

/-- For two one-bit rows, at most one of the four matrices has a nontrivial kernel. -/
theorem two_rows_one_column :
    ((rankDeficient 1 2).card : ℝ) / Fintype.card (Fin 2 → Fin 1 → ZMod 2) ≤ 1 / 4 := by
  exact (rank_deficient_fraction_le 1 2 (by decide)).trans (by norm_num)

end QatlibTests.UniformBinaryRank
