/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QWalkAmbainis03.Algorithm3.GeometricQueryCost

set_option warningAsError true

namespace QatlibTests.Papers.QWalkAmbainis03

open Qatlib.Concepts.WalkFind.SearchAlgorithm Qatlib.Concepts.WalkFind.UniqueCollision
open Qatlib.Papers.QWalkAmbainis03.Algorithm3.GeometricQueryCost

/-- A valid read-all leaf consumes at most the memory cap with zero walk budget. -/
example {N M k r : ℕ} [NeZero M] (f : Algorithm3Frame N) (A : RandomQueryAlgorithm N M k)
    (hvalid : algorithm3Valid r 1 (.readAll f A)) (hr : Real.sqrt N ≤ r) :
    (callQueries A : ℝ) ≤ r := by
  simpa [treeQueries] using
    tree_queries_le (.readAll f A) hvalid (a := 0) (B := 0) True.intro
      le_rfl zero_lt_one le_rfl hr True.intro

end QatlibTests.Papers.QWalkAmbainis03
