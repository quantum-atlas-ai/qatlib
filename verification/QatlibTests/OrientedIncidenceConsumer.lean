/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Concepts.SimplicialOps.BoundaryOracle.OrientedIncidence

open Matrix
open Qatlib.Concepts.BlockEncoding (BlockEncoding)
open Qatlib.Concepts.SimplicialOps.BoundaryOracle

-- The adjoint uses the same selector normalization and interchanges the face grades.
example {V : Type*} [LinearOrder V] [Fintype V] (valid : Finset V → Bool) (q : ℕ)
    (clean : V) :
    BlockEncoding (orientedBoundary valid q)ᴴ (boundaryUnitary clean)ᴴ
      (boundaryFrame valid (q + 1) clean) (boundaryFrame valid q clean)
      (Fintype.card V : ℝ) 0 :=
  (boundary_encoding_norm_and_adjoint valid q clean).2
