/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.HamSimQSP17.EndToEnd.SparseAccessOutput

set_option warningAsError true
set_option autoImplicit false

open Matrix
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QsvtCore.PhaseExistence
open Qatlib.Papers.HamSimQSP17.EndToEnd

example (x : SparseWorkspace Bool Bool 2 2) :
    swapSparseAddresses (swapSparseAddresses x) = x := rfl

example (D : SparseAccess Bool Bool 2 2) (t : ℚ) :
    hamiltonianEvolution D.encoded ((2 * t : ℚ) : ℝ) =
      hamiltonianEvolution D.matrix (t : ℝ) := square_sparse_physical_time D (by decide) t

#print axioms square_sparse_qsp_output
