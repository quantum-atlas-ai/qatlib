/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.DistinctLB26.MainResults.Execution.WeightedTransfer

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.DistinctLB26.MainResults.Execution
open Qatlib.Papers.DistinctLB26.MainResults.Execution

namespace QatlibTests.DistinctLB26WeightedTransfer

/-- A nonuniform two-label law weights the outputs of an actual phase query. -/
theorem nonuniform_query_transfer (φ : Local 1 2 Unit) (a : Work 1 2 Unit) :
    sampleTransfer (fun b : Bool => fun _ => if b then 1 else 0)
        (fun b => if b then 3 / 4 else 1 / 4)
        (execute [Instr.oracle] (zeroInput φ)) (true, a) =
      (Real.sqrt (3 / 4 : ℝ) : ℂ) * inputRun (fun _ => 1) [Instr.oracle] φ a := by
  simp only [sample_transfer_apply, ite_true]

end QatlibTests.DistinctLB26WeightedTransfer
