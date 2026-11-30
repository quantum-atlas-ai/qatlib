/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ReinfLearning16.MainResults.ReplicaIsing
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

namespace QatlibTests.ReplicaIsing

open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.ReinfLearning16.MainResults.ReplicaIsing

example : (NormedSpace.exp ((↑(0 : ℝ) : ℂ) • PauliX)) false true = 0 := by
  rw [pauli_x_transfer (0 : ℝ) false true]
  simp [transferEntry]

example : gibbsProb 1 (fun _ : Bool => 0) true = 1 / 2 := by
  norm_num [gibbsProb, partition]

end QatlibTests.ReplicaIsing
