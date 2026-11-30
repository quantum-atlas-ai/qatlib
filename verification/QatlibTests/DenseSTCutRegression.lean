/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.DenseSTCut24.StrongBlocks
import Mathlib.Data.Fintype.Defs
import Mathlib.Tactic.NormNum

open Qatlib.Foundations.TerminalFlow.Residual
open Qatlib.Papers.DenseSTCut24.StrongBlocks

private def capacity (u v : Bool) : ℝ := if u = v then 0 else 1

private noncomputable def direct : Flow capacity false true where
  entry u v := if u = v then 0 else if u then -1 else 1
  skew u v := by cases u <;> cases v <;> norm_num
  feasible u v := by cases u <;> cases v <;> norm_num [capacity]
  conserved u hs ht := by cases u <;> contradiction

example : direct.remaining false true = 0 := by norm_num [Flow.remaining, direct, capacity]

example : cut direct.entry {false} = direct.value :=
  direct.cut_eq_value {false} (by simp [TerminalShore])

example : crossingSlot id false (true, 1) = true := rfl

example : Real.sqrt (1024 * 64) / (1 / 4) = 64 * Real.sqrt (1024 * (1 / 4) * 1) :=
  balanced_query_terms 1024 64 1 (1 / 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
