/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.DynamicProg24.MainResults.MemoryCopySchedule

/-!
# Strict consumer for the memory copy schedule

The two recursion levels request different numbers of memory preparations.
The client observes distinct root inputs and checks the exact copy,
query count and query depth.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace QatlibTests.MemoryScheduleRegression

open Qatlib.Papers.DynamicProg24

/-- Two memory-usage queries at the first level and three at the second. -/
private def perLevel (k : ℕ) : ℕ := k + 2

/-- A root input carrying its two branch indices. -/
private def samples : CopyPath perLevel 2 → ℕ
  | (i, (j, ())) => 1 + i.val + j.val

/-- A scalar consumer which adds the working and all memory inputs. -/
private def consume (n : ℕ) (work : ℕ) (memory : Fin (perLevel n) → ℕ) : ℕ :=
  work + ∑ i, memory i

example : evaluateCopies perLevel consume 2 samples = 42 := by decide

example : Fintype.card (CopyPath perLevel 2) = 12 := by decide

example : memoryCalls perLevel 2 = 11 ∧ memoryDepth perLevel 2 = 5 := by decide

example : Fintype.card (CopyPath (fun _ => 2) 3) = 27 ∧
    memoryDepth (fun _ => 2) 3 = 6 :=
  constant_schedule_resources 2 3

end QatlibTests.MemoryScheduleRegression
