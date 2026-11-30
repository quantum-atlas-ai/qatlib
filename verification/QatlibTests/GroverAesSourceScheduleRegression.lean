/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.GroverAES15.NativeSearch.SourceSchedule

/-!
# Source schedule consumer

The exact abstract circuit length for the AES-128 register agrees with
the certified integer used in the source resource arithmetic.
-/

set_option warningAsError true

open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SearchStopping.KnownCount
open Qatlib.Papers.GroverAES15.NativeOracle
open Qatlib.Papers.GroverAES15.GroverLedger
open Qatlib.Papers.GroverAES15.NativeSearch

example : QueryCount (sourceScheduleProgram 128 3) = quotedIters128 := by
  rw [sourceScheduleProgram, workCircuit_queries, queryCount_preparedGroverCircuit, source_rounds_128]

#print axioms source_schedule_success_and_counts
