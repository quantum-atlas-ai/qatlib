/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ExactSimon97.MainResults.StoppingCost

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.ExactSimon97.StoppingCost
open Qatlib.Papers.ExactSimon97.CertifiedStopping
open Qatlib.Concepts.HspRecovery.ReductionCore Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.PauliClifford.ExactRank

private def prices : GatePrices := ⟨1, 4, 7, 1, 2⟩

example : gateBudget prices 0 0 = 7 := by decide

example (rows : List (Reg 3)) (k : ℕ) : gateBill prices rows k ≤ gateBudget prices 3 k :=
  gate_bill_le prices rows k

example (rows : List (Reg 3)) (x : Reg 3) :
    booleanEchelonRun (rows ++ [x]) = booleanInsertRow (booleanEchelonRun rows) x :=
  echelon_run_append rows [x]

example (f : BooleanVec 3 → Bool) (rows : List (Reg 3)) :
    incrementalStop f rows = certifiedStop f rows :=
  incremental_stop_eq f rows
