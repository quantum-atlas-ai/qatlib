/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

import Qatlib.Papers.QSPIto26.MainResults.SignalParity
import Qatlib.Papers.QWalkConnect06.MainResults.PairedSteps

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.QSPIto26.MainResults.Core
open Qatlib.Papers.QSPIto26.MainResults
open Qatlib.Papers.QWalkConnect06.MainResults

example (k θ : ℝ) : runWord k θ (pairedWord 3) = Qatlib.Papers.QWalkConnect06.MainResults.Ustep k θ ^ 6 ∧
    (pairedWord 3).count .coin = 6 ∧ (pairedWord 3).count .displacement = 6 ∧
    (pairedWord 3).length = 12 := even_walk_accounting k θ 6 (by decide)

example (k : ℕ) : Constructible k (C' 1 : MLaurent 1) 0 ↔ ∃ t, k = 2*t := by
  have hz : ZeroStep (C' 1 : MLaurent 1) 0 := ⟨0,by simp,rfl⟩
  have ha : mqspCDA (C' 1 : MLaurent 1) 0 0 = true := by rw [mqspCDA.eq_1, ite_eq_left hz]
  simpa [degTotal,Qatlib.Papers.QSPIto26.MainResults.Lemma7.degVar_C'] using
    attainable_lengths_of_acceptance (by decide : 0 < 1) (C' 1) 0 ha k
