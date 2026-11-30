/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.TimeDepHamSim19.MainResults.EqualMassTime
import Mathlib.Tactic.NormNum

/-! Strict consumers for an integrated norm of six split into two segments. -/

set_option warningAsError true

open MeasureTheory
open Qatlib.Papers.TimeDepHamSim19.MainResults

namespace QatlibTests.TimeDepHamSim19EqualMass

example : ∃ cut : Fin 3 → ℝ, cut 0 = 0 ∧ cut (Fin.last 2) = 3 ∧ StrictMono cut ∧
    ∀ j : Fin 2, (∫ _y in cut j.castSucc..cut j.succ, (2 : ℝ)) = 3 := by
  have h := exists_equal_mass_subdivision (fun _ => (2 : ℝ)) (a := 0) (b := 3) (r := 2)
    (by norm_num) (continuous_const.intervalIntegrable 0 3)
    (by intros; norm_num) (by norm_num [intervalIntegral.integral_const]) (by decide)
  norm_num [intervalIntegral.integral_const] at h ⊢
  exact h

end QatlibTests.TimeDepHamSim19EqualMass
