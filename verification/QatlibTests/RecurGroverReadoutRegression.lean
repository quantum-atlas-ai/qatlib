/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.RecurGrover00.MainResults.DiscreteReadout
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Qatlib.Papers.RecurGrover00.MainResults

example : roundedReadout (5 / 2) = 3 := by
  apply (Nat.floor_eq_iff' (by decide)).2
  norm_num

example : roundedReadout (12 / 5) = 2 := by
  apply (Nat.floor_eq_iff' (by decide)).2
  norm_num

example (a : Fin 1 ⊕ Fin 2 → ℂ) (β γ : ℝ) (η : Fin 1 ⊕ Fin 2 → ℂ) :
    markedReadout β γ η a 0 =
      Qatlib.Papers.RecurGrover00.MainResults.weightK a := rfl

#check rounded_peak_readout
#check rounded_half_period_readout
