/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.DiagMatEig19.MainResults.TaylorHistory
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Qatlib.Papers.DiagMatEig19

example :
    taylorHistoryMass Complex.I 1 (fun _ : Fin 1 => (1 : ℂ)) 2 = 6 := by
  rw [taylor_history_mass_eq]
  unfold taylorWeight
  rw [Fin.sum_univ_two]
  norm_num [taylorCoefficient]
