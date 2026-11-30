/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QMAvsQCMA25.MainResults.BranchPerturbation
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Qatlib.Papers.QMAvsQCMA25.MainResults

example : Fintype.card (BranchHistory 3 1) = 32 := by
  rw [card_branch_history]
  decide

example :
    ‖assembleBranchState (fun _ : BranchHistory 3 1 => ContinuousLinearMap.id ℂ ℂ)
        (fun _ => ContinuousLinearMap.id ℂ ℂ) (1 : ℂ) -
      assembleBranchState (fun _ : BranchHistory 3 1 => ContinuousLinearMap.id ℂ ℂ)
        (fun _ => 0) (1 : ℂ)‖ ≤ 64 := by
  have h := branch_perturbation_le (T := 1) (n := 3) (by decide)
    (fun _ => ContinuousLinearMap.id ℂ ℂ) (fun _ => ContinuousLinearMap.id ℂ ℂ)
    (fun _ => 0) (1 : ℂ) (δ := 1) (by norm_num)
    (fun _ => (ContinuousLinearMap.norm_id_le).trans (by norm_num))
    (by intro x; simp)
  norm_num at h
  exact h
