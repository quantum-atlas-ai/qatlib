/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.LogConcave22.MainResults.InitialAnnealingOverlap
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Qatlib.Papers.LogConcave22

example : Real.exp (-(1 / 4)) ≤ initialAnnealingOverlap 1 (fun x : ℝ => x ^ 2) := by
  have h := initialAnnealingOverlap_lower 1 2 (by norm_num) (by norm_num)
    (fun x : ℝ => x ^ 2) (continuous_id.pow 2) (fun x => sq_nonneg x)
    (fun x => by rw [Real.norm_eq_abs, sq_abs]; norm_num)
  norm_num at h
  exact h
