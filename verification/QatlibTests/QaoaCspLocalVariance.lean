/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QAOACSP16.TypicalQaoa.LocalVariance
import Qatlib.Papers.QAOACSP16.PredicateFour.CSPFamily.SourceCSPFamily

/-! Strict consumers with two correlated clause scores attached to the same variable. -/

set_option warningAsError true

open Qatlib.Papers.QAOACSP16.TypicalQaoa
open Qatlib.Papers.QAOACSP16.PredicateFour.CSPFamily

namespace QatlibTests.QaoaCspLocalVariance

/-- A clause satisfied exactly on the positive sign. -/
private def score (b : Bool) : ℝ := if b then 1 else 0

example : scoreCovariance uniformBool score score = 1 / 4 := by
  norm_num [scoreCovariance, uniformBool_expect, score]

example : uniformBool.variance (fun b => ∑ _ : Fin 2, score b) ≤ 4 := by
  have h := local_clause_variance_bound (m := 2) (width := 1) (degree := 2)
    uniformBool (fun _ => score)
    (fun _ => {false}) (fun _ => Finset.univ)
    (fun _ b => by cases b <;> norm_num [score])
    (fun _ => by simp) (fun _ => by simp)
    (fun i j hj => False.elim (hj (by simp)))
  norm_num at h ⊢
  exact h

end QatlibTests.QaoaCspLocalVariance
