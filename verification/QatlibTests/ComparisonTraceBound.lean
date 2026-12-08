/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.AdversarySrch07.AdversarySdp.SignedObjective

/-! # Regression checks for the signed ordered-search witness -/

open Qatlib.Papers.AdversarySrch07.MainResults
open Qatlib.Papers.AdversarySrch07.MainResults.XiSequence
open Qatlib.Papers.AdversarySrch07.MainResults.TraceNorm
open Qatlib.Papers.AdversarySrch07.AdversarySdp
open Qatlib.Papers.AdversarySrch07.MainResults

-- At size three the corrected upper corner uses ξ₀ twice.
example : signedComparison 3 0 2 = 1 := by
  norm_num [signedComparison, lemmaSixMatrix, reversedXi, xi_zero]

-- The last upper diagonal has only one entry, even at size one.
example : Qatlib.Papers.AdversarySrch07.AdversarySdp.diagSum (signedComparison 1) 0 = 1 :=
  signed_comparison_diagonal_sum (by decide)

-- Positive scalar vectors satisfy the empty adjacent-ratio condition, yielding zero
-- negative eigenvalues at size one.
example : {i | (lemmaSixMatrix_isHermitian (fun _ : Fin 1 => (2 : ℝ))
    (fun _ => (3 : ℝ))).eigenvalues i < 0}.ncard = 0 := by
  exact (comparison_inertia_trace_bounds (m := 0) _ _ (by norm_num) (by norm_num)
    (fun i => Fin.elim0 i)).2.1
