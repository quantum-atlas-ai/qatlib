/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.DynamicProg24.MainResults.FixedPointStep
import all Qatlib.Papers.DynamicProg24.MainResults.FixedPointStep
meta import QatlibTests.CrossPaper.ProofValue

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.DynamicProg24.MainResults
open Qatlib.Papers.FixedPtSearch14.FixedPoint

example (l : ℕ) {d : ℝ} (hd : 0 < d) (hd1 : d < 1) :
    publicSuccessProb l (hProfile l d) (1 - d ^ 2) = 1 - (hProfile l d) ^ 2 :=
  Qatlib.Papers.DynamicProg24.MainResults.fixed_point_success_at_distance l hd hd1

run_cmd do
  QatlibTests.CrossPaper.checkProofValue
    ``Qatlib.Papers.DynamicProg24.MainResults.fixed_point_success_at_distance
    ``Qatlib.Papers.FixedPtSearch14.FixedPoint.PaperClaims.claim_c001_chebyshev_success
