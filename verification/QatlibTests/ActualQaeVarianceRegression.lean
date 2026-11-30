/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module


public import Qatlib.Papers.MonteCarloInt20.QaeLaw.PayoffErrorSupplement

@[expose] public section


/-! Regression for the local finite QAE variance proof. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.MonteCarloInt20.QaeLaw.Fourier
open Qatlib.Papers.MonteCarloInt20.QaeLaw.Payoff
open Qatlib.Papers.MonteCarloInt20.QaeLaw.Payoff

namespace QatlibTests.ActualQaeVarianceRegression

example (M : ℕ) (θ : ℝ) (hM : 0 < M) :
    (phaseLaw M θ hM).variance (fun k => estimate M k) ≤ 1/(M:ℝ) := by
  exact phaseLaw_estimate_variance_le M θ hM

#print axioms phaseLaw_estimate_variance_le

end QatlibTests.ActualQaeVarianceRegression
