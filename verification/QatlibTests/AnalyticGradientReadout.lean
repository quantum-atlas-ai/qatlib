/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QGradient17.GradientAlgo.AnalyticGrid.AnalyticGradient

set_option warningAsError true

namespace QatlibTests

open Qatlib.Papers.QGradient17

example : 0 < analyticGradientRadius 1 1 (1 / 10) :=
  (analytic_gradient_parameters (d := 1) (c := 1) (ε := 1 / 10)
    (by decide) (by norm_num) (by norm_num)).2.1

example {d : ℕ} (hd : 0 < d) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    8 * analyticGradientRadius d c ε * c * (analyticDifferenceOrder d c ε : ℝ) *
      Real.sqrt d = 1 / 2 :=
  (analytic_gradient_parameters hd hc hε).2.2.1

end QatlibTests
