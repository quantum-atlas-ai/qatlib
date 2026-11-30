/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QSDPsolver17.MainResults.GibbsTraceRatio
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.QSDPsolver17.MainResults
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace QatlibTests.SdpGibbsTraceRatio

example : |(((-1 : Operator 2) * (1 : Operator 2)).trace).re| ≤ (1 : Operator 2).trace.re :=
  abs_weighted_trace_le 1 (-1) Matrix.PosSemidef.one (by simp [IsSelfAdjoint]) (by simp)

example :
    |2 * (73 / 100 : ℝ) / (1 / 2) - 2 -
      ((1 : Operator 2) * NormedSpace.exp (-(0 : Operator 2))).trace.re /
        (NormedSpace.exp (-(0 : Operator 2))).trace.re| ≤ 1 / 2 := by
  apply gibbs_trace_ratio_error (by decide) (0 : Operator 2) 1
    (by simp [Matrix.IsHermitian]) (by simp [IsSelfAdjoint]) (by simp) (by norm_num) (by norm_num)
  · norm_num [Matrix.trace_one]
  · norm_num [Matrix.trace_one]

end QatlibTests.SdpGibbsTraceRatio
