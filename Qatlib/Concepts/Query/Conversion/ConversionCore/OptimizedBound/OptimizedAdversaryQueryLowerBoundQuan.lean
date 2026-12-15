/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.Conversion.ConversionCore.OptimizedBound.OptimizedAdversaryQueryLowerBoundStat
public import Mathlib.Tactic.NormNum.RealSqrt

@[expose] public section

/-!
# Optimized adversary lower bound for Boolean circuits

`optimizedAdversaryQueryLowerBound` bounds the optimized general adversary value using an actual
unitary Boolean query circuit and its Born measurement event. For error at most one half, the
factor `1 - 2 * Real.sqrt (ε * (1 - ε))` times the adversary value is at most twice the query
count.

The mathematical context is discussed in [LeeEtAl2011].

## Main statements

* `optimizedAdversaryQueryLowerBound`: The optimized adversary inequality in the extended
  nonnegative reals.

## References

* [Lee et al., 2011][LeeEtAl2011]
-/

set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false
open Qatlib.Foundations.QueryWordCore.Circuit

open Qatlib.Concepts.GramQueryCore.GammaDuality
open Qatlib.Concepts.QueryWordCore.QueryMachinery

namespace Qatlib.Concepts.ConversionCore.OptimizedBound
open Matrix
open scoped Matrix.Norms.L2Operator ENNReal

/-- For a normalized initial state and a unitary circuit computing `f` with error ε in [0, 1/2]
via the specified Born event, `(1 − 2√(ε(1 − ε)))` times the general adversary value is at
most twice the query count [LeeEtAl2011]. -/
theorem optimizedAdversaryQueryLowerBound : OptimizedAdversaryQueryLowerBound := by
  intro X W _ _ _ _ _ n input f C ψ E ε hC hψ he0 he1 hs
  have hprod : ε * (1 - ε) ≤ (1 / 4 : ℝ) := by nlinarith [sq_nonneg (ε - 1 / 2)]
  have hsqrt := Real.sqrt_le_sqrt hprod
  norm_num at hsqrt
  have hc : 0 ≤ 1 - 2 * Real.sqrt (ε * (1 - ε)) := by linarith
  rw [generalAdversaryValue, ENNReal.mul_iSup]
  apply iSup_le
  intro Γ
  have hreal := negative_adversary_actual_bounded_error_circuit_lower_bound X W n input
    Γ.1 f C ψ E ε Γ.2.1 Γ.2.2.1 hC hψ he0 he1 hs
  have hb := generalAdversary_filter_bound input Γ.1 Γ.2.2.2
  have hcost : (1 - 2 * Real.sqrt (ε * (1 - ε))) * ‖Γ.1‖ ≤ 2 * (QueryCount C : ℝ) := by
    calc
      _ ≤ 2 * (QueryCount C : ℝ) * advFilterBound input Γ.1 := hreal
      _ ≤ 2 * (QueryCount C : ℝ) * 1 := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := mul_one _
  rw [← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal hcost

end Qatlib.Concepts.ConversionCore.OptimizedBound
