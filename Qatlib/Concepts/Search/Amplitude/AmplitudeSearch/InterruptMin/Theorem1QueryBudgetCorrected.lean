/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.AmplitudeSearch.Amplification.QueryBudgetSuccess

@[expose] public section

/-!
# Corrected query-budget minimum-finding specification

This module defines `Theorem1QueryBudgetCorrected`, a proposition packaging a corrected
minimum-finding guarantee using `minimumQueryBudget`. It requires success probability between
one half and one, normalization and budget-local dependence of `minimumBudgetEval`, the explicit
bound 59√N, and asymptotic square-root growth of the query budget. The motivating
minimum-finding setting is [DurrHoyer1996].

## Main statements

* `Theorem1QueryBudgetCorrected`: the combined query-budget specification for minimum finding.

## References

* [Dürr and Høyer, 1996][DurrHoyer1996]
-/

set_option backward.isDefEq.respectTransparency false

open Qatlib.Concepts.AmplitudeSearch.Amplification
open Qatlib.Concepts.AmplitudeSearch.Amplification.Experiment

set_option autoImplicit false

namespace Qatlib.Concepts.AmplitudeSearch.InterruptMin

/-- The corrected minimum-finding query-budget specification, requiring success probability
between one half and one, evaluator normalization, dependence only on continuation values
within the budget, the bound 59√N, and an asymptotic square-root budget bound. This
proposition concerns the minimum-finding setting of [DurrHoyer1996]. -/
def Theorem1QueryBudgetCorrected : Prop :=
  (∀ (N : ℕ) (_hN : 0 < N) (α : Type) [LinearOrder α] (T : Fin N → α),
    (1 / 2 : ℝ) ≤ minimumInitialSuccess T (minimumQueryBudget N) ∧
    minimumInitialSuccess T (minimumQueryBudget N) ≤ 1 ∧
    (∀ current : Fin N, minimumBudgetEval T (minimumQueryBudget N) current (fun _ _ => 1) = 1) ∧
    (∀ (current : Fin N) (f g : Fin N → ℕ → ℝ),
      (∀ i r, r ≤ minimumQueryBudget N → f i r = g i r) →
      minimumBudgetEval T (minimumQueryBudget N) current f =
        minimumBudgetEval T (minimumQueryBudget N) current g) ∧
    (minimumQueryBudget N : ℝ) ≤ 59 * Real.sqrt N) ∧
  Asymptotics.IsBigO Filter.atTop (fun N : ℕ => (minimumQueryBudget N : ℝ))
    (fun N : ℕ => Real.sqrt (N : ℝ))

end Qatlib.Concepts.AmplitudeSearch.InterruptMin
