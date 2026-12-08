/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.NonRwaDisc23.MainResults.ConditionalFailure

set_option autoImplicit false
set_option warningAsError true

open Qatlib.Papers.NonRwaDisc23.MainResults
open Qatlib.Foundations.PureStateMath
open scoped BigOperators

example {I : Type*} [Fintype I] (prior first second : I → ℝ)
    (h : ∑ i, prior i = 1) (hf : firstFailure prior first ≠ 0) :
    pairFailure prior first second =
      1 - (firstSuccess prior first + (1 - firstSuccess prior first) *
        secondSuccess prior first second) :=
  pair_failure_of_conditional_success prior first second h hf

example (i : Fin 2) : Normalized (sourceInputs i) :=
  source_inputs_normalized i

example : let p : Fin 2 → ℝ := fun _ => 1 / 2
    pairFailure p concreteFirst concreteSecond = 3 / 4 ∧
    p 0 * concreteFirst 0 * concreteSecond 0 + concreteFirst 1 * concreteSecond 1 = 9 / 8 :=
  ⟨printed_pair_failure_counterexample.1, printed_pair_failure_counterexample.2.1⟩
