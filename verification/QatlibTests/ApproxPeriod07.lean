/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ApproxPeriod07.PeriodDistance.NoisyAgreement

open Qatlib.Papers.ApproxPeriod07

example {A : Type} (signal observed : A → ℝ) (shift : A → A) (x : A)
    (hnoise : ∀ y, |signal y - observed y| ≤ 1)
    (h : observed x = observed (shift x)) :
    |signal x - signal (shift x)| ≤ 2 := by
  simpa using signal_difference_le_of_double_agreement signal observed
    (fun _ => observed x) shift 1 hnoise (fun _ => rfl) x rfl h.symm
