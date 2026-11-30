/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QuantumRL08.PolicyUpdate
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Qatlib.Papers.QuantumRL08

example (θ : ℝ) : markedProbability θ 1 = Real.sin (3 * θ) ^ 2 := by
  norm_num [markedProbability_eq]

example (t : Transition Bool Bool) (γ : ℝ) (v : Bool → ℝ) :
    tdUpdate 1 γ t v t.current = t.reward + γ * v t.next := by
  have h := tdUpdate_residual 1 γ t v
  simpa only [sub_self, zero_mul, sub_eq_zero] using h

example (θ : ℝ) (k : ℕ) :
    markedProbability θ k + (iterateGrover θ k (angleAmplitudes θ)).2 ^ 2 = 1 :=
  action_probabilities_add θ k
