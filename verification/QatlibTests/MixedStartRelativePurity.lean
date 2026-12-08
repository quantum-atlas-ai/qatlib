/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.MixedStartQsl18.MainResults.RelativePurity
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false
set_option warningAsError true

open scoped ComplexOrder

open Qatlib.Papers.MixedStartQsl18.MainResults

example :
    (dampingChannel initialState).m =
      Matrix.diagonal (![9 / 100, 91 / 100] : Fin 2 → ℂ) :=
  final_matrix

example :
    initialState.m.PosDef ∧ (dampingChannel initialState).m.PosDef ∧
      initialState.m.trace = 1 ∧ (dampingChannel initialState).m.trace = 1 :=
  ⟨both_positive.1, both_positive.2, both_trace_one.1, both_trace_one.2⟩

example :
    relativePurity = 141 / 125 ∧ 1 < relativePurity ∧
      ¬ ∃ θ : ℝ, Real.cos θ = Real.sqrt relativePurity :=
  ⟨relative_purity_gt_one.1, relative_purity_gt_one.2, no_real_relative_purity_angle⟩

example :
    (initialState.m * initialState.m).trace.re -
      (initialState.m * (dampingChannel initialState).m).trace.re = -(2 / 25 : ℝ) :=
  real_scalar_difference

example :
    (initialState.m * initialState.m).trace.re ≠ (0 : ℝ) ^ 2 + (-1 / 2 : ℝ) ^ 2 :=
  printed_bloch_purity_ne
