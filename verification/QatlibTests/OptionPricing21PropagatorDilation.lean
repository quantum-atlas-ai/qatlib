/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.OptionPricing21.MainResults.PropagatorDilation

/-! Strict ordinary-module consumer for the reflected-payoff dilation. -/

open Qatlib.Papers.OptionPricing21

set_option warningAsError true in
example (n : ℕ) :
    Fintype.card (Fin 2 × Fin (Qatlib.Papers.OptionPricing21.MainResults.gridSize n)) =
      2 ^ (n + 1) :=
  dilation_register_card n

set_option warningAsError true in
example (Nx Nmax : ℕ) (xmax δx K T r σ : ℝ) :
    zeroFlagWeight Nx δx T r σ (fourierPayoff Nx Nmax xmax δx K) =
      Qatlib.Papers.OptionPricing21.MainResults.postSelectionProbNorm Nx Nmax xmax δx K T r σ :=
  zeroFlagWeight_payoff Nx Nmax xmax δx K T r σ
