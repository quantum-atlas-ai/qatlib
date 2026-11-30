/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.DnfQuantum99.QuantumExamples

set_option warningAsError true

open Qatlib.Papers.DnfQuantum99

example {n : ℕ} (f : Cube n → Bool) (s : Finset (Fin n)) :
    labelledProbability f s = fourierCoeff f s ^ 2 / 2 :=
  labelled_probability_eq f s

example {n : ℕ} (f : Cube n → Bool) (s : Finset (Fin n))
    (τ δ : ℝ) (runs : ℕ) (hτ : 0 ≤ τ) (hheavy : τ ≤ |fourierCoeff f s|)
    (hδ : 0 < δ) (hbudget : Real.log (1 / δ) ≤ (runs : ℝ) * τ ^ 2 / 2) :
    (1 - labelledProbability f s) ^ runs ≤ δ :=
  heavy_coefficient_failure_le f s τ δ runs hτ hheavy hδ hbudget
