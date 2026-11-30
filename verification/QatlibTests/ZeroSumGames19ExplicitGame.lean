/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ZeroSumGames19.MainResults.SdpDuality.ExplicitGame

/-! Strict ordinary-module consumer for the augmented LP game. -/

open Qatlib.Papers.ZeroSumGames19

set_option warningAsError true in
example (A : Matrix (Fin 2) (Fin 3) ℝ) (b : Fin 3 → ℝ) (c : Fin 2 → ℝ) (α R : ℝ) :
    canonicalGame A b c α R (Sum.inl false) (Sum.inr false) = -1 :=
  rfl

set_option warningAsError true in
example (B : Matrix (GameRow 2) (GameCol 3) ℝ) :
    ∃ w, Strategy w ∧ ∀ y, Strategy y → maxRow B w ≤ maxRow B y :=
  exists_game_minimizer B
