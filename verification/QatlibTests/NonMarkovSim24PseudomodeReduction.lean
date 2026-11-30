/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.NonMarkovSim24.MainResults.PseudomodeReduction

/-! Strict ordinary-module consumer for the pseudomode reduction. -/

open Qatlib.Papers.NonMarkovSim24
open Qatlib.Papers.NonMarkovSim24.MainResults

set_option warningAsError true in
example (a b : Matrix (Fin 3) (Fin 3) ℂ)
    (ρ : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ) (x y : Fin 2) :
    compactMoment (pseudomodeMoment a b ρ) 0 x y = ∑ i, ρ (i, x) (i, y) :=
  pseudomode_vacuum a b ρ x y

set_option warningAsError true in
example (H Q : Op 2) (γ ζ : ℂ) (M : ℕ → ℕ → Op 2) (n : ℕ) :
    compactMoment (momentRHS H Q γ ζ M) n =
      dqmeSqRHS H (fun _ : Unit => Q) (fun _ => γ) (fun _ => ζ) (fun _ => 0)
        (fun q => compactMoment M (q ())) (fun _ => n) :=
  compactMoment_eq_dqmeSqRHS H Q γ ζ M n
