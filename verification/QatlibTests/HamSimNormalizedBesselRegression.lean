/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.HamSimOptimal15.MainResults.NormalizedBesselWalk

/-!
# Normalized walk consumer

Two retained nonzero orders at time one give a tail certificate of `1/12`,
and the operator error bound holds in an arbitrary two-dimensional unitary basis.
-/

set_option warningAsError true

open Qatlib.Papers.HamSimOptimal15.MainResults
open scoped Matrix.Norms.L2Operator

example : walkBesselTail 2 1 = 1 / 12 := by
  norm_num [walkBesselTail, Nat.factorial]

example (θ : Fin 2 → ℝ) (V : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
    let C := Unitary.conjStarAlgAut ℂ (Matrix (Fin 2) (Fin 2) ℂ) V
    ‖normalizedWalkMatrix 2 1
        (C (Matrix.diagonal (fun i => Complex.exp (-(Complex.I * (θ i : ℂ)))))) -
      C (Matrix.diagonal (fun i => exactWalkMode 1 (θ i)))‖ ≤ 2 / 11 := by
  have h := normalized_walk_operator_error 2 1 θ V (by norm_num) (by norm_num)
    (by norm_num [walkBesselTail, Nat.factorial])
  norm_num [walkBesselTail, Nat.factorial] at h
  exact h

#print axioms normalized_walk_operator_error
