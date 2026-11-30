/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ReactionMech16.MainResults.Source.PointwiseStrangLog

set_option warningAsError true
set_option autoImplicit false

open Matrix
open Qatlib.Papers.ReactionMech16.MainResults.Source
open Qatlib.Papers.ReactionMech16.MainResults.Source

example (Hs : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (hH : ∀ j, (Hs j).IsHermitian)
    (t : ℝ) (ht : 0 < t) (htr : t ≤ strangLogRadius Hs) :
    matrixExpEvo (strangEffectiveHamiltonian Hs t) t = strangProduct Hs t :=
  (strang_effective_hamiltonian Hs hH (strangLogRadius Hs) t ht htr
    (strang_log_radius_valid Hs).2).2.1

#print axioms strang_evaluate_eq_product_log
#print axioms strang_effective_hamiltonian
#print axioms strang_effective_ground_energy
