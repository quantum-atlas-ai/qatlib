/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QuantumClust07.MedoidReadout

set_option warningAsError true

open Qatlib.Papers.QuantumClust07

example {n : ℕ} (d : Fin n → Fin n → ℕ) (cluster : Finset (Fin n))
    (w D : ℕ) (x : Fin n) (hx : x ∈ cluster) (hD : ∀ i j, d i j ≤ D)
    (hw : (cluster.card - 1) * D < 2 ^ w) :
    (medoidScoreRegister w d cluster x).val = medoidScore d cluster x :=
  medoid_score_register_exact w d cluster x hx D hD hw

example {n : ℕ} (cluster : Finset (Fin n)) (p : Fin n) (hp : p ∈ cluster) :
    distanceTraceCost cluster [p, p] = 2 * (cluster.card - 1) :=
  distance_trace_cost_eq cluster [p, p] (by simpa using hp)
