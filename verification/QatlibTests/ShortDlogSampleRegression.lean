/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ShortDlog17.SampleLattice

set_option warningAsError true

open Qatlib.Papers.ShortDlog17

example : indexQubits 6 3 = 12 := rfl

example (s : ℕ) : Fintype.card (Fin s ⊕ Unit) = s + 1 :=
  card_lattice_coordinate_slots s

example {m ℓ s : ℕ} (samples : Fin s → Sample m ℓ) (d : ℤ)
    (hd₀ : 0 < d) (hd : d < (2 : ℤ) ^ m) (hgood : ∀ i, GoodPair d (samples i)) :
    ∃ u : LatticeVector s, InLattice samples u ∧ u.2 = d ∧
      squaredDistance samples u < (1 + (s : ℝ) / 16) * (2 : ℝ) ^ (2 * m) :=
  exists_close_lattice_vector samples d hd₀ hd hgood
