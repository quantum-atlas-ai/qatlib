/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.ShortLogPost20.RecoveryRegion

set_option warningAsError true

open Qatlib.Papers.ShortLogPost20
open scoped BigOperators

example {n : ℕ} (j : Fin n → ℤ) (m ell : ℕ) :
    (rowBasis j (2 ^ (m + ell))).det = ((2 : ℤ) ^ (m + ell)) ^ n := by
  simpa using row_basis_det j (2 ^ (m + ell))

example {n : ℕ} (j k : Fin n → ℤ) (scale modulus : ℕ) (d : ℤ) :
    ∃ p ∈ sampleLattice j modulus, p.2 = d ∧
      distanceSq (centre k scale modulus) p = (∑ i, argument j k scale modulus d i ^ 2) + d ^ 2 :=
  exists_lattice_point_at_distance j k scale modulus d

example {G : Type} [Group G] (g : G) {a b : ℤ}
    (ha : 0 ≤ a) (har : a < (orderOf g : ℤ)) (hb : 0 ≤ b) (hbr : b < (orderOf g : ℤ))
    (h : g ^ a = g ^ b) : a = b :=
  verified_exponent_eq g ha har hb hbr h
