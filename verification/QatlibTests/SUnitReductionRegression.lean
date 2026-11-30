/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.SUnitClass16.SUnitReduction

set_option warningAsError true

open Qatlib.Papers.SUnitClass16

example (R : Type) [CommRing R] [IsDomain R] {n : ℕ}
    (p : Fin n → InvertibleIdeal R) (z : Exponents n) :
    z ∈ relationLattice R p ↔
      ∃ α : (FractionRing R)ˣ, toPrincipalIdeal R (FractionRing R) α = powerProduct p z :=
  mem_relation_iff_principal R p z

example {U : Type} [CommGroup U] (a b c : U) :
    compactValue 2 [a, b, c] = a * (b * c ^ 2) ^ 2 := by
  simp [compactValue]

example (R : Type) [CommRing R] [IsDomain R] {n k : ℕ} (p : Fin n → InvertibleIdeal R)
    (g : Fin k → (FractionRing R)ˣ) (column : Fin k → Exponents n)
    (hcolumn : ∀ i, toPrincipalIdeal R (FractionRing R) (g i) = powerProduct p (column i))
    (x : Exponents k) (radix : ℕ) (factors : List (FractionRing R)ˣ)
    (hdecode : compactValue radix factors = powerProduct g x) :
    toPrincipalIdeal R (FractionRing R) (compactValue radix factors) =
      powerProduct p (powerProduct column x) :=
  compact_generator_of_valuation_solution R p g column hcolumn _ x rfl radix factors hdecode
