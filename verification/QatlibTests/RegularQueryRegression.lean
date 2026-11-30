/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.RegularQuery19.SyntacticTiers

set_option warningAsError true

open Qatlib.Papers.RegularQuery19

example (word : Fin 3 → Bool) (encode : Bool → ℤ) (input : Fin 3 × ℤ) :
    (wordOracle word encode).symm (wordOracle word encode input) = input :=
  (wordOracle word encode).left_inv input

example (L : FreeMonoid Bool → Prop) (h : Rectangular L) (middle : FreeMonoid Bool) :
    L (FreeMonoid.of false * middle * FreeMonoid.of true) ↔
      L (FreeMonoid.of false * FreeMonoid.of true) :=
  rectangular_endpoints L h false true middle
