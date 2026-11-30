/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.QuantumProp02.HadamardTester

set_option warningAsError true

open Qatlib.Papers.QuantumProp02

example (f : Fin 4 → Bool) (x : Fin 4 × Bool) :
    bitOracle f (bitOracle f x) = x :=
  bit_oracle_involutive f x

example : queryCount 4 = 13 := rfl

example : hammingCount (fun _ : Fin 4 => true) (fun _ => false) = 4 := by decide
