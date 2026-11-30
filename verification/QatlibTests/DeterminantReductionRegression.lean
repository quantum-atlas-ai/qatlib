/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.DetQuery09.LayeredDet

set_option warningAsError true

open Qatlib.Papers.DetQuery09
open scoped BigOperators

example {n : ℕ} (x : Matrix (Fin n) (Fin n) ℤ) (a : ℤ) :
    (determinantInstance x a).det = 0 ↔ (∑ i, ∑ j, x i j) = a :=
  determinant_instance_singular_iff x a

example {n : ℕ} (x : Matrix (Fin n) (Fin n) ℤ) (a : ℤ) (i j : Fin n) :
    determinantInstance x a (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) = x i j :=
  determinant_instance_input_entry x a i j
