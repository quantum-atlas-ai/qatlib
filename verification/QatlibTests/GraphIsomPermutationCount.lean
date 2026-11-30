/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.GraphIsom13.BinaryEncoding.PermutationCount
import Mathlib.Tactic.NormNum

set_option warningAsError true

open Qatlib.Papers.GraphIsom13.BinaryEncoding
open Qatlib.Papers.GraphIsom13.BinaryEncoding
open Qatlib.Papers.GraphIsom13.GiCost

example : Nat.card {bits : Bits 3 // IsPermutationCode bits} = 6 := by
  rw [card_permutation_codes]
  decide

example : Fintype.card (Bits 3) = 64 := by
  rw [card_binary_register]
  decide

example : ((permutationCodeEquiv 3).symm (permutationCodeEquiv 3 (Equiv.swap 0 1))) 0 = 1 := by
  rw [Equiv.symm_apply_apply]
  decide
