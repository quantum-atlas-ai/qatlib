/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.EquatStabSh25.GhzParity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Two terminal flips in the two-qubit GHZ score

The concrete example keeps the second measurement record fixed. It
uses Eq. (22) to verify a two-wire readout error, where the two flips
give an even Hamming weight.
-/

namespace QatlibTests.EquatorialGhz

open Qatlib.Papers.EquatStabSh25.GhzParity

/-- Flipping both terminal bits keeps the two-copy GHZ score on two wires. -/
theorem both_terminal_flips (diagonal terminal record : Word 2) (edges : ℕ) :
    ghzScore diagonal (flipped terminal (fun _ => true)) record edges =
      ghzScore diagonal terminal record edges := by
  apply ghz_even_error
  refine ⟨1, ?_⟩
  norm_num [hammingWeight, bit, Fin.sum_univ_succ]

/-- A flip on the first wire alone complements the equatorial contribution. -/
theorem one_terminal_flip (diagonal terminal : Word 2) (edges : ℕ) :
    ghzEquatorial diagonal (flipped terminal (fun i => decide (i = 0))) edges +
      ghzEquatorial diagonal terminal edges = 1 := by
  apply ghz_odd_error
  refine ⟨0, ?_⟩
  norm_num [hammingWeight, bit, Fin.sum_univ_succ]

end QatlibTests.EquatorialGhz
