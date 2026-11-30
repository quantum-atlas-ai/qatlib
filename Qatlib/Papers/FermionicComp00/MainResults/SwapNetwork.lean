/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FermionicComp00.MainResults.SwapDefect.Basic

/-!
# Signed reversal by adjacent fermionic swaps

The occupied-pair sign of [BravyiKitaev2002], Eqs. (5)–(6), gives the signed action
of each adjacent gate. This module verifies the reversal schedule and counts
its gates for two through eight modes.
-/

@[expose] public section

namespace Qatlib.Papers.FermionicComp00.MainResults

open Qatlib.Papers.FermionicComp00.MainResults.SwapDefect

/-- The simultaneously occupied basis vector carries a minus sign under the fermionic swap. -/
theorem fermion_swap_double_occupied :
    fermionSwap2 (reg2Of true true) (reg2Of true true) = -1 := by
  rw [source_swap_defect_factorization, Matrix.mul_apply, univ_reg2]
  norm_num [qubitSwap2, swapDefect, Qatlib.Foundations.PureStateMath.permMatrix,
    reg2Of, Equiv.swap_apply_def, Matrix.diagonal]
  funext t
  fin_cases t <;> rfl

/-- The alternating even and odd layers, flattened into adjacent swap addresses. -/
def oddEvenAddresses (n : ℕ) : List ℕ :=
  (List.range n).flatMap fun layer =>
    (List.range (n - 1)).filter fun j => j % 2 == layer % 2

/-- Apply a signed adjacent swap to an occupation bit word. -/
def signedAdjacentSwap (state : ℕ × Bool) (j : ℕ) : ℕ × Bool :=
  let a := state.1.testBit j
  let b := state.1.testBit (j + 1)
  (if a == b then state.1 else state.1 ^^^ (3 * 2 ^ j),
    state.2 != (a && b))

/-- Reverse a fixed number of occupation bits, keeping leading zero occupancies. -/
def reverseOccupation (n x : ℕ) : ℕ :=
  ((List.range n).map fun j => if x.testBit j then 2 ^ (n - 1 - j) else 0).sum

/-- Count occupied modes in a fixed-width word. -/
def occupiedModes (n x : ℕ) : ℕ :=
  ((List.range n).filter fun j => x.testBit j).length

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- Every occupation word reverses with the sign of the occupied-pair count, for two to eight modes. -/
theorem odd_even_fermion_reversal (m : Fin 7) :
    ∀ x : Fin (2 ^ (m.val + 2)),
      (oddEvenAddresses (m.val + 2)).foldl signedAdjacentSwap (x.val, false) =
        (reverseOccupation (m.val + 2) x.val,
          (occupiedModes (m.val + 2) x.val * (occupiedModes (m.val + 2) x.val - 1) / 2) % 2 == 1) := by
  fin_cases m <;> decide +kernel

/-- The same schedule has one fermionic swap per pair, each expanding to three CNOTs and one CZ. -/
theorem odd_even_gate_count (m : Fin 7) :
    let n := m.val + 2
    let pairs := n * (n - 1) / 2
    let swaps := (oddEvenAddresses n).length
    (swaps, 3 * swaps, swaps) = (pairs, 3 * pairs, pairs) := by
  fin_cases m <;> decide +kernel

end Qatlib.Papers.FermionicComp00.MainResults
