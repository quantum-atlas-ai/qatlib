/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.Oracles.OrderedOracle.RecursiveSearch.PhaseReadout
public import Qatlib.Foundations.Information.States.PureStateMath.Tensor
public import Qatlib.Concepts.Circuit.Words.QueryWordCore.QueryMachinery.Oracle

@[expose] public section

/-!
# Reversible comparison addresses with a right sentinel
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.OrderedSearch06.MainResults.Blocks

open Qatlib.Concepts.OrderedOracle
open Qatlib.Foundations.PureStateMath Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.QueryWordCore.QueryMachinery
open Matrix

variable {b n k : ℕ} [NeZero b]

/-- The address register has space for a known false comparison at n. -/
abbrev Register (n b : ℕ) := Fin (n+1) × Fin (2*b)

/-- Addresses above the end of the real list use the false sentinel. -/
def address (n : ℕ) (f : Fin b → ℕ) (i : Fin (2*b)) : Fin (n+1) :=
  ⟨min (f (halfLabel (NeZero.pos b) i)) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

/-- Retain the original label and interchange the empty address with
the physical location of the block endpoint. -/
def attach (f : Fin b → ℕ) (p : Register n b) : Register n b :=
  (Equiv.swap 0 (address n f p.2) p.1,p.2)

/-- The same register permutation computes and erases the block address. -/
theorem involution (f : Fin b → ℕ) : Function.Involutive (attach (n := n) f) := by
  rintro ⟨x,i⟩
  simp [attach]

/-- Address computation works even if several blocks use the sentinel. -/
theorem unitary (f : Fin b → ℕ) :
    permMatrix (attach (n := n) f) ∈ Matrix.unitaryGroup (Register n b) ℂ :=
  permMatrix_unitary (involution f)

/-- Clamping an address does not change the padded comparison on any branch. -/
theorem clamped (o : Fin n → Bool) (f : Fin b → ℕ) (i : Fin (2*b)) :
    paddedComparisons o (address n f i).val = paddedComparisons o (f (halfLabel (NeZero.pos b) i)) := by
  let j := f (halfLabel (NeZero.pos b) i)
  change paddedComparisons o (min j n) = paddedComparisons o j
  rcases le_total j n with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    simp [paddedComparisons,not_lt.mpr h]

end Qatlib.Papers.OrderedSearch06.MainResults.Blocks
