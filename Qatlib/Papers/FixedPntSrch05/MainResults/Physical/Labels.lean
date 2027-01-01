/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.FixedPntSrch05.MainResults.Physical.ControlledQuery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Basis controls for a coherent record of the first hit

An alternate algorithm for directed quantum search, arXiv:quant-ph/0505007v1.
See also A new algorithm for fixed point quantum search, v3.
-/

set_option autoImplicit false
noncomputable section
namespace Qatlib.Papers.FixedPntSrch05.MainResults.Physical

open Qatlib.Papers.FixedPntSrch05.MainResults
open Matrix Qatlib.Foundations.PureStateMath PolymorphicPartialTrace
open Qatlib.Papers.FixedPntSrch05.MainResults.Physical.Directed
variable {I C : Type} {q n : ℕ}

namespace Deferred

/-- A record for a prescribed budget. Only the label of the first positive
outcome and the continuing label must remain distinguishable. -/
structure Record (q : ℕ) (C : Type) where
  /-- Continuing history. -/
  start : C
  /-- First hit at the given step. -/
  hit : Fin q → C
  /-- Distinguish all histories with a positive flag. -/
  distinct : Function.Injective hit
  /-- A hit cannot coincide with the continuing label. -/
  separate : ∀ k, hit k ≠ start
  /-- Reversible update on marked data. -/
  write : Fin q → C → C
  /-- Applying the same update twice is the identity. -/
  reverses : ∀ k, Function.Involutive (write k)
  /-- The next recorded history from the continuing label. -/
  fresh : ∀ k, write k start = hit k
  /-- A previously recorded hit disables the current update. -/
  fixed : ∀ k j, j < k → write k (hit j) = hit j
  /-- Histories on which the joint reflection is enabled. -/
  enabled : Fin q → C → Bool
  /-- A zero history is always enabled. -/
  on_zero : ∀ k, enabled k start = true
  /-- A hit at the current or an earlier step disables diffusion. -/
  off_hit : ∀ k j, j ≤ k → enabled k (hit j) = false

/-- Include the all-zero record as the extra outcome. -/
def label (R : Record q C) : Option (Fin q) → C
  | none => R.start
  | some k => R.hit k

/-- Reading the label identifies the entire logical stopping history. -/
theorem injective (R : Record q C) : Function.Injective (label R) := by
  rintro (_|k) (_|j) h
  · rfl
  · exact (R.separate j h.symm).elim
  · exact (R.separate k h).elim
  · exact congrArg some (R.distinct h)

/-- Counting distinct labels is a space bound for this recording requirement. -/
theorem bound [Fintype C] (R : Record q C) : q+1 ≤ Fintype.card C := by
  simpa using Fintype.card_le_of_injective _ (injective R)

/-- An alternative clock uses a transposition instead of a new binary flag.
This is an abstract storage comparison with no compilation-cost assertion. -/
def clock (q : ℕ) : Record q (Option (Fin q)) where
  start := none
  hit := some
  distinct := fun _ _ h => Option.some.inj h
  separate _ := by simp
  write k := Equiv.swap none (some k)
  reverses k := Equiv.swap_apply_self _ _
  fresh _ := by simp
  fixed k j h := Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using h.ne)
  enabled _ a := a.isNone
  on_zero _ := rfl
  off_hit _ _ _ := rfl

/-- The alternative clock attains the label-count bound. -/
theorem clock_card (q : ℕ) : Fintype.card (Option (Fin q)) = q+1 := by simp

end Deferred

end Qatlib.Papers.FixedPntSrch05.MainResults.Physical
