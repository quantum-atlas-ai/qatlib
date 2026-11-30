/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

import Qatlib.Papers.CommutingLLL13.EntropyTargets.HistoryEntropy
import Mathlib.Tactic.NormNum

/-! Strict consumer for two positive history masses in one count fiber and a zero-mass fiber. -/

set_option warningAsError true
open scoped BigOperators
open Qatlib.Papers.CommutingLLL13.EntropyTargets

namespace QatlibTests.Papers.CommutingLLL13.HistoryEntropy

private def count (a : Fin 3) : Fin 2 := if a.val = 2 then 1 else 0

private noncomputable def mass (a : Fin 3) : ℝ := if a.val = 2 then 0 else 1 / 2

example : countMass count mass 1 = 0 := by
  apply Finset.sum_eq_zero
  intro a _
  have ha : a.val.val = 2 := by
    by_contra h
    have he := a.property
    simp [count, h] at he
  simp [mass, ha]

example : entropyBits mass = entropyBits (countMass count mass) +
    ∑ c, countMass count mass c * countConditionalEntropy count mass c := by
  apply history_entropy_by_failure_count count mass
  intro a
  unfold mass
  split_ifs <;> norm_num

end QatlibTests.Papers.CommutingLLL13.HistoryEntropy
