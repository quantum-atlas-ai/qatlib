/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Bounds on recursive levels

Exact inequalities for the power-sized instances and contracting
expected candidate counts in [ChildsEtAl2022QuantumDivide], Theorem 3 and
Appendix A.2.
-/

@[expose] public section

namespace Qatlib.Concepts.RecursionCost.LevelBounds

/-- In a critical recurrence, each level adds the same amount after
normalizing by the input size. The base bound is retained explicitly. -/
theorem critical_level_le (budget : Nat → ℝ) {branching base localCost : ℝ}
    (branchingNonnegative : 0 ≤ branching)
    (initial : budget 0 ≤ base)
    (step : ∀ r, budget (r + 1) ≤ branching * budget r + localCost * branching ^ (r + 1))
    (r : Nat) :
    budget r ≤ branching ^ r * (base + localCost * r) := by
  induction r with
  | zero => simpa using initial
  | succ r ih =>
    calc
      budget (r + 1) ≤ branching * budget r + localCost * branching ^ (r + 1) := step r
      _ ≤ branching * (branching ^ r * (base + localCost * r)) +
          localCost * branching ^ (r + 1) :=
        add_le_add (mul_le_mul_of_nonneg_left ih branchingNonnegative) (le_refl _)
      _ = branching ^ (r + 1) * (base + localCost * (r + 1 : Nat)) := by
        rw [pow_succ, Nat.cast_add, Nat.cast_one]
        ring

/-- A contracted expected cost is bounded by the corresponding geometric
sequence. -/
theorem contracting_level_le (cost : Nat → ℝ) {ratio initial : ℝ}
    (ratioNonnegative : 0 ≤ ratio) (starts : cost 0 ≤ initial)
    (step : ∀ r, cost (r + 1) ≤ ratio * cost r) (r : Nat) :
    cost r ≤ ratio ^ r * initial := by
  induction r with
  | zero => simpa using starts
  | succ r ih =>
    calc
      cost (r + 1) ≤ ratio * cost r := step r
      _ ≤ ratio * (ratio ^ r * initial) := mul_le_mul_of_nonneg_left ih ratioNonnegative
      _ = ratio ^ (r + 1) * initial := by rw [pow_succ]; ring

end Qatlib.Concepts.RecursionCost.LevelBounds
