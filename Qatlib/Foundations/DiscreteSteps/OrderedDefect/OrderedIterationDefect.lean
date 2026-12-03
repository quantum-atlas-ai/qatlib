/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Order.Group.Defs

/-!
# Ordered defects of iterated actions

The difference of two iterates can be expanded by inserting one step defect at a time.
The expansion assumes that the first action preserves subtraction. A separate order argument
controls the sign when both actions preserve nonnegativity and the one-step defect is nonnegative.
-/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

namespace Qatlib.Foundations.DiscreteSteps.OrderedDefect

/-- The ordered iteration of a step on a space of test functions. -/
def iterateStep {V : Type*} (a : V → V) : Nat → V → V
  | 0, f => f
  | n + 1, f => a (iterateStep a n f)

/-- The sum with one defect insertion at each possible step. -/
def defectSum {V : Type*} [AddCommGroup V] (k q : V → V) (f : V) : Nat → V
  | 0 => 0
  | n + 1 => k (defectSum k q f n) + (k (iterateStep q n f) - q (iterateStep q n f))

/-- Ordered Duhamel expansion for actions on an additive test-function space. -/
theorem ordered_defect {V : Type*} [AddCommGroup V] (k q : V → V)
    (hsub : ∀ f g, k (f - g) = k f - k g) (f : V) (n : Nat) :
    iterateStep k n f - iterateStep q n f = defectSum k q f n := by
  induction n with
  | zero => simp [iterateStep, defectSum]
  | succ n ih =>
    change k (iterateStep k n f) - q (iterateStep q n f) =
      k (defectSum k q f n) + (k (iterateStep q n f) - q (iterateStep q n f))
    rw [← ih, hsub, sub_add_sub_cancel]

/-- Positive actions with a positive one-step gap have a nonnegative
Duhamel sum on every nonnegative test function. -/
theorem positive_defect {V : Type*} [AddCommGroup V] [PartialOrder V]
    [IsOrderedAddMonoid V] (k q : V → V)
    (hk : ∀ f, 0 ≤ f → 0 ≤ k f) (hq : ∀ f, 0 ≤ f → 0 ≤ q f)
    (hgap : ∀ f, 0 ≤ f → q f ≤ k f) (f : V) (hf : 0 ≤ f) (n : Nat) :
    0 ≤ defectSum k q f n := by
  have hiter : ∀ m, 0 ≤ iterateStep q m f := by
    intro m
    induction m with
    | zero => exact hf
    | succ m ih => exact hq _ ih
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact add_nonneg (hk _ ih) (sub_nonneg.mpr (hgap _ (hiter n)))

end Qatlib.Foundations.DiscreteSteps.OrderedDefect
