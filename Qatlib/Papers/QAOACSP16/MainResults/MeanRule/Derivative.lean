/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.QAOACSP16.MainResults.MeanRule.Aligned
public import Qatlib.Papers.QAOACSP16.MainResults.Section.CenteredScore
public import Qatlib.Papers.QAOACSP16.MainResults.Section.IntegerFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The sampled derivative and its deviation in (6.9)

The frozen assignment and the table parameter are different random
inputs. Averaging only over the former defines the printed threshold.
For Boolean predicates each nonzero derivative has the sign of its
deviation unless the deviation vanishes.
-/

set_option autoImplicit false

noncomputable section

namespace Qatlib.Papers.QAOACSP16.MainResults.MeanRule

open PredicateFour.CSPModel PredicateFour.CSPFamily PredicateFour.Typicality
open TypicalQaoa.QaoaState Greedy Bonami

variable {V : Type} [Fintype V] [DecidableEq V]
variable (Q : Predicate V) (j : V)

/-- Mean of one realized derivative over frozen inputs. -/
def center := uniformExpect (slope Q j)

/-- Contribution to the centered sum inside the printed sign. -/
def deviation (x : V → Bool) := slope Q j x - center Q j

/-- The slope is exactly the odd Walsh projection at j. -/
theorem odd : slope Q j = oddPart j Q.val := by
  funext x
  rw [odd_value,Greedy.slope,charFun,Finset.prod_singleton,flipAt]
  cases h : x j
  · rw [Bool.not_false,← h,Function.update_eq_self,h,sgn_false]
    ring
  · rw [Bool.not_true,← h,Function.update_eq_self,h,sgn_true]
    ring

/-- Removing the constant projection preserves every other coefficient. -/
theorem projection {T : Finset V} (ht : T.Nonempty) :
    Walsh.coeff (deviation Q j) T =
      if j ∈ T then 0 else Walsh.coeff Q.val (insert j T) := by
  unfold deviation
  rw [Walsh.sub,Walsh.constant _ ht,sub_zero,odd,odd_coeff]

/-- The deviation is centered on the frozen cube, by construction. -/
theorem mean_zero : uniformExpect (deviation Q j) = 0 := by
  unfold deviation
  rw [← Walsh.empty,Walsh.sub,Walsh.empty,Walsh.empty,uniformExpect_const,
    center,sub_self]

variable (hb : ∀ x, Q.val x = 0 ∨ Q.val x = 1)
include hb

/-- The Boolean codomain permits precisely three derivative values. -/
theorem values (x : V → Bool) :
    slope Q j x = -1/2 ∨ slope Q j x = 0 ∨ slope Q j x = 1/2 := by
  rw [Greedy.slope]
  rcases hb (Function.update x j true) with h|h <;>
    rcases hb (Function.update x j false) with h'|h' <;> norm_num [h,h']

/-- A single derivative has absolute value at most one half. -/
theorem half (x : V → Bool) : |slope Q j x| ≤ 1/2 := by
  rcases values Q j hb x with h|h|h <;> norm_num [h]

/-- The threshold contribution is in the same closed interval. -/
theorem center_bound : |center Q j| ≤ 1/2 := by
  rw [center,← Partition.normalized]
  exact Fixed.bound _ (half Q j hb)

/-- The centered deviation fits the unit-bound assumption. -/
theorem bounded (x : V → Bool) : |deviation Q j x| ≤ 1 := by
  unfold deviation
  exact (abs_sub _ _).trans ((add_le_add (half Q j hb x) (center_bound Q j hb)).trans_eq
    (by norm_num))

/-- The derivative and its deviation are pointwise aligned. -/
theorem aligned (x : V → Bool) : 0 ≤ slope Q j x * deviation Q j x := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (center_bound Q j hb)
  unfold deviation
  rcases values Q j hb x with h|h|h <;> rw [h] <;> linarith

end Qatlib.Papers.QAOACSP16.MainResults.MeanRule
